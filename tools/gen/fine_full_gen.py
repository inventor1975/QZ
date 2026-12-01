# -*- coding: utf-8 -*-
"""Generator of ZTL/lean/ZFineFull.lean — Fine's theorem WITH MARGINALS (Logik2, 2026-11-30; written with AI).

Every ring identity is generated from one expression tree, checked here by sympy before it is written, and proved in
Lean by `cr_ring`. The construction (word form: QZ/THEOREMS-WORDFIRST.md T5; numbers: QZ/calib/fine_full.py,
QZ/calib/fine_chord.py):
  scale: R(y,s) = 4·8P(a0,a1,b_y) = 4 + 4a0mA0 + 4a1mA1 + 4b mB_y + a0a1·U + 4a0b E0y + 4a1b E1y + a0a1b·T_y,
  U = 4<A0A1> (the chord), T_y = 4<A0A1B_y>; Fourier–Motzkin: T_y out first (pairs sp, sm), then U (lower x upper).
  weight W(a0,a1,b0,b1) = R(0;a0,a1,b0) · R(1;a0,a1,b1) / rA(a0,a1), total 64, every moment 64x.
Run: python3 QZ/tools/gen/fine_full_gen.py   (writes the Lean file; exit 0 = every identity checked by sympy)
"""
import itertools
import sys
import sympy as sp

OUT = str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL/lean/ZFineFull.lean")
HEAD = str(__import__("pathlib").Path(__file__).resolve().parent / "fine_full_head.lean")
TAIL = str(__import__("pathlib").Path(__file__).resolve().parent / "fine_full_tail.lean")

# ---------- expression trees ----------
ONE, ZERO = ("1",), ("0",)
def V(n): return ("v", n)
def A(a, b): return ("+", a, b)
def M(a, b): return ("*", a, b)
def N(a): return ("-", a)
TWO = A(ONE, ONE)
FOUR = A(TWO, TWO)
EIGHT = A(FOUR, FOUR)
S64 = M(EIGHT, EIGHT)
def SG(b): return ONE if b else N(ONE)
def nest(terms, end=ZERO):
    s = end
    for t in reversed(terms): s = A(t, s)
    return s

def render(e, p):
    k = e[0]
    if k == "1": return f"{p}.one"
    if k == "0": return f"{p}.zero"
    if k == "v": return e[1]
    if k == "-": return f"({p}.neg {render(e[1], p)})"
    op = "add" if k == "+" else "mul"
    return f"({p}.{op} {render(e[1], p)} {render(e[2], p)})"

_syms = {}
def sym(e):
    k = e[0]
    if k == "1": return sp.Integer(1)
    if k == "0": return sp.Integer(0)
    if k == "v":
        if e[1] not in _syms: _syms[e[1]] = sp.Symbol("s%d" % len(_syms))
        return _syms[e[1]]
    if k == "-": return -sym(e[1])
    if k == "+": return sym(e[1]) + sym(e[2])
    return sym(e[1]) * sym(e[2])

RING = []
RING_T = []          # (name, args, lhs, rhs) for the Agda twin
def lemma(name, args, lhs, rhs):
    assert sp.expand(sym(lhs) - sym(rhs)) == 0, name
    RING_T.append((name, list(args), lhs, rhs))
    a = f" ({' '.join(args)} : α)" if args else ""
    RING.append(f"theorem {name}{a} : R.r {render(lhs, 'R')} {render(rhs, 'R')} := by cr_ring R")

# ---------- the generic forms, EXACTLY as the F-definitions nest them ----------
def Rg(m0, m1, n, e0, e1, U, T, s0, s1, t):
    x = A(FOUR, M(FOUR, M(s0, m0)))
    x = A(x, M(FOUR, M(s1, m1)))
    x = A(x, M(FOUR, M(t, n)))
    x = A(x, M(M(s0, s1), U))
    x = A(x, M(FOUR, M(M(s0, t), e0)))
    x = A(x, M(FOUR, M(M(s1, t), e1)))
    return A(x, M(M(M(s0, s1), t), T))
def Ag(m0, m1, U, s0, s1):
    return A(A(A(FOUR, M(FOUR, M(s0, m0))), M(FOUR, M(s1, m1))), M(M(s0, s1), U))

ATOMS_G = ["m0", "m1", "n", "e0", "e1"]
def lin_of(e):   # sympy linear form -> dict over symbols' names
    ex = sp.expand(sym(e)); inv = {v: k for k, v in _syms.items()}
    out = {}
    for t, c in ex.as_coefficients_dict().items():
        out["one" if t == 1 else inv[t]] = int(c)
    return out

S3 = list(itertools.product((True, False), repeat=3))
def prod(s): return (1 if s[0] else -1) * (1 if s[1] else -1) * (1 if s[2] else -1)
def s01(s): return (1 if s[0] else -1) * (1 if s[1] else -1)
SPS = [s for s in S3 if prod(s) == 1]     # TTT TFF FTF FFT
SMS = [s for s in S3 if prod(s) == -1]    # TTF TFT FTT FFF
nm3 = lambda s: "".join("T" if x else "F" for x in s)
B3 = lambda s: " ".join("true" if x else "false" for x in s)
SGF = lambda b: "(sg F true)" if b else "(sg F false)"

gv = [V(a) for a in ATOMS_G]
def h0(s, U=V("U")): return Rg(*gv, U, ZERO, SG(s[0]), SG(s[1]), SG(s[2]))
# classify the 16 pairs (sp, sm); g = 4·lin with lin = 1 ± atoms
PAIRS = []          # (sp, sm, kind, idx)
GDEF = {}           # name -> lin dict over m0 m1 n e0 e1 (+ one)
cnt = {"L": 0, "U": 0, "F": 0}
for p_ in SPS:
    for m_ in SMS:
        kap = s01(p_) + s01(m_)
        kind = "L" if kap == 2 else "U" if kap == -2 else "F"
        cnt[kind] += 1
        PAIRS.append((p_, m_, kind, cnt[kind]))
assert cnt == {"L": 4, "U": 4, "F": 8}, cnt

def lin_expr(d):     # 1 ± atoms, left-nested in the order of ATOMS_G
    assert d.get("one") == 1, d
    x = ONE
    for a in ATOMS_G:
        c = d.get(a, 0)
        assert c in (-1, 0, 1), d
        if c == 1: x = A(x, V(a))
        if c == -1: x = A(x, N(V(a)))
    return x

DEFS = []
for p_, m_, kind, k in PAIRS:
    tot = sp.expand(sym(h0(p_)) + sym(h0(m_)))
    U = _syms.setdefault("U", sp.Symbol("s%d" % len(_syms)))
    kap = tot.coeff(U)
    rest = sp.expand(tot - kap * U)
    tmp = A(h0(p_), h0(m_))
    # rest = 8 * lin
    d = {}
    inv = {v: kk for kk, v in _syms.items()}
    for t, c in rest.as_coefficients_dict().items():
        assert c % 8 == 0, (p_, m_, t, c)
        d["one" if t == 1 else inv[t]] = int(c) // 8
    g = M(FOUR, lin_expr(d))
    name = f"g{kind}{k}"
    GDEF[name] = d
    DEFS.append(f"def {name} (m0 m1 n e0 e1 : α) : α := {render(g, 'F')}")
    if kind == "L": rhs = M(TWO, A(V("U"), g))
    elif kind == "U": rhs = M(TWO, A(g, N(V("U"))))
    else: rhs = M(TWO, g)
    lemma(f"pair_{nm3(p_)}_{nm3(m_)}", ATOMS_G + ["U"], tmp, rhs)

# the split of the T term
for s in S3:
    sgn = prod(s)
    lhs = Rg(*gv, V("U"), V("T"), SG(s[0]), SG(s[1]), SG(s[2]))
    rhs = A(Rg(*gv, V("U"), ZERO, SG(s[0]), SG(s[1]), SG(s[2])), V("T") if sgn == 1 else N(V("T")))
    lemma(f"split_{nm3(s)}", ATOMS_G + ["U", "T"], lhs, rhs)

# the sum over b
lemma("sumb", ATOMS_G + ["U", "T", "s0", "s1"],
      A(Rg(*gv, V("U"), V("T"), V("s0"), V("s1"), ONE), Rg(*gv, V("U"), V("T"), V("s0"), V("s1"), N(ONE))),
      M(TWO, Ag(V("m0"), V("m1"), V("U"), V("s0"), V("s1"))))
lemma("fac1", ["x", "y1", "y2", "i"], A(M(M(V("x"), V("y1")), V("i")), M(M(V("x"), V("y2")), V("i"))),
      M(M(V("x"), A(V("y1"), V("y2"))), V("i")))
lemma("fac0", ["x1", "x2", "y", "i"], A(M(M(V("x1"), V("y")), V("i")), M(M(V("x2"), V("y")), V("i"))),
      M(M(A(V("x1"), V("x2")), V("y")), V("i")))
lemma("assoc1", ["x", "r", "i"], M(M(V("x"), M(TWO, V("r"))), V("i")), M(M(TWO, V("x")), M(V("r"), V("i"))))
lemma("assoc0", ["y", "r", "i"], M(M(M(TWO, V("r")), V("y")), V("i")), M(M(TWO, V("y")), M(V("r"), V("i"))))
lemma("z1", ["i"], M(M(ZERO, M(TWO, ZERO)), V("i")), M(TWO, ZERO))
lemma("z0", ["i"], M(M(M(TWO, ZERO), ZERO), V("i")), M(TWO, ZERO))
lemma("zw", ["y", "i"], M(M(ZERO, V("y")), V("i")), ZERO)
lemma("zw1", ["x", "i"], M(M(V("x"), ZERO), V("i")), ZERO)
lemma("two_x", ["x"], M(TWO, V("x")), A(V("x"), V("x")))

# ---------- the box: hypotheses ----------
BOX = ["m0", "m1", "n0", "n1", "e00", "e01", "e10", "e11"]
BV = {a: V(a) for a in BOX}
LEANB = {"m0": "B.mA0", "m1": "B.mA1", "n0": "B.mB0", "n1": "B.mB1", "e00": "B.e00", "e01": "B.e01", "e10": "B.e10", "e11": "B.e11"}
def yargs(y):   # m0 m1 n e0 e1 for side y
    return ["m0", "m1", f"n{y}", f"e0{y}", f"e1{y}"]
def q_expr(x, y, a, b):   # 1 + sg a·mA_x + sg b·mB_y + (sg a·sg b)·E_xy, as `qP` nests it
    return A(A(A(ONE, M(SG(a), V(f"m{x}"))), M(SG(b), V(f"n{y}"))), M(M(SG(a), SG(b)), V(f"e{x}{y}")))
CHPAT = [(1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (-1, 1, 1, 1), (-1, -1, -1, 1), (-1, -1, 1, -1), (-1, 1, -1, -1), (1, -1, -1, -1)]
def chsh_S(k, E=("e00", "e01", "e10", "e11")):
    c = CHPAT[k]; X = [V(e) if ci == 1 else N(V(e)) for e, ci in zip(E, c)]
    return A(A(X[0], X[1]), A(X[2], X[3]))
HYPS = []   # (lean proof term, expr)
for x in (0, 1):
    for y in (0, 1):
        for a in (True, False):
            for b in (True, False):
                HYPS.append((f"(hp {'true' if x else 'false'} {'true' if y else 'false'} {'true' if a else 'false'} {'true' if b else 'false'})",
                             q_expr(x, y, a, b)))
for k in range(8):
    HYPS.append((f"k{k + 1}", A(TWO, N(chsh_S(k)))))

def gexpr(name, y):
    d = GDEF[name]
    sub = dict(zip(ATOMS_G, yargs(y)))
    x = ONE
    for a in ATOMS_G:
        c = d.get(a, 0)
        if c == 1: x = A(x, V(sub[a]))
        if c == -1: x = A(x, N(V(sub[a])))
    return M(FOUR, x)
def find_combo(target):
    t = sp.expand(sym(target))
    for h in HYPS:
        if sp.expand(sym(M(FOUR, h[1])) - t) == 0: return [h]
    for h1, h2 in itertools.combinations(HYPS, 2):
        if sp.expand(sym(M(FOUR, A(h1[1], h2[1]))) - t) == 0: return [h1, h2]
    return None
def gcall(name, y): return f"({name} F {' '.join(LEANB[a] for a in yargs(y))})"

LOW = [(y, f"gL{k}") for y in (0, 1) for k in (1, 2, 3, 4)]
UPP = [(y, f"gU{k}") for y in (0, 1) for k in (1, 2, 3, 4)]
FLAT = [(y, f"gF{k}") for y in (0, 1) for k in range(1, 9)]
PROOF = []
def hsum(c): return c[0][1] if len(c) == 1 else A(c[0][1], c[1][1])
def hproof(c): return c[0][0] if len(c) == 1 else f"(add_nonneg F {c[0][0]} {c[1][0]})"
for i, (y, gl) in enumerate(LOW):
    for j, (y2, gu) in enumerate(UPP):
        tgt = A(gexpr(gl, y), gexpr(gu, y2))
        c = find_combo(tgt)
        assert c, ("no combination", i, j)
        lemma(f"fm_{i}_{j}", BOX, tgt, M(FOUR, hsum(c)))
        PROOF.append(f"  have f_{i}_{j} : F.le (F.neg {gcall(gl, y)}) {gcall(gu, y2)} := le_of_sum F (fm_{i}_{j} (QZ15.ofCR F) {' '.join(LEANB[a] for a in BOX)}) (four_mul_nonneg F {hproof(c)})")
for (y, gf) in FLAT:
    c = find_combo(gexpr(gf, y))
    assert c, ("flat", y, gf)
    lemma(f"fl_{y}_{gf}", BOX, gexpr(gf, y), M(FOUR, hsum(c)))
    PROOF.append(f"  have z_{y}_{gf} : F.le F.zero {gcall(gf, y)} := nonneg_of_eq F (fl_{y}_{gf} (QZ15.ofCR F) {' '.join(LEANB[a] for a in BOX)}) (four_mul_nonneg F {hproof(c)})")

def AND(items):   # nested And.intro ending True.intro
    s = "True.intro"
    for t in reversed(items): s = f"(And.intro {t} {s})"
    return s
def CONJ(items):
    return " ∧ ".join(items + ["True"])
# the chord U
lows = [f"(F.neg {gcall(g, y)})" for y, g in LOW]
ups = [gcall(g, y) for y, g in UPP]
sep = AND([AND([f"f_{i}_{j}" for j in range(8)]) for i in range(8)])
PROOF.append(f"  obtain ⟨U, hUb, hUa⟩ := sep_exists F [{', '.join(ups)}] {lows[0]} [{', '.join(lows[1:])}] {sep}")
PROOF.append(f"  have hUb' : {CONJ([f'F.le {l} U' for l in lows])} := hUb")
PROOF.append(f"  obtain ⟨{', '.join(f'l{i}' for i in range(8))}, -⟩ := hUb'")
PROOF.append(f"  have hUa' : {CONJ([f'F.le U {u}' for u in ups])} := hUa")
PROOF.append(f"  obtain ⟨{', '.join(f'u{i}' for i in range(8))}, -⟩ := hUa'")
# the pair facts for each side, then T_y
def hcall(y, s, T="F.zero"):
    return f"(Rg F {' '.join(LEANB[a] for a in yargs(y))} U {T} {SGF(s[0])} {SGF(s[1])} {SGF(s[2])})"
for y in (0, 1):
    for p_, m_, kind, k in PAIRS:
        if kind == "L":
            li = LOW.index((y, f"gL{k}")); pf = f"(two_mul_nonneg F (nonneg_lower F l{li}))"
        elif kind == "U":
            ui = UPP.index((y, f"gU{k}")); pf = f"(two_mul_nonneg F (sub_nonneg F u{ui}))"
        else:
            pf = f"(two_mul_nonneg F z_{y}_gF{k})"
        PROOF.append(f"  have s_{y}_{nm3(p_)}_{nm3(m_)} : F.le F.zero (F.add {hcall(y, p_)} {hcall(y, m_)}) := "
                     f"nonneg_of_eq F (pair_{nm3(p_)}_{nm3(m_)} (QZ15.ofCR F) {' '.join(LEANB[a] for a in yargs(y))} U) {pf}")
    Tn = f"T{y}"
    tl = [f"(F.neg {hcall(y, s)})" for s in SPS]
    tu = [hcall(y, s) for s in SMS]
    sepT = AND([AND([f"(le_of_sum F rfl s_{y}_{nm3(p_)}_{nm3(m_)})" for m_ in SMS]) for p_ in SPS])
    PROOF.append(f"  obtain ⟨{Tn}, hT{y}b, hT{y}a⟩ := sep_exists F [{', '.join(tu)}] {tl[0]} [{', '.join(tl[1:])}] {sepT}")
    PROOF.append(f"  have hT{y}b' : {CONJ([f'F.le {l} {Tn}' for l in tl])} := hT{y}b")
    PROOF.append(f"  obtain ⟨{', '.join(f't{y}l{i}' for i in range(4))}, -⟩ := hT{y}b'")
    PROOF.append(f"  have hT{y}a' : {CONJ([f'F.le {Tn} {u}' for u in tu])} := hT{y}a")
    PROOF.append(f"  obtain ⟨{', '.join(f't{y}u{i}' for i in range(4))}, -⟩ := hT{y}a'")
    for s in S3:
        if s in SPS: pf = f"(nonneg_add_of_neg_le F t{y}l{SPS.index(s)})"
        else: pf = f"(sub_nonneg F t{y}u{SMS.index(s)})"
        PROOF.append(f"  have r{y}_{nm3(s)} : F.le F.zero {hcall(y, s, Tn)} := nonneg_of_eq F (split_{nm3(s)} (QZ15.ofCR F) {' '.join(LEANB[a] for a in yargs(y))} U {Tn}) {pf}")
    order = [s for s in itertools.product((False, True), repeat=3)]
    PROOF.append(f"  have hr{y} : ∀ a0 a1 b, F.le F.zero (r{y} F B U {Tn} a0 a1 b) := by")
    PROOF.append(f"    intro a0 a1 b; cases a0 <;> cases a1 <;> cases b")
    for s in order: PROOF.append(f"    · exact r{y}_{nm3(s)}")
PROOF.append("  exact ⟨wl F I B U T0 T1, wl_mix F I dz B U T0 T1 hr0 hr1⟩")

# ---------- the 16 weights and the moments ----------
RD = list(itertools.product((True, False), repeat=4))      # (a0, a1, b0, b1); index i
def W(r): return f"(Wt F I B U T0 T1 {' '.join('true' if x else 'false' for x in r)})"
PAIR_B1 = [(2 * p, 2 * p + 1) for p in range(8)]                       # partners differ in b1
PAIR_B0 = [(4 * k + j, 4 * k + j + 2) for k in range(4) for j in (0, 1)]  # partners differ in b0
for nmg, PR in (("b1", PAIR_B1), ("b0", PAIR_B0)):
    ws = [V(f"w{i}") for i in range(16)]; cs = [V(f"c{p}") for p in range(8)]
    pidx = {}
    for p, (i, j) in enumerate(PR): pidx[i] = p; pidx[j] = p
    lhs = nest([M(ws[i], cs[pidx[i]]) for i in range(16)])
    rhs = nest([M(A(ws[i], ws[j]), cs[p]) for p, (i, j) in enumerate(PR)])
    lemma(f"group_{nmg}", [f"w{i}" for i in range(16)] + [f"c{p}" for p in range(8)], lhs, rhs)
ws = [V(f"w{i}") for i in range(16)]
lemma("group_tot", [f"w{i}" for i in range(16)], nest(ws), nest([A(ws[i], ws[j]) for i, j in PAIR_B1]))

def sgv(b): return SG(b)
MOM = [   # name, coordinate fn (lean), coefficient of a reading, grouping, atom
    ("ra0", "(ra0 F)", lambda r: sgv(r[0]), "b1", "m0"),
    ("ra1", "(ra1 F)", lambda r: sgv(r[1]), "b1", "m1"),
    ("rb0", "(rb0 F)", lambda r: sgv(r[2]), "b1", "n0"),
    ("rb1", "(rb1 F)", lambda r: sgv(r[3]), "b0", "n1"),
    ("c00", "(c00 F)", lambda r: M(sgv(r[0]), sgv(r[2])), "b1", "e00"),
    ("c01", "(c01 F)", lambda r: M(sgv(r[0]), sgv(r[3])), "b0", "e01"),
    ("c10", "(c10 F)", lambda r: M(sgv(r[1]), sgv(r[2])), "b1", "e10"),
    ("c11", "(c11 F)", lambda r: M(sgv(r[1]), sgv(r[3])), "b0", "e11"),
]
YA = {0: ["m0", "m1", "n0", "e00", "e10"], 1: ["m0", "m1", "n1", "e01", "e11"]}
def Rbox(y, a0, a1, b): return Rg(*[V(a) for a in YA[y]], V("U"), V(f"T{y}"), SG(a0), SG(a1), SG(b))
MOMS = []
HB = "(hr0 := hr0) (hr1 := hr1)"
for name, fn, coef, grp, atom in MOMS + MOM + [("tot", None, None, "b1", None)]:
    PR = PAIR_B1 if grp == "b1" else PAIR_B0
    y = 0 if grp == "b1" else 1
    terms_after = []; grouped_F = []; marg = []
    for p, (i, j) in enumerate(PR):
        r = RD[i]
        if grp == "b1": a0, a1, bb = r[0], r[1], r[2]
        else: a0, a1, bb = r[0], r[1], r[3]
        base = M(TWO, Rbox(y, a0, a1, bb))
        if name == "tot":
            terms_after.append(base)
            grouped_F.append(f"(F.add {W(RD[i])} {W(RD[j])})")
        else:
            c = coef(r)
            terms_after.append(M(base, c))
            grouped_F.append(f"(F.mul (F.add {W(RD[i])} {W(RD[j])}) {render(c, 'F')})")
        marg.append(f"marg{grp} F I dz B U T0 T1 hr0 hr1 {B3((a0, a1, bb))}")
    rhs = M(S64, ONE) if name == "tot" else M(S64, V(atom))
    if name == "tot": rhs = S64
    lemma(f"mom_{name}", BOX + ["U", "T0", "T1"], nest(terms_after), rhs)
    gF = "F.zero"
    for t in reversed(grouped_F): gF = f"(F.add {t} {gF})"
    if name == "tot":
        lhsF = "tot F (wl F I B U T0 T1)"; rhsF = "sixtyfour F"
        grp_call = f"group_tot (QZ15.ofCR F) {' '.join(W(r) for r in RD)}"
    else:
        lhsF = f"mixc F {fn} (wl F I B U T0 T1)"; rhsF = f"F.mul (sixtyfour F) {LEANB[atom]}"
        cs = []
        for p, (i, j) in enumerate(PR): cs.append(render(coef(RD[i]), "F"))
        grp_call = f"group_{grp} (QZ15.ofCR F) {' '.join(W(r) for r in RD)} {' '.join(cs)}"
    MOMS.append(f"""theorem wl_{name} (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α) (U T0 T1 : α)
    (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b)) :
    {lhsF} = {rhsF} := by
  have e : {lhsF} = {gF} := {grp_call}
  rw [e, {', '.join(marg)}]
  exact mom_{name} (QZ15.ofCR F) {' '.join(LEANB[a] for a in BOX)} U T0 T1
""")

WLIST = "[" + ", ".join(f"({W(r)}, ⟨{', '.join('true' if x else 'false' for x in r)}⟩)" for r in RD) + "]"
NONNEG = AND([f"(wt_nonneg F I dz B U T0 T1 hr0 hr1 {' '.join('true' if x else 'false' for x in r)})" for r in RD])

# the reverse direction
lemma("lstep", ["w", "sa", "sb", "x", "y", "t", "mx", "my", "mxy"],
      A(M(V("w"), A(A(A(ONE, M(V("sa"), V("x"))), M(V("sb"), V("y"))), M(M(V("sa"), V("sb")), M(V("x"), V("y"))))),
        A(A(A(V("t"), M(V("sa"), V("mx"))), M(V("sb"), V("my"))), M(M(V("sa"), V("sb")), V("mxy")))),
      A(A(A(A(V("w"), V("t")), M(V("sa"), A(M(V("w"), V("x")), V("mx")))), M(V("sb"), A(M(V("w"), V("y")), V("my")))),
        M(M(V("sa"), V("sb")), A(M(V("w"), M(V("x"), V("y"))), V("mxy")))))
lemma("lnil", ["sa", "sb"], ZERO, A(A(A(ZERO, M(V("sa"), ZERO)), M(V("sb"), ZERO)), M(M(V("sa"), V("sb")), ZERO)))
lemma("factor", ["sa", "sb", "x", "y"],
      A(A(A(ONE, M(V("sa"), V("x"))), M(V("sb"), V("y"))), M(M(V("sa"), V("sb")), M(V("x"), V("y")))),
      M(A(ONE, M(V("sa"), V("x"))), A(ONE, M(V("sb"), V("y")))))
lemma("pos64", ["sa", "sb", "mx", "my", "e"],
      A(A(A(S64, M(V("sa"), M(S64, V("mx")))), M(V("sb"), M(S64, V("my")))), M(M(V("sa"), V("sb")), M(S64, V("e")))),
      M(S64, A(A(A(ONE, M(V("sa"), V("mx"))), M(V("sb"), V("my"))), M(M(V("sa"), V("sb")), V("e")))))
lemma("c464", [], M(FOUR, S64), M(EIGHT, M(EIGHT, FOUR)))
for s in (True, False):
    for t in (True, False):
        v = (1 if s else -1) * (1 if t else -1)
        lemma(f"oas_{'T' if s else 'F'}{'T' if t else 'F'}", [], A(ONE, M(SG(s), SG(t))), TWO if v == 1 else ZERO)

head = open(HEAD).read()
tail = open(TAIL).read()
body = []
body.append("section Ring\nvariable (R : VR.CSR.CR α)\n" + "\n".join(RING) + "\nend Ring\n")
body.append("variable (F : OF α)\n")
body.append("/-! ### the generic chord forms: Rg = 4·8P(a0,a1,b) with U = 4<A0A1>, T = 4<A0A1B>; Ag = Σ_b Rg / 2 -/\n")
body.append(f"def Rg (m0 m1 n e0 e1 U T s0 s1 t : α) : α := {render(Rg(*gv, V('U'), V('T'), V('s0'), V('s1'), V('t')), 'F')}\n")
body.append(f"def Ag (m0 m1 U s0 s1 : α) : α := {render(Ag(V('m0'), V('m1'), V('U'), V('s0'), V('s1')), 'F')}\n")
body.append("/-! the bounds of the chord U: lower −gL, upper gU, and the flat conditions gF ≥ 0 (each g = 4·(1 ± atoms)) -/\n")
body.append("\n".join(DEFS) + "\n")
mid = tail.split("--@@MOMENTS@@")
tail = mid[0] + "\n".join(MOMS) + mid[1]
tail = tail.replace("--@@WLIST@@", WLIST).replace("--@@NONNEG@@", NONNEG).replace("--@@PROOF@@", "\n".join(PROOF))
open(OUT, "w").write(head + "\n".join(body) + tail)
import fine_full_agda
fine_full_agda.emit(globals())
print(f"written {OUT}: {len(RING)} ring identities (all checked by sympy), {len(PROOF)} proof lines")
