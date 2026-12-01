# -*- coding: utf-8 -*-
"""The Agda twin of ZFineFull (Q/ZFineFull.agda), emitted from the SAME expression trees as the Lean file
(fine_full_gen.py calls emit(globals())). Ring identities: eq-of-normC (VR.Meta.CRNorm). Logik2, 2026-11-30; with AI."""
import itertools

OUT = str(__import__("pathlib").Path(__file__).resolve().parent / "../../Q/ZFineFull.agda")


def ag(e, names):
    k = e[0]
    if k == "1": return "one"
    if k == "0": return "zer"
    if k == "v": return names.get(e[1], e[1])
    if k == "-": return f"(neg {ag(e[1], names)})"
    op = "add" if k == "+" else "mul"
    return f"({op} {ag(e[1], names)} {ag(e[2], names)})"


def poly(e, idx):
    k = e[0]
    if k == "1": return "pone"
    if k == "0": return "pzero"
    if k == "v": return f"(atom {idx[e[1]]})"
    if k == "-": return f"(pneg {poly(e[1], idx)})"
    op = "padd" if k == "+" else "pmul"
    return f"({op} {poly(e[1], idx)} {poly(e[2], idx)})"


def an(name): return name.replace("_", "-")


def emit(g):
    A, M, N, V, ONE, ZERO, TWO, FOUR = g["A"], g["M"], g["N"], g["V"], g["ONE"], g["ZERO"], g["TWO"], g["FOUR"]
    out = []
    # ---------- ring identities ----------
    ring = []
    for name, args, lhs, rhs in g["RING_T"]:
        idx = {a: i for i, a in enumerate(args)}
        stmt = f"{ag(lhs, {})} ≡ {ag(rhs, {})}"
        env = "(E (" + " ∷ ".join(args + ["[]"]) + "))" if args else "(E [])"
        if args:
            ring.append(f"  {an(name)} : ({' '.join(args)} : α) → {stmt}")
            ring.append(f"  {an(name)} {' '.join(args)} = eq-of-normC {env} {poly(lhs, idx)} {poly(rhs, idx)} refl")
        else:
            ring.append(f"  {an(name)} : {stmt}")
            ring.append(f"  {an(name)} = eq-of-normC {env} {poly(lhs, idx)} {poly(rhs, idx)} refl")
    # helpers only the Agda proof needs
    extra = [("nxy", ["x", "y"], A(N(V("x")), A(V("x"), V("y"))), V("y"))]
    for name, args, lhs, rhs in extra:
        idx = {a: i for i, a in enumerate(args)}
        ring.append(f"  {name} : ({' '.join(args)} : α) → {ag(lhs, {})} ≡ {ag(rhs, {})}")
        ring.append(f"  {name} {' '.join(args)} = eq-of-normC (E ({' ∷ '.join(args + ['[]'])})) {poly(lhs, idx)} {poly(rhs, idx)} refl")

    Rg, Ag, gv = g["Rg"], g["Ag"], g["gv"]
    defs = []
    defs.append("  Rg : (m0 m1 n e0 e1 U T s0 s1 t : α) → α")
    defs.append(f"  Rg m0 m1 n e0 e1 U T s0 s1 t = {ag(Rg(*gv, V('U'), V('T'), V('s0'), V('s1'), V('t')), {})}")
    defs.append("  Ag : (m0 m1 U s0 s1 : α) → α")
    defs.append(f"  Ag m0 m1 U s0 s1 = {ag(Ag(V('m0'), V('m1'), V('U'), V('s0'), V('s1')), {})}")
    for line in g["DEFS"]:
        # "def gL1 (m0 m1 n e0 e1 : α) : α := <F-term>" -> Agda, re-rendered from GDEF
        nm = line.split()[1]
        d = g["GDEF"][nm]
        defs.append(f"  {nm} : (m0 m1 n e0 e1 : α) → α")
        defs.append(f"  {nm} m0 m1 n e0 e1 = {ag(M(FOUR, g['lin_expr'](d)), {})}")

    AB = {"m0": "(mA0 B)", "m1": "(mA1 B)", "n0": "(mB0 B)", "n1": "(mB1 B)",
          "e00": "(E00 B)", "e01": "(E01 B)", "e10": "(E10 B)", "e11": "(E11 B)"}
    BOX, yargs, nm3 = g["BOX"], g["yargs"], g["nm3"]
    SPS, SMS, S3, PAIRS = g["SPS"], g["SMS"], g["S3"], g["PAIRS"]
    LOW, UPP, FLAT = g["LOW"], g["UPP"], g["FLAT"]
    boxargs = " ".join(AB[a] for a in BOX)
    def gcall(name, y): return f"({name} {' '.join(AB[a] for a in yargs(y))})"
    def sgb(b): return "(sg true)" if b else "(sg false)"
    def hcall(y, s, T="zer"): return f"(Rg {' '.join(AB[a] for a in yargs(y))} U {T} {sgb(s[0])} {sgb(s[1])} {sgb(s[2])})"
    def tup(items):
        s = "tt"
        for t in reversed(items): s = f"({t} , {s})"
        return s
    def proj(i, base):   # i-th component of a ⊤-terminated tuple
        t = base
        for _ in range(i): t = f"(snd {t})"
        return f"(fst {t})"
    def hproof(c): return c[0][0] if len(c) == 1 else f"(add-nonneg {c[0][0]} {c[1][0]})"

    W = []   # where-clause of mixture-of-pos
    for k in range(8): W.append(f"    k{k + 1} = sub-nonneg c{k + 1}")
    for i, (y, gl) in enumerate(LOW):
        for j, (y2, gu) in enumerate(UPP):
            c = g["find_combo"](A(g["gexpr"](gl, y), g["gexpr"](gu, y2)))
            W.append(f"    f-{i}-{j} = le-of-sum (fm-{i}-{j} {boxargs}) (four-mul-nonneg {hproof(c)})")
    for (y, gf) in FLAT:
        c = g["find_combo"](g["gexpr"](gf, y))
        W.append(f"    z-{y}-{gf} = nonneg-of-eq (fl-{y}-{gf} {boxargs}) (four-mul-nonneg {hproof(c)})")
    lows = [f"(neg {gcall(gl, y)})" for y, gl in LOW]
    ups = [gcall(gu, y) for y, gu in UPP]
    sep = tup([tup([f"f-{i}-{j}" for j in range(8)]) for i in range(8)])
    W.append(f"    SU = sep-exists ({' ∷ '.join(ups + ['[]'])}) {lows[0]} ({' ∷ '.join(lows[1:] + ['[]'])}) {sep}")
    W.append("    U = fst SU")
    for i in range(8): W.append(f"    l{i} = {proj(i, '(fst (snd SU))')}")
    for j in range(8): W.append(f"    u{j} = {proj(j, '(snd (snd SU))')}")
    for y in (0, 1):
        for p_, m_, kind, k in PAIRS:
            if kind == "L": pf = f"(two-mul-nonneg (nonneg-lower l{LOW.index((y, f'gL{k}'))}))"
            elif kind == "U": pf = f"(two-mul-nonneg (sub-nonneg u{UPP.index((y, f'gU{k}'))}))"
            else: pf = f"(two-mul-nonneg z-{y}-gF{k})"
            W.append(f"    s-{y}-{nm3(p_)}-{nm3(m_)} = nonneg-of-eq (pair-{nm3(p_)}-{nm3(m_)} {' '.join(AB[a] for a in yargs(y))} U) {pf}")
        tl = [f"(neg {hcall(y, s)})" for s in SPS]
        tu = [hcall(y, s) for s in SMS]
        sepT = tup([tup([f"(le-of-sum refl s-{y}-{nm3(p_)}-{nm3(m_)})" for m_ in SMS]) for p_ in SPS])
        W.append(f"    ST{y} = sep-exists ({' ∷ '.join(tu + ['[]'])}) {tl[0]} ({' ∷ '.join(tl[1:] + ['[]'])}) {sepT}")
        W.append(f"    T{y} = fst ST{y}")
        for i in range(4): W.append(f"    t{y}l{i} = {proj(i, f'(fst (snd ST{y}))')}")
        for j in range(4): W.append(f"    t{y}u{j} = {proj(j, f'(snd (snd ST{y}))')}")
        for s in S3:
            pf = f"(nonneg-add-of-neg-le t{y}l{SPS.index(s)})" if s in SPS else f"(sub-nonneg t{y}u{SMS.index(s)})"
            W.append(f"    r{y}-{nm3(s)} = nonneg-of-eq (split-{nm3(s)} {' '.join(AB[a] for a in yargs(y))} U T{y}) {pf}")
        W.append(f"    hr{y} : (a0 a1 b : Bool) → le zer (r{y} B U T{y} a0 a1 b)")
        for s in itertools.product((True, False), repeat=3):
            W.append(f"    hr{y} {' '.join('true' if x else 'false' for x in s)} = r{y}-{nm3(s)}")

    # ---------- the moments ----------
    RD, PAIR_B1, PAIR_B0, MOM = g["RD"], g["PAIR_B1"], g["PAIR_B0"], g["MOM"]
    def Wt(r): return f"(Wt I B U T0 T1 {' '.join('true' if x else 'false' for x in r)})"
    def B3(s): return " ".join("true" if x else "false" for x in s)
    MOMS = []
    HR = "((a0 a1 b : Bool) → le zer (r0 B U T0 a0 a1 b)) → ((a0 a1 b : Bool) → le zer (r1 B U T1 a0 a1 b))"
    ATOM = {"m0": "(mA0 B)", "m1": "(mA1 B)", "n0": "(mB0 B)", "n1": "(mB1 B)", "e00": "(E00 B)", "e01": "(E01 B)", "e10": "(E10 B)", "e11": "(E11 B)"}
    for name, fn, coef, grp, atom in MOM + [("tot", None, None, "b1", None)]:
        PR = PAIR_B1 if grp == "b1" else PAIR_B0
        margs = []
        cs = []
        for p, (i, j) in enumerate(PR):
            r = RD[i]
            a0, a1, bb = (r[0], r[1], r[2]) if grp == "b1" else (r[0], r[1], r[3])
            margs.append(f"(marg{grp} I B U T0 T1 hr0 hr1 {B3((a0, a1, bb))})")
            if coef: cs.append(ag(coef(r), {}))
        if name == "tot":
            lhs = "tot (wl I B U T0 T1)"; rhs = "sixtyfour"
            body = (f"trans (group-tot {' '.join(Wt(r) for r in RD)}) (trans (T8-cong {' '.join(margs)}) "
                    f"(mom-tot {boxargs} U T0 T1))")
        else:
            lhs = f"mixc {name} (wl I B U T0 T1)"; rhs = f"mul sixtyfour {ATOM[atom]}"
            body = (f"trans (group-{grp} {' '.join(Wt(r) for r in RD)} {' '.join(cs)}) (trans (S8-cong {' '.join(cs)} {' '.join(margs)}) "
                    f"(mom-{name} {boxargs} U T0 T1))")
        MOMS.append(f"  wl-{name} : (I : Inv F) (B : NS α) (U T0 T1 : α) → {HR} → {lhs} ≡ {rhs}")
        MOMS.append(f"  wl-{name} I B U T0 T1 hr0 hr1 = {body}")
    WLIST = " ∷ ".join(f"({Wt(r)} , rd {B3(r)})" for r in RD) + " ∷ []"
    NONNEG = tup([f"(wt-nonneg I B U T0 T1 hr0 hr1 {B3(r)})" for r in RD])

    tmpl = open(str(__import__("pathlib").Path(__file__).resolve().parent / "fine_full.agda.in")).read()
    txt = (tmpl.replace("--@@RING@@", "\n".join(ring)).replace("--@@DEFS@@", "\n".join(defs))
           .replace("--@@WHERE@@", "\n".join(W)).replace("--@@MOMENTS@@", "\n".join(MOMS))
           .replace("--@@WLIST@@", WLIST).replace("--@@NONNEG@@", NONNEG))
    open(OUT, "w").write(txt)
    print(f"written {OUT}: {len(g['RING_T']) + len(extra)} ring identities, {len(W)} where-lines")
