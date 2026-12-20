# -*- coding: utf-8 -*-
"""qz_fcert — the judge's verdict on an INEQUALITY BETWEEN AVERAGES as a certificate the Lean kernel re-checks
(2026-11-28/29, written with AI; the curator on the limits of functional.py: "Но делать это надо").

functional.py computes, for a document's `functional`, the classical range over all assignments of definite values
and the quantum value. Here the same is handed to the kernel (zero axioms), for ONE list of terms read both ways:

  classical     `Cert.classical`: under EVERY assignment the functional is at most the stated maximum - the kernel
                itself sweeps all 2^n assignments (no witness is trusted); `Cert.attained`: one assignment reaches it
  quantum       `Cert.quantum`: in every state of the knowledge, q·⟨ψ|O|ψ⟩ = p·⟨ψ|ψ⟩ - the functional's operator O
                (the same terms, a question read as its observable 2P − 1) has the one value p/q there; the
                projections are tied to the document's questions (`Cert.atom_*`), the knowledge to its state row
                (`Cert.state`); every product and the sum are checks on exact data
  the verdict   `Cert.compare`: p/q against the classical maximum
                (over Q(sqrt 2) the order is decided on INTEGERS, ZTL/lean/QZ25 - the sign of p + q·sqrt 2 by p^2 against
                2q^2; the kernel's own order of Q(sqrt 2) goes through its rationals: MEASURED 2026-11-29, stopped at 240 s
                on 6·sqrt 2 against 6)

TWO KINDS OF NUMBERS. Rational documents are checked on integer matrices (ZTL/lean/QZ18, QZ20) and their theorems
hold over every ordered field of the kernel. Documents with the square root of 2 (`r2`: CHSH's 2·sqrt 2) are checked
on pairs of integers (a, b) = a + b·sqrt 2 (ZTL/lean/QZ21, QZ21R2) and their theorems are about the kernel's Q(sqrt 2).

The functional is multiplied by the common denominator E of its coefficients, so that the terms are integers: the
theorems are about E times the functional (the file says E).

A CONSTRAINT (`... given <formula>`) is taken into the kernel's sweep (ZTL/lean/QZ22): the classical bound is then
about the assignments that satisfy it; and a constraint that NO assignment satisfies is certified as that alone
(`Cert.no_classical`). That the constraint is itself true in the lattice is the judge's word, not certified here.

IN SOME STATES. Where the functional is not one number on the knowledge and the judge says "above the classical
maximum in some states", ONE witness state is exhibited and checked (ZTL/lean/QZ23): the knowledge holds it, its value
and its length are exact data, and the value is strictly above the maximum (`Cert.witness_*`, `Cert.compare`). It
certifies that such a state EXISTS - not which state is best, and not "in every state".

LIMITS, said aloud: the functional must be ONE number on the knowledge or have a witness; the knowledge is everything (nothing settled)
or ONE verified row (a state, a subspace); rational or r2 amplitudes, rational coefficients; the kernel's sweep is
2^n assignments. What a reader still checks by eye: that `terms` is the document's functional (times E) and
`Obs_*` / `Span_*` its questions.

    python3 research/qz/qz_fcert.py DOC.json OUT.lean --check
"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J, functional as FN
from subspace import number, R2
from qz_cert import Refused, kernel_check, _z, _lcm, EVOLUTION

MAX_QUESTIONS = 14     # the kernel sweeps 2^n assignments. MEASURED 2026-11-28: 9 questions 2.6 s, 12: 30 s, 13: 65 s
MUTANT = {}            # TEST-ONLY sabotage: "bound" (a classical maximum one too low), "value" (another quantum value),
                       # "term" (one coefficient changed in the terms the kernel reads), "product" (a wrong product
                       # matrix), "state" (another state's projection under the state row's name), "empty" (a constraint
                       # that CAN be satisfied passed off as one that cannot), "witness" (a greater value written for the witness than it has), "weak" (a state
                       # that does not exceed the maximum offered as the witness)


def _solve(cols, b):
    """one exact solution x of  Σ_k x_k·cols[k] = b  (free unknowns 0), over the judge's numbers (rational or with sqrt 2)"""
    n, k = len(b), len(cols)
    A = [[cols[c][r] for c in range(k)] + [b[r]] for r in range(n)]
    piv, row = [], 0
    for c in range(k):
        p = next((r for r in range(row, n) if A[r][c] != 0), None)
        if p is None: continue
        A[row], A[p] = A[p], A[row]; d_ = A[row][c]; A[row] = [x / d_ for x in A[row]]
        for r in range(n):
            if r != row and A[r][c] != 0:
                f_ = A[r][c]; A[r] = [x - f_ * y for x, y in zip(A[r], A[row])]
        piv.append(c); row += 1
    if any(A[r][k] != 0 for r in range(row, n)): raise Refused("no witness: the vectors do not span the projection")
    x = [Fr(0)] * k
    for r, c in enumerate(piv): x[c] = A[r][k]
    return x


def _parts(x):
    """a number of the judge as (rational part, sqrt 2 part)"""
    return (x.a, x.b) if isinstance(x, R2) else (Fr(x), Fr(0))


def build(doc):
    if doc.get("evolution") is not None: raise Refused(EVOLUTION)
    if doc.get("state") is not None: raise Refused("the document has `state` (a mixture): not certified yet")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    f = (r["report"].get("qz") or {}).get("functional")
    if not f: raise Refused("the document has no functional")
    if f.get("verdict") == "REFUSED": raise Refused(f"the judge refuses the functional: {f.get('note')}")
    text, _, given = doc["functional"].partition(" given "); phi = J.formalize(given) if given.strip() else None
    empty = f.get("verdict") == "NO CLASSICAL ASSIGNMENT"              # the constraint has no assignment: that alone is certified
    scalar = "value" in (f.get("quantum") or {})
    if not empty and not scalar and f.get("above_classical_max") != "some":
        raise Refused("the functional is not one number on the knowledge, and the verdict is not 'above the classical maximum in "
                      "some states': not certified yet (one witness state certifies 'in some states'; 'in every state' would need more)")
    if f.get("method"): raise Refused("many qubits (the stabilizer path): not certified")
    if f.get("sequential"): raise Refused("a product of questions asked at different moments: not certified yet")
    rows = {x["name"]: x for x in doc["rows"]}
    terms = FN.parse(text, number); names = f["questions"]
    cnames = names + (sorted(a for a in J.atoms(phi) if a not in names) if phi is not None else [])   # the sweep's variables
    if any(not isinstance(c, (int, Fr)) for c, _ in terms): raise Refused("a coefficient outside the rationals: not certified yet")
    if len(cnames) > MAX_QUESTIONS: raise Refused(f"{len(cnames)} questions: the kernel's sweep is certified up to {MAX_QUESTIONS}")
    def bf(g):                                                       # the constraint as the kernel's formula (QZ22.BF)
        if isinstance(g, str): return f"(.atom {cnames.index(g)})"
        return "(." + {"not": "not", "and": "and", "or": "or", "imp": "imp", "xor": "xor", "xnor": "xnor", "nand": "nand", "nor": "nor"}[g[0]] + " " + " ".join(bf(x) for x in g[1:]) + ")"
    if empty:
        return {"empty": True, "cnames": cnames, "given": given.strip(), "bf": "(.atom 0)" if MUTANT.get("empty") else bf(phi),
                "text": doc["functional"], "verdict": f["verdict"],
                "obs": {a: ((rows[a].get("observable") or rows[a].get("subspace") or "").strip()) for a in cnames}}
    obs = {}
    for a, x in rows.items():
        if (x.get("observable") or "").strip(): obs[a] = ("pauli", x["observable"])
        elif (x.get("subspace") or "").strip(): obs[a] = ("subspace", x["subspace"])
    done = [a for a in obs if rows[a].get("status") in ("verified", "refuted")]
    if any(rows[a]["status"] == "refuted" or a in cnames for a in done) or len(done) > 1:
        raise Refused("the knowledge must be everything or ONE verified row outside the functional: not certified yet")
    texts = [obs[a][1] for a in names + done] + ([f["quantum"]["value"]] if scalar else [])
    if any("r3" in t or "r6" in t for t in texts): raise Refused("the square roots of 3 and 6: not certified yet")
    field = "r2" if any("r2" in t for t in texts) else "q"
    L = J.Lattice(obs); n = L.S.n; I = FN._eye(n); idx = {a: i for i, a in enumerate(names)}
    P = {a: FN.projector(L.atom[a], n) for a in names + done}
    A = {a: [[2 * P[a][i][j] - I[i][j] for j in range(n)] for i in range(n)] for a in names}
    E = _lcm([c for c, _ in terms]); zt = [(c * E, [idx[a] for a in ns]) for c, ns in terms]
    def atom_of(a):
        kind, spec = obs[a]
        if kind == "pauli": return {"atom": a, "kind": kind, "spec": spec, "M": [[Fr(v) for v in row] for row in J.matrix(spec)]}
        vs = []
        for re_, im_ in J.vectors(spec):
            vs.append(list(re_) + list(im_)); vs.append([-v for v in im_] + list(re_))
        scale = [_lcm([p for x in v for p in _parts(x)]) for v in vs]            # each vector cleared of its denominators
        zvs = [[x * s for x in v] for v, s in zip(vs, scale)]; ws = [[Fr(0)] * n for _ in zvs]
        for j in range(n):
            x = _solve(zvs, [P[a][i][j] for i in range(n)])
            for t in range(len(zvs)): ws[t][j] = x[t]
        return {"atom": a, "kind": kind, "spec": spec, "zvs": zvs, "zws": ws}
    atoms = [atom_of(a) for a in names]; state = atom_of(done[0]) if done else None
    prods, chains = [], []                                   # per term: the product of its observables, right-nested,
    for c, vs in zt:                                         # and every partial product on the way (from the right)
        T = I; ch = []
        for i in reversed(vs): T = FN._mm(A[names[i]], T); ch.append(T)
        prods.append(T); chains.append(ch)
    if MUTANT.get("product"):
        k = next(k for k, (_, vs) in enumerate(zt) if len(vs) >= 2)
        bad = [list(r) for r in prods[k]]; bad[0][0] = bad[0][0] + 1; prods[k] = bad; chains[k][-1] = bad
    sums = [[[Fr(0)] * n for _ in range(n)]]                 # suffix sums, from the end: S_j = c_j·T_j + S_{j+1}
    for (c, _), T in zip(reversed(zt), reversed(prods)):
        sums.append([[c * T[i][j] + sums[-1][i][j] for j in range(n)] for i in range(n)])
    sums.reverse()
    K = P[done[0]] if done else I
    if MUTANT.get("state") and done: K = [[I[i][j] - K[i][j] for j in range(n)] for i in range(n)]
    cmax = Fr(f["classical"]["max"]) * E; cmin = Fr(f["classical"]["min"]) * E
    lam = number(f["quantum"]["value"]) * E if scalar else None; psi = None
    if not scalar:                                           # A WITNESS: one state of the knowledge in which the value exceeds the maximum
        import numpy as np
        fl = lambda x: float(x) if isinstance(x, (int, Fr)) else float(x.a) + float(x.b) * 2 ** 0.5
        Kf = np.array([[fl(x) for x in r] for r in K]); Of = np.array([[fl(x) for x in r] for r in sums[0]])
        wv, U = np.linalg.eigh(Kf @ Of @ Kf); top = U[:, int(np.argmax(wv))]; top = top / np.max(np.abs(top))
        for den in (4, 12, 60, 1000):                        # round it, put it back into the knowledge exactly, check exactly
            guess = [Fr(float(t)).limit_denominator(den) for t in top]
            cand = [sum((K[i][j] * guess[j] for j in range(n)), Fr(0)) for i in range(n)]
            Av = sum((cand[i] * sums[0][i][j] * cand[j] for i in range(n) for j in range(n)), Fr(0)); Bv = sum((x * x for x in cand), Fr(0))
            if Av > cmax * Bv:
                sc_ = _lcm([p for x in cand for p in _parts(x)]); psi = [x * sc_ for x in cand]; break
        if psi is None: raise Refused("no witness state was found with exact numbers small enough: not certified")
    if MUTANT.get("bound"): cmax -= 1
    if MUTANT.get("value") and scalar: lam = lam + 1
    if MUTANT.get("weak") and psi is not None:               # a state of the knowledge that does NOT exceed the maximum, as the witness
        for i0 in range(n):
            cand = [K[i][i0] for i in range(n)]
            Av = sum((cand[i] * sums[0][i][j] * cand[j] for i in range(n) for j in range(n)), Fr(0)); Bv = sum((x * x for x in cand), Fr(0))
            if Bv != 0 and not Av > cmax * Bv:
                sc_ = _lcm([p for x in cand for p in _parts(x)]); psi = [x * sc_ for x in cand]; break
    raw = [(c * E, [idx[a] for a in ns]) for c, ns in terms]
    if MUTANT.get("term"): zt = [(zt[0][0] + 1, zt[0][1])] + zt[1:]
    holds = lambda s: phi is None or FN.truth_of(phi, lambda a: not (s >> cnames.index(a)) & 1)
    best = next(s for s in range(1 << len(cnames))           # one assignment that reaches the maximum (bit = the question shows −1)
                if holds(s) and sum(c * (-1) ** sum((s >> i) & 1 for i in vs) for c, vs in raw) == Fr(f["classical"]["max"]) * E)
    return {"n": n, "field": field, "names": names, "obs": obs, "atoms": atoms, "state": state, "P": P, "K": K, "terms": zt,
            "prods": prods, "chains": chains, "sums": sums, "E": E, "lam": lam, "cmax": cmax, "cmin": cmin, "best": best,
            "text": doc["functional"], "verdict": f["verdict"], "value": f["quantum"].get("value"), "classical": f["classical"], "psi": psi,
            "cnames": cnames, "given": given.strip(), "bf": bf(phi) if phi is not None else None}


def lean(c):
    """the Lean file. Rational: integer matrices, theorems over every ordered field (QZ18, QZ20). With sqrt 2: pairs of
    integers, theorems over the kernel's Q(sqrt 2) (QZ21, QZ21R2)."""
    if c.get("empty"):                                         # nothing but: no assignment of definite values satisfies the constraint
        out = []; w = out.append; vs_ = list(range(len(c["cnames"])))
        w("import QZ22"); w("open QZ18 QZ20 QZ22"); w("")
        w("/-! THE CERTIFICATE (qz_fcert.py, written with AI): NO assignment of definite values satisfies the constraint")
        w(f"    {c['given']}")
        w("of the questions (true = the question holds):")
        for i, a in enumerate(c["cnames"]): w(f"  {i} = `{a}` ({c['obs'][a]})")
        w(f"The kernel sweeps all {2 ** len(vs_)} assignments itself. -/"); w(""); w("namespace Cert")
        w(f"def Given : BF := {c['bf']}")
        w("/-- NO CLASSICAL ASSIGNMENT: whatever the definite values, the constraint fails -/")
        w(f"theorem no_classical : ∀ s : Nat → Bool, bev s Given = false := none_given (vs := {vs_}) (by decide +kernel) (by decide +kernel)")
        w("end Cert"); w(""); w("#print axioms Cert.no_classical")
        return "\n".join(out) + "\n"
    n, names, r2 = c["n"], c["names"], c["field"] == "r2"; out = []; w = out.append
    I = FN._eye(n); K = c["K"]; T_ = FN._mm(c["sums"][0], K); W_ = FN._mm(K, T_)       # O·K and K·O·K
    mats = [c["P"][a] for a in c["P"]] + c["prods"] + c["sums"] + [T_, W_, K] + [m for ch in c["chains"] for m in ch]
    nums = [p for m in mats for r in m for x in r for p in _parts(x)]
    for a in c["atoms"] + ([c["state"]] if c["state"] else []):
        if a["kind"] == "subspace": nums += [p for wv in a["zws"] for x in wv for p in _parts(x)]
    wit = c["psi"] is not None; d = _lcm(nums)
    la, lb = _parts(c["lam"]) if not wit else (Fr(0), Fr(0)); q = _lcm([la, lb])
    # the dialect: how a datum, a matrix and each lemma are written
    if r2:
        zd = lambda x, k=1: "(" + ", ".join(_z(p * k) for p in _parts(x)) + ")"
        ZERO = "((0, 0), (0, 0))"; TY = "GM (Z2 × Z2)"; VT = "GV (Z2 × Z2)"
        mat = lambda m, k=1: f"grows {ZERO} [" + ", ".join("[" + ", ".join(zd(x, k) for x in r) + "]" for r in m) + "]"
        vec = lambda v, k=1: f"gents {ZERO} [" + ", ".join(zd(x, k) for x in v) + "]"
        B = H = ""; FI = "F I"; ARG = ""; G = "F R I l nd dz hd"; Gn = "F R I l dz hd"; LIT = "lit F R I dz"
        ONE = "gone F R dz"; OBS = lambda k: f"gobs F R dz M{k}"; ZEROM = f"fun _ _ => {ZERO}"
        L_ = {"pauli": "pauli_g", "span": "span_g", "vecs": "gvecs F R", "obsmat": "gmat F R", "lit_obs": f"lit_obs {Gn}",
              "prod_nil": f"prod_nil {Gn} env", "prod": f"prod_g {G}", "op_nil": "op_nil F R I l dz env", "op": "op_g F R I l nd dz",
              "scalar": f"scalar_g {G}", "held": f"held_all {G}"}
        P_OF = lambda z: "((" + _z(Fr(z).numerator) + f"), (0, 0))" if False else zd(z)
        lam_ = c["lam"] if not wit else Fr(0)
        HQ, HP = f"(R.h {zd(Fr(q))})", f"(R.h {zd(lam_, q)})"; PARG, QARG = zd(lam_, q), zd(Fr(q)); MATTY = "Mat (QZ15.E2 QOF.QC)"
        VECTY = "Vec (QZ15.E2 QOF.QC)"
    else:
        zd = lambda x, k=1: _z(x * k); ZERO = "(0, 0)"; TY = "ZM"; VT = "ZV"
        mat = lambda m, k=1: "rows [" + ", ".join("[" + ", ".join(zd(x, k) for x in r) + "]" for r in m) + "]"
        vec = lambda v, k=1: "ents [" + ", ".join(zd(x, k) for x in v) + "]"
        B = "{α : Type} (F : OF α) (I : Inv F) "; H = B + "(h1 : F.one ≠ F.zero) "; FI = "F I"; ARG = " F I h1"
        G = "F I l nd d (hd F h1)"; Gn = "F I l d (hd F h1)"; LIT = "lit F I d"
        ONE = "zone d"; OBS = lambda k: f"zobs d M{k}"; ZEROM = "fun _ _ => (0, 0)"
        L_ = {"pauli": "pauli_z", "span": "span_z", "vecs": "zvecs F", "obsmat": "zmat F", "lit_obs": f"lit_obs {Gn}",
              "prod_nil": f"prod_nil {Gn} (env F I)", "prod": f"prod_z {G}", "op_nil": "op_nil F I l d (env F I)", "op": "op_z F I l nd d",
              "scalar": f"scalar_z {G}", "held": f"held_all {G}"}
        HQ, HP = f"(nat F {q})", f"(zi F {_z(la * q)})"; PARG, QARG = _z(la * q), str(q); MATTY = "Mat α"; VECTY = "Vec α"
    FA = " F I" if not r2 else ""                             # how a definition of the certificate is applied
    DK = "(by decide +kernel)"; zt = lambda t: f"({_z(t[0])}, {t[1]})"
    w("import QZ20"); w("import QOF")
    if r2: w("import QZ21R2"); w("import QZ25")
    if c["bf"]: w("import QZ22")
    if wit: w("import QZ23")
    w("open ZNet ZRound QZ7 QZ8 QZ9 QZ10 QZ12 QZ14 QZ18 QZ20" + (" QZ21 QZ21R2" if r2 else "") + (" QZ22" if c["bf"] else "") + (" QZ23" if wit else "")); w("")
    w("/-! THE CERTIFICATE (qz_fcert.py, written with AI) of the QZ judge's verdict on the functional")
    w(f"    {c['text']}")
    if wit:
        w(f"`{c['verdict']}`: classical maximum {c['classical']['max']}; ONE WITNESS STATE is exhibited in which the value is greater")
        w("(a statement of existence: the witness is not the state of the greatest value).")
    else:
        w(f"`{c['verdict']}`: classical maximum {c['classical']['max']}, quantum value {c['value']}"
          + (f" in the state of the row `{c['state']['atom']}`." if c["state"] else " in every state."))
    w(f"The terms below are the functional TIMES {c['E']} (integer coefficients; (p, n) = p − n); question k is:")
    for i, a in enumerate(names): w(f"  {i} = `{a}` ({c['obs'][a][0]}: {c['obs'][a][1]})")
    if r2:
        w(f"A datum is a pair of integers (a, b) = a + b·sqrt 2; a matrix of data stands for (1/{d}) times itself (`QZ21.lit`)")
        w("over the kernel's field Q(sqrt 2) (`QZ16.r2`).")
    else:
        w(f"Every matrix is of integers and stands for (1/{d}) times itself (`QZ18.lit`); the theorems hold over every")
        w("ordered field of the kernel with an inverse where 1 ≠ 0.")
    w("-/"); w("")
    w("namespace Cert"); w(f"def l : List Nat := {list(range(n))}"); w("theorem nd : NoDup l := ndB_sound l (by decide)")
    if r2:
        w("abbrev F := QZ16.r2"); w("abbrev I := QZ16.r2Inv"); w("abbrev R := zr2")
        w(f"def dz : Z2 × Z2 := (({d}, 0), (0, 0))"); w(f"theorem hd : R.h dz ≠ F.zero := zr2_nat_ne {d} (by decide)")
    else:
        w(f"def d : Nat := {d}")
        w("theorem hd {α : Type} (F : OF α) (h1 : F.one ≠ F.zero) : nat F d ≠ F.zero := nat_ne_zero F h1 d (by decide)")
    w("")
    def question(tag, at, M, Pn):                             # a question's projection, tied to the document
        w(f"def {M} : {TY} := {mat(c['P'][at['atom']] if tag != 'state' else c['K'], d)}"); w(f"def {Pn} {B}: {MATTY} := {LIT} {M}")
        if at["kind"] == "pauli":
            w(f"def Obs_{tag} : {TY} := {mat(at['M'])}")
            w(f"/-- `{at['atom']}`: P + P = 1 + O for its observable O ({at['spec']}) -/")
            w(f"theorem {'state' if tag == 'state' else 'atom_' + tag} {H}: meq l (matAdd F ({Pn}{FA}) ({Pn}{FA})) (matAdd F (matOne F) ({L_['obsmat']} Obs_{tag})) ∧")
            w(f"    meq l (matMul F l (matAdd F (matOne F) ({L_['obsmat']} Obs_{tag})) ({Pn}{FA})) (matAdd F ({Pn}{FA}) ({Pn}{FA})) := {L_['pauli']} {G} {DK}")
        else:
            pairs = ", ".join(f"(({vec(v)}), ({vec(x, d)}))" for v, x in zip(at["zvs"], at["zws"]))
            w(f"def Span_{tag} : List ({VT} × {VT}) := [{pairs}]")
            w(f"/-- `{at['atom']}`: the kernel's projection of the document's vectors ({at['spec']}) -/")
            w(f"theorem {'state' if tag == 'state' else 'atom_' + tag} {H}: meq l ({Pn}{FA}) (projOf F I l ({L_['vecs']} Span_{tag})) := {L_['span']} {G} {DK}")
    for i, at in enumerate(c["atoms"]): question(str(i), at, f"M{i}", f"P{i}")
    w("")
    w("/-- question k as its ±1 observable 2P − 1 -/")
    w(f"def env {B}: Nat → {MATTY} := fun k => nthD (matOne F) [" + ", ".join(f"obs F (P{i}{FA})" for i in range(len(names))) + "] k")
    ENV = "(env F I)" if not r2 else "env"
    for i in range(len(names)):
        w(f"theorem env_{i} {H}: meq l ({ENV} {i}) ({LIT} ({OBS(i)})) := fun i j hi hj => ({L_['lit_obs']} M{i} i j hi hj).symm")
    w("")
    m = len(c["terms"])
    w(f"def terms_{m} : List (Z2 × List Nat) := []")
    for k in range(m - 1, -1, -1): w(f"def terms_{k} : List (Z2 × List Nat) := {zt(c['terms'][k])} :: terms_{k + 1}")
    w(f"/-- THE FUNCTIONAL, times {c['E']}: (coefficient, the questions multiplied) -/"); w("def terms : List (Z2 × List Nat) := terms_0"); w("")
    for k, ((_, vs), T) in enumerate(zip(c["terms"], c["prods"])):
        if len(vs) == 0: w(f"def T{k} : {TY} := {ONE}")
        elif len(vs) == 1: w(f"def T{k} : {TY} := {OBS(vs[0])}")
        else: w(f"def T{k} : {TY} := {mat(T, d)}")
        # the right-nested product: env v1 · (env v2 · ( ... · 1)); a partial product of two or more is a matrix of its own
        proof = f"({L_['prod_nil']})"
        for step, j in enumerate(range(len(vs) - 1, -1, -1)):
            v = vs[j]
            if j == 0: nxt = f"T{k}"
            elif step == 0: nxt = OBS(v)
            else:
                nxt = f"T{k}_{step}"; w(f"def {nxt} : {TY} := {mat(c['chains'][k][step], d)}")
            proof = f"({L_['prod']} (R' := {nxt}) (env_{v}{ARG}) {proof} {DK})"
        w(f"theorem prod_{k} {H}: meq l (prodM F l {ENV} {vs}) ({LIT} T{k}) := {proof}")
    w("")
    w(f"def S{m} : {TY} := {ZEROM}")
    w(f"theorem op_{m} {B}{'(_ : F.one ≠ F.zero) ' if not r2 else ''}: meq l (opE F l {ENV} terms_{m}) ({LIT} S{m}) := {L_['op_nil']}")
    for k in range(m - 1, -1, -1):
        w(f"def S{k} : {TY} := {mat(c['sums'][k], d)}")
        w(f"theorem op_{k} {H}: meq l (opE F l {ENV} terms_{k}) ({LIT} S{k}) :=")
        w(f"  {L_['op']} (t := {zt(c['terms'][k])}) (prod_{k}{ARG}) (op_{k + 1}{ARG}) {DK}")
    w("")
    vs_all = list(range(len(c["cnames"])))
    bits = ", ".join("true" if (c["best"] >> i) & 1 else "false" for i in range(len(c["cnames"])))
    if c["bf"]:
        for i, a in enumerate(c["cnames"][len(names):], len(names)): w(f"-- the constraint also names question {i} = `{a}`")
        w(f"/-- the constraint on the definite values: {c['given']} (an atom: the question holds) -/"); w(f"def Given : BF := {c['bf']}")
        w(f"/-- CLASSICAL: under every assignment of definite values THAT SATISFIES THE CONSTRAINT the functional (times {c['E']}) is at most {c['cmax']} -/")
        w(f"theorem classical : ∀ s : Nat → Bool, bev s Given = true → zle (fval s terms) {_z(c['cmax'])} := bound_given (vs := {vs_all}) {DK} {DK} {DK}")
        w(f"/-- ... and at least {c['cmin']} -/")
        w(f"theorem classical_low : ∀ s : Nat → Bool, bev s Given = true → zle {_z(c['cmin'])} (fval s terms) := floor_given (vs := {vs_all}) {DK} {DK} {DK}")
        w("/-- the maximum is reached by an assignment that satisfies the constraint (true = the question shows −1) -/")
        w(f"theorem attained : bev (fun k => nthD false [{bits}] k) Given = true ∧ zeq (fval (fun k => nthD false [{bits}] k) terms) {_z(c['cmax'])} :=")
        w(f"  ⟨by decide +kernel, zeqB_sound {DK}⟩")
    else:
        w(f"/-- CLASSICAL: under EVERY assignment of definite values the functional (times {c['E']}) is at most {c['cmax']} -/")
        w(f"theorem classical : ∀ s : Nat → Bool, zle (fval s terms) {_z(c['cmax'])} := classical_bound (vs := {vs_all}) {DK} {DK}")
        w(f"/-- ... and at least {c['cmin']} -/")
        w(f"theorem classical_low : ∀ s : Nat → Bool, zle {_z(c['cmin'])} (fval s terms) := classical_floor (vs := {vs_all}) {DK} {DK}")
        w("/-- the maximum is reached (true = the question shows −1) -/")
        w(f"theorem attained : zeq (fval (fun k => nthD false [{bits}] k) terms) {_z(c['cmax'])} := zeqB_sound {DK}")
    w("")
    if c["state"]: question("state", c["state"], "K", "PK")
    else: w(f"def K : {TY} := {mat(K, d)}"); w(f"def PK {B}: {MATTY} := {LIT} K")
    if wit:
        psi = c["psi"]; O_ = c["sums"][0]
        Av = sum((psi[i] * O_[i][j] * psi[j] for i in range(n) for j in range(n)), Fr(0)) * d; Bv = sum((x * x for x in psi), Fr(0))
        if MUTANT.get("witness"): Av = Av + d * Bv                  # the witness is said to have a greater value than it has
        w(f"/-- THE WITNESS: a state of the knowledge, as a vector of data -/"); w(f"def Psi : {VT} := {vec(psi)}")
        w(f"def Aval : {'Z2 × Z2' if r2 else 'Z2'} := {zd(Av)}"); w(f"def Bval : {'Z2 × Z2' if r2 else 'Z2'} := {zd(Bv)}")
        if r2:
            PSI = "(gvec F R Psi)"; DZ = "(R.h dz)"; HA, HB = "(R.h Aval)", "(R.h Bval)"
            w(f"/-- the knowledge holds the witness -/"); w(f"theorem witness_in : veq l (mv F l PK {PSI}) {PSI} := held_g F R I l dz hd {DK}")
            w(f"/-- its value: {d}·⟨ψ|O|ψ⟩ (times {c['E']}) is the datum Aval -/")
            w(f"theorem witness_value : F.mul {DZ} (qf F l (opE F l env terms) {PSI}) = {HA} :=")
            w(f"  ((congrArg (F.mul {DZ}) (qf_congr F l op_0 {PSI})).trans (qf_lit F R I l dz hd S0 Psi)).trans (R.sound _ _ {DK})")
            w(f"/-- its length: ⟨ψ|ψ⟩ is the datum Bval -/")
            w(f"theorem witness_norm : ip F l {PSI} {PSI} = {HB} := (ip_gvec F R l Psi).trans (R.sound _ _ {DK})")
            # the comparison Aval > d·cmax·Bval is decided ON INTEGERS (QZ25: the sign of p + q·sqrt 2 by p^2 against 2q^2).
            # MEASURED 2026-11-29: the kernel's own order of Q(sqrt 2) goes through its rationals, which normalise by search -
            # 6.5 s for 2·sqrt 2 against 2, stopped at 240 s for 6·sqrt 2 against 6; on integers nine-digit numbers take no time.
            Cv = d * c["cmax"] * Bv
            w(f"def Cval : Z2 × Z2 := {zd(Cv)}")
            w(f"/-- Cval is {d}·(the classical maximum {c['cmax']})·Bval -/")
            w(f"theorem bound_is : R.h Cval = F.mul (F.mul {DZ} (zi F {_z(c['cmax'])})) {HB} :=")
            w(f"  (R.sound Cval (R.mul (R.mul dz (R.ofZ {_z(c['cmax'])})) Bval) {DK}).trans ((R.h_mul _ _).trans")
            w(f"    (congrArg (fun t => F.mul t {HB}) ((R.h_mul _ _).trans (congrArg (F.mul {DZ}) (R.h_ofZ _)))))")
            w(f"/-- THE VERDICT: in the witness state the value is STRICTLY ABOVE the classical maximum: NOT Aval ≤ Cval")
            w(f"(the order of Q(sqrt 2) decided on the integers of Cval − Aval, QZ25) -/")
            w(f"theorem compare : ¬ F.le {HA} (R.h Cval) := QZ25.R2.not_le_z Aval Cval (by decide)")
        else:
            PSI = "(zvec F Psi)"
            w(f"/-- the knowledge holds the witness -/"); w(f"theorem witness_in {H}: veq l (mv F l (PK F I) {PSI}) {PSI} := lit_mv F I l d (hd F h1) {DK}")
            w(f"/-- its value: {d}·⟨ψ|O|ψ⟩ (times {c['E']}) is the integer Aval -/")
            w(f"theorem witness_value {H}: F.mul (nat F d) (qf F l (opE F l (env F I) terms) {PSI}) = zi F Aval :=")
            w(f"  ((congrArg (F.mul (nat F d)) (qf_congr F l (op_0 F I h1) {PSI})).trans (qf_lit_z F I l d (hd F h1) S0 Psi)).trans (zi_congr F (zeqB_sound {DK}))")
            w(f"/-- its length: ⟨ψ|ψ⟩ is the integer Bval -/")
            w(f"theorem witness_norm {B}: ip F l {PSI} {PSI} = zi F Bval := (ip_zvec F l Psi).trans (zi_congr F (zeqB_sound {DK}))")
            w(f"/-- THE VERDICT: in the witness state the value is ABOVE the classical maximum {c['cmax']}: NOT Aval ≤ {d}·{c['cmax']}·Bval -/")
            w(f"theorem compare : zleB Aval (zmul (zsc d {_z(c['cmax'])}) Bval) = false := by decide")
        w("end Cert"); w("")
        for t in (["classical", "classical_low", "attained", "witness_in", "witness_value", "witness_norm", "compare"] + (["bound_is"] if r2 else []) + (["state"] if c["state"] else [])
                  + [f"atom_{i}" for i in range(len(names))]):
            w(f"#print axioms Cert.{t}")
        return "\n".join(out) + "\n"
    w(f"def OK : {TY} := {mat(T_, d)}"); w(f"def KOK : {TY} := {mat(W_, d)}")
    where = (f"in every state ψ that the projection of the row `{c['state']['atom']}` holds" if c["state"] else "in EVERY state")
    w(f"/-- QUANTUM: {where} the functional's operator (times {c['E']}) has the value {c['lam']}: {q}·⟨ψ|O|ψ⟩ = ({c['lam'] * q})·⟨ψ|ψ⟩ -/")
    hyp = f" (hψ : veq l (mv F l (PK{FA}) ψ) ψ)" if c["state"] else ""
    w(f"theorem quantum {H}(ψ : {VECTY}){hyp} :")
    w(f"    F.mul {HQ} (qf F l (opE F l {ENV} terms) ψ) = F.mul {HP} (ip F l ψ ψ) :=")
    w(f"  {L_['scalar']} (NK := K) (NO := S0) (NT := OK) (NW := KOK) (p := {PARG}) (q := {QARG}) {DK} (op_0{ARG}) {DK}")
    w(f"    " + ("hψ" if c["state"] else f"({L_['held']} {DK} ψ)"))
    above = c["lam"] > c["cmax"]
    if r2:
        # decided ON INTEGERS (QZ25), not in the kernel's rationals: see the witness's comparison above for the measurement
        A_, B_ = HP, f"(F.mul {HQ} (zi F {_z(c['cmax'])}))"
        Y_ = f"(R.mul {QARG} (R.ofZ {_z(c['cmax'])}))"
        w(f"/-- {q}·(the classical maximum {c['cmax']}), as data -/")
        w(f"theorem bound_is : R.h {Y_} = {B_} := (R.h_mul _ _).trans (congrArg (F.mul {HQ}) (R.h_ofZ _))")
    w(f"/-- THE VERDICT: the quantum value {c['lam']} is " + ("ABOVE" if above else "NOT above") + f" the classical maximum {c['cmax']} -/")
    if r2:
        if above: w(f"theorem compare : ¬ F.le {A_} {B_} := fun h => QZ25.R2.not_le_z {PARG} {Y_} (by decide) (by rw [bound_is]; exact h)")
        else: w(f"theorem compare : F.le {A_} {B_} := by rw [← bound_is]; exact QZ25.R2.le_z {PARG} {Y_} (by decide)")
    else:
        w(f"theorem compare : zleB {_z(la * q)} (zsc {q} {_z(c['cmax'])}) = {'false' if above else 'true'} := by decide")
        w("/-- the same over the kernel's rationals -/")
        hq = " (hψ : veq l (mv QOF.qOF l (PK QOF.qOF QZ13.qInv) ψ) ψ)" if c["state"] else ""
        w(f"theorem quantum_Q (ψ : Vec QOF.QC){hq} : QOF.qOF.mul (nat QOF.qOF {q}) (qf QOF.qOF l (opE QOF.qOF l (env QOF.qOF QZ13.qInv) terms) ψ) =")
        w(f"    QOF.qOF.mul (zi QOF.qOF {_z(la * q)}) (ip QOF.qOF l ψ ψ) := quantum QOF.qOF QZ13.qInv (by decide +kernel) ψ" + (" hψ" if c["state"] else ""))
    w("end Cert"); w("")
    for t in (["classical", "classical_low", "attained", "quantum", "compare"] + (["bound_is"] if r2 else ["quantum_Q"]) + (["state"] if c["state"] else [])
              + [f"atom_{i}" for i in range(len(names))]):
        w(f"#print axioms Cert.{t}")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2:
        print("usage: python3 qz_fcert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: doc_ = json.load(fh)
    try: c_ = build(doc_)
    except Refused as e:
        print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(c_))
    print(f"certificate written: {args[1]} ({len(c_['names'])} questions, {len(c_['terms'])} terms; classical max {c_['classical']['max']}, quantum {c_['value']})")
    if "--check" in sys.argv:
        k_ = kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k_["ok"] else "KERNEL: NOT CHECKED") + f" ({k_['seconds']} s)")
        if not k_["ok"]: print(k_["output"][:3000]); sys.exit(1)
