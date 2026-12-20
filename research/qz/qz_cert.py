# -*- coding: utf-8 -*-
"""qz_cert — the QZ judge's lattice verdict as a CERTIFICATE that the Lean kernel re-checks (2026-11-28, written with AI).

The curator, on the judge's implementation: "все на нем держится, он должен быть точным". The theorems (ZTL/lean
QZ7-QZ17) are about the mathematics; that subspace.py computes it was measured only (rep_probe.py). Here the judge
hands the kernel what it used, and the kernel checks it (ZTL/lean/QZ18.lean, zero axioms):

  every question     its projection P, exact. A Pauli question: with the matrix M of the observable, P + P = 1 + M
                     (`atom_*`, QZ18.pauli_cert: P is the projection on the +1 eigenvectors). A subspace question:
                     with the document's own vectors v_t and witnesses w_t, P holds every v_t and P = Σ v_t·w_tᵀ
                     (QZ18.projOf_cert: P is the kernel's projection of that list).
  every step         of the knowledge (the meet of the settled answers) and of the claim (¬, ∧, ∨ and what is
                     written through them): the result matrix with witnesses U, V - a symmetric projection, above
                     (below) both arguments, = A·U + B·V (QZ18.is_join, is_meet; a negation is 1 − X, compared).
                     Each step says: this matrix IS the lattice value of this subformula (QZ18.val, the lattice
                     QZ12.projLat - the join by Gram–Schmidt).
  the verdict        ONE theorem about the claim's own formula, `Cert.verdict`:
                         true          val Know ≤ val Claim
                         false         val Know ≤ val (¬ Claim)
                         undetermined  neither

The kernel only multiplies and compares INTEGER matrices (`decide +kernel` on naturals - its fast arithmetic): every
number of a certificate is written over one common denominator d, a matrix M of integers stands for (1/d)·M, and the
lemmas of QZ18 carry each integer identity to the field. The theorems of a certificate hold over EVERY ordered field
of the kernel with an inverse where 1 ≠ 0; the rationals are one instance (`Cert.verdict_Q`). (The first version
computed in the kernel's rationals, QOF, which normalise by search: MEASURED 2026-11-28, a certificate with entries
/25 was stopped at 62 s and 14 GB; on integers the same one takes 1.3 s.) The witnesses come from linear systems
solved here. Nothing in the Lean file trusts this program: a wrong matrix, witness, verdict or wiring fails
(test_qz_cert.py: five sabotages, each refused).

WHAT A READER STILL CHECKS BY EYE, said aloud: that `Claim` and `Know` in the file are the document's claim and its
settled rows (two short lines), and that `Obs_*` / `Span_*` are the declared observables / vectors (the declaration
is the row's ground, not a theorem). LIMITS: rational amplitudes only (no r2); no ordinary atoms in the claim; no
degrees; the real dimension (twice the complex one) at most MAX_N. Not certified here: the probability, the stable
reading, the epochs. Beyond MAX_N a document whose questions are all Pauli strings is certified on the strings
themselves (qz_scert.py, the kernel's QZ27): the command below takes that road by itself when this one refuses.

    python3 research/qz/qz_cert.py DOC.json OUT.lean --check
"""
import sys, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
from ztljudge import formalize
from qz_guard import atoms
from rep_probe import proj, mmul, madd, msub, eye, meq

MAX_N = 16             # three qubits. MEASURED 2026-11-28 (kernel, one certificate): n = 4: 0.5 s; 8: 1.2 s; 16: 9 s;
                       # 32 (four qubits) was stopped at 62 s and 6 GB - the check is n^4 kernel steps per product
MUTANT = {}            # TEST-ONLY sabotage: "matrix" (the claim's projection), "atom" (a question's projection),
                       # "witness", "verdict" (another verdict), "wire" (a claim the steps did not compute)


EVOLUTION = ("the document has `evolution`: this writer does not read it - a record with rational steps is certified by "
             "qz_ecert.py (the pull-back checked on integers); other documents with evolution are not certified yet")

MIXTURE = "the document has `state` (a mixture): the judge puts the components' answers together - not certified yet"

class Refused(Exception):
    pass


def solve_any(cols, b):
    """one exact solution x of  Σ_k x_k·cols[k] = b  (free unknowns 0); raises if there is none"""
    n, k = len(b), len(cols)
    A = [[Fr(cols[c][r]) for c in range(k)] + [Fr(b[r])] for r in range(n)]
    piv, row = [], 0
    for c in range(k):
        p = next((r for r in range(row, n) if A[r][c] != 0), None)
        if p is None: continue
        A[row], A[p] = A[p], A[row]; A[row] = [x / A[row][c] for x in A[row]]
        for r in range(n):
            if r != row and A[r][c] != 0: A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[row])]
        piv.append(c); row += 1
    if any(A[r][k] != 0 for r in range(row, n)): raise Refused("no witness: the columns do not span the target")
    x = [Fr(0)] * k
    for r, c in enumerate(piv): x[c] = A[r][k]
    return x


def witness(Am, Bm, Jm):
    """U, V with J = A·U + B·V (column by column)"""
    n = len(Jm); cols = [[Am[i][c] for i in range(n)] for c in range(n)] + [[Bm[i][c] for i in range(n)] for c in range(n)]
    U = [[Fr(0)] * n for _ in range(n)]; V = [[Fr(0)] * n for _ in range(n)]
    for j in range(n):
        x = solve_any(cols, [Jm[i][j] for i in range(n)])
        for c in range(n): U[c][j] = x[c]; V[c][j] = x[n + c]
    return U, V


FM = {"not": "neg", "and": "and", "or": "or", "imp": "imp", "xor": "xor", "xnor": "xnor", "nand": "nand", "nor": "nor"}


def read(doc):
    """-> (rows by name, the claim's formula, the questions {name: (kind, spec)}); raises Refused"""
    if doc.get("evolution") is not None: raise Refused(EVOLUTION)
    if doc.get("state") is not None: raise Refused(MIXTURE)
    rows = {x["name"]: x for x in doc.get("rows") or [] if isinstance(x, dict) and isinstance(x.get("name"), str)}
    phi = formalize(doc["claim"])
    obs = {}
    for a, x in rows.items():
        if (x.get("observable") or "").strip(): obs[a] = ("pauli", x["observable"])
        elif (x.get("subspace") or "").strip():
            if "r2" in x["subspace"]: raise Refused("amplitudes with r2: not certified yet (rationals only)")
            obs[a] = ("subspace", x["subspace"])
    if any(a not in obs for a in atoms(phi)): raise Refused("ordinary atoms in the claim: not certified yet")
    return rows, phi, obs


class Frame:
    """THE QUESTIONS' PROJECTIONS AND THE LATTICE STEPS ON THEM, as certificate data: what `build` (the lattice verdict)
    and qz_hcert.py (the record of measurements made one after another) both stand on."""
    def __init__(self, obs, used):
        """obs: the questions; used: the names to certify as atoms"""
        try: self.L = J.Lattice(obs)
        except ValueError as e: raise Refused(f"{e} (the judge's verdict here is by the stabilizer path: its certificate is qz_scert.py)")
        L = self.L; self.S = S = L.S; self.n = n = S.n
        if n > MAX_N: raise Refused(f"real dimension {n}: certificates up to {MAX_N}")
        self.I = eye(n)
        self.nodes, self.fm, self.steps, self.atoms, self.of_atom = {}, {}, [], [], {}   # node -> (basis, matrix); node -> its formula (Lean)
        for a in used:
            k = self.add(L.atom[a], None); self.fm[k] = f".atom {k} "; self.of_atom[a] = k; kind, spec = obs[a]
            if kind == "pauli":
                self.atoms.append({"atom": a, "node": k, "kind": "pauli", "spec": spec,
                                   "M": [[Fr(v) for v in row] for row in J.matrix(spec)]})
            else:
                vs = []
                for re_, im_ in J.vectors(spec):
                    vs.append([Fr(v) for v in list(re_) + list(im_)]); vs.append([Fr(-v) for v in im_] + [Fr(v) for v in re_])
                P = self.nodes[k][1]; ws = [[Fr(0)] * n for _ in vs]
                for j in range(n):
                    x = solve_any(vs, [P[i][j] for i in range(n)])
                    for t in range(len(vs)): ws[t][j] = x[t]
                self.atoms.append({"atom": a, "node": k, "kind": "subspace", "spec": spec, "vs": vs, "ws": ws})
    def add(self, basis, f):
        k = f"M{len(self.nodes)}"; self.nodes[k] = (basis, proj(basis, self.n)); self.fm[k] = f; return k
    def neg(self, k):
        m = self.add(self.S.comp(self.nodes[k][0]), f".neg f_{k} "); self.steps.append({"op": "neg", "out": m, "a": k}); return m
    def join(self, a, b):
        nodes = self.nodes
        m = self.add(self.S.join(nodes[a][0], nodes[b][0]), f".or f_{a} f_{b} "); U, V = witness(nodes[a][1], nodes[b][1], nodes[m][1])
        self.steps.append({"op": "join", "out": m, "a": a, "b": b, "U": U, "V": V}); return m
    def meet(self, a, b):
        nodes, I = self.nodes, self.I
        m = self.add(self.S.meet(nodes[a][0], nodes[b][0]), f".and f_{a} f_{b} ")
        U, V = witness(msub(I, nodes[a][1]), msub(I, nodes[b][1]), msub(I, nodes[m][1]))
        self.steps.append({"op": "meet", "out": m, "a": a, "b": b, "U": U, "V": V}); return m
    def val(self, f):                                        # the judge's own reading (Lattice.value), step by step
        if isinstance(f, str): return self.of_atom[f]
        op = f[0]
        if op == "not": return self.neg(self.val(f[1]))
        if op not in FM: raise Refused(f"no lattice reading for {op!r}")
        x, y = self.val(f[1]), self.val(f[2])
        if op == "and": return self.meet(x, y)
        if op == "or": return self.join(x, y)
        if op == "imp": return self.join(self.neg(x), y)
        if op == "xor": return self.join(self.meet(x, self.neg(y)), self.meet(self.neg(x), y))
        if op == "xnor": return self.join(self.meet(x, y), self.meet(self.neg(x), self.neg(y)))
        if op == "nand": return self.neg(self.meet(x, y))
        return self.neg(self.join(x, y))                     # nor
    def flat(self, f):                                       # a formula as it is written, for the last theorem
        if isinstance(f, str): return f"(.atom {self.of_atom[f]})"
        return "(." + FM[f[0]] + " " + " ".join(self.flat(g) for g in f[1:]) + ")"
    def knowledge(self, rows, names):
        """the meet of the settled answers among `names`, starting from the whole space -> (node, its formula)"""
        K = self.add(self.S.full, ".top"); self.steps.append({"op": "one", "out": K}); know = ".top"
        for a in sorted(names):
            st = rows[a].get("status")
            if a in self.of_atom and st in ("verified", "refuted"):
                K = self.meet(K, self.of_atom[a] if st == "verified" else self.neg(self.of_atom[a]))
                know = f"(.and {know} " + (f"(.atom {self.of_atom[a]})" if st == "verified" else f"(.neg (.atom {self.of_atom[a]}))") + ")"
        return K, know


def build(doc):
    """-> the certificate as data (matrices, atoms, steps with witnesses, the two formulas, the verdict); raises Refused"""
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    qz = r["report"].get("qz") or {}
    if not qz.get("lattice"): raise Refused(f"no lattice verdict to certify: {qz.get('note') or qz.get('verdict')}")
    rows, phi, obs = read(doc)
    used = sorted(set(atoms(phi)) | {a for a, x in rows.items() if a in obs and x.get("status") in ("verified", "refuted")})
    fr = Frame(obs, used); n, I, nodes, steps, cert_atoms = fr.n, fr.I, fr.nodes, fr.steps, fr.atoms
    # the knowledge: the meet of the settled answers, starting from the whole space
    K, know = fr.knowledge(rows, [a for a in rows if a in obs])
    X = fr.val(phi); nX = fr.neg(X)
    claim = fr.flat(("not", phi) if MUTANT.get("wire") else phi)
    if MUTANT.get("matrix"):
        b, m = nodes[X]; m = [list(row) for row in m]; m[0][0] = m[0][0] + 1; nodes[X] = (b, m)
    if MUTANT.get("witness"):
        st = [s for s in steps if s["op"] in ("join", "meet")][-1]
        for row in st["U"] + st["V"]: row[0] = row[0] + 1
    if MUTANT.get("atom"):                                   # another question's projection under this atom's name
        a0 = cert_atoms[0]; b, m = nodes[a0["node"]]; nodes[a0["node"]] = (b, msub(I, m))
    verdict = qz["lattice"]["verdict"]
    if MUTANT.get("verdict"): verdict = {"true": "false", "false": "true", "undetermined": "true"}[verdict]
    return {"n": n, "nodes": {k: v[1] for k, v in nodes.items()}, "fm": fr.fm, "atoms": cert_atoms, "steps": steps,
            "K": K, "X": X, "nX": nX, "know": know, "claim_fm": claim, "verdict": verdict, "claim": doc["claim"],
            "judge": qz.get("verdict")}


def _z(x):
    """an integer as the kernel's pair (p, n) = p − n"""
    x = Fr(x)
    if x.denominator != 1: raise Refused(f"internal: {x} is not an integer after clearing denominators")
    return f"({x.numerator}, 0)" if x >= 0 else f"(0, {-x.numerator})"


def _zm(m, k=1):
    return "rows [" + ", ".join("[" + ", ".join(_z(x * k) for x in r) + "]" for r in m) + "]"


def _zv(v, k=1):
    return "ents [" + ", ".join(_z(x * k) for x in v) + "]"


def _lcm(xs):
    import math
    d = 1
    for x in xs: d = d * Fr(x).denominator // math.gcd(d, Fr(x).denominator)
    return d


_B = "{α : Type} (F : OF α) (I : Inv F)"; _H = _B + " (h1 : F.one ≠ F.zero)"
_Z = "F I l nd d (hd F h1)"; _DK = "(by decide +kernel)"


def lean_head(cert, title, imports=("QZ18", "QOF"), opens="ZNet ZRound QZ7 QZ8 QZ9 QZ10 QZ12 QZ14 QZ18"):
    """THE HEAD OF A CERTIFICATE FILE (shared with qz_hcert.py): the questions' projections with their theorems, every
    lattice step, and `Know`. title: d -> the lines of the file's comment. -> (lines, d, fix)"""
    n = cert["n"]; out = []; w = out.append
    # the vectors of a subspace question, cleared of denominators (the same span), and their witnesses re-solved
    for a in cert["atoms"]:
        if a["kind"] == "subspace":
            a["zvs"] = [[x * _lcm(v) for x in v] for v in a["vs"]]
            a["zws"] = [[x / _lcm(v) for x in wv] for v, wv in zip(a["vs"], a["ws"])]
    nums = [x for m in cert["nodes"].values() for r in m for x in r]
    nums += [x for s in cert["steps"] if "U" in s for m in (s["U"], s["V"]) for r in m for x in r]
    nums += [x for a in cert["atoms"] if a["kind"] == "subspace" for wv in a["zws"] for x in wv]
    d = _lcm(nums)
    B, H, Z, DK = _B, _H, _Z, _DK
    for m in imports: w(f"import {m}")
    w(f"open {opens}"); w("")
    for line in title(d): w(line)
    w(""); w("namespace Cert"); w(f"def l : List Nat := {list(range(n))}"); w("theorem nd : NoDup l := ndB_sound l (by decide)")
    w(f"def d : Nat := {d}")
    w("theorem hd {α : Type} (F : OF α) (h1 : F.one ≠ F.zero) : nat F d ≠ F.zero := nat_ne_zero F h1 d (by decide)"); w("")
    for k, m in cert["nodes"].items():
        w(f"def {k} : ZM := {_zm(m, d)}"); w(f"def P{k[1:]} {B} : Mat α := lit F I d {k}")
    w("")
    for a in cert["atoms"]:
        k = a["node"]; P = f"(P{k[1:]} F I)"
        if a["kind"] == "pauli":
            w(f"def Obs_{k} : ZM := {_zm(a['M'])}")
            w(f"/-- `{a['atom']}`: P + P = 1 + O for its observable O ({a['spec']}), so P is the projection on O's +1 eigenvectors -/")
            w(f"theorem atom_{k} {H} : meq l (matAdd F {P} {P}) (matAdd F (matOne F) (zmat F Obs_{k})) ∧")
            w(f"    meq l (matMul F l (matAdd F (matOne F) (zmat F Obs_{k})) {P}) (matAdd F {P} {P}) := pauli_z {Z} {DK}")
        else:
            pairs = ", ".join(f"(({_zv(v)}), ({_zv(x, d)}))" for v, x in zip(a["zvs"], a["zws"]))
            w(f"def Span_{k} : List (ZV × ZV) := [{pairs}]")
            w(f"/-- `{a['atom']}`: the kernel's projection of the document's vectors ({a['spec']}; a + ib as (a, b) with i·v;")
            w("each vector cleared of its denominators - the same span) -/")
            w(f"theorem atom_{k} {H} : meq l {P} (projOf F I l (zvecs F Span_{k})) := span_z {Z} {DK}")
    w("")
    for k in cert["nodes"]:
        f = cert["fm"][k]
        for q in cert["nodes"]: f = f.replace(f"f_{q} ", f"(f_{q} F I) ").replace(f".atom {q} ", f".atom (P{q[1:]} F I) ")
        w(f"def f_{k} {B} : Fm α := {f}")
    w("")
    IS = lambda k: f"theorem is_{k} {H} : Is F l nd (P{k[1:]} F I) (val F I l (f_{k} F I)) :="
    for a in cert["atoms"]: w(f"{IS(a['node'])} is_zatom {Z} {DK}")
    for s in cert["steps"]:
        o = s["out"]
        if s["op"] == "one": w(f"{IS(o)} is_ztop {Z} {DK}")
        elif s["op"] == "neg": w(f"{IS(o)} is_zneg {Z} (is_{s['a']} F I h1) {DK}")
        else:
            w(f"def U_{o} : ZM := {_zm(s['U'], d)}"); w(f"def V_{o} : ZM := {_zm(s['V'], d)}")
            w(f"{IS(o)} is_z{s['op']} {Z} (U := U_{o}) (V := V_{o}) (is_{s['a']} F I h1) (is_{s['b']} F I h1) {DK}")
    w("")
    fix = lambda f: __import__("re").sub(r"\(\.atom (M)(\d+)\)", r"(.atom (P\2 F I))", f)
    w("/-- what the document settles: the meet of its settled answers -/"); w(f"def Know {B} : Fm α := {fix(cert['know'])}")
    return out, d, fix


def lean(cert, also=()):
    """also: more theorems of the same file, for a component of a mixture (qz_mcert.py) - "not_claim": what is known is
    NOT below the claim; "not_neg": it is NOT below the claim's negation (each a witness of a mixture's `undetermined`).
    the Lean file. Every number is an integer over ONE common denominator d; every check is ONE `decide +kernel`
    on integer matrices; the lemmas of QZ18 carry it to any ordered field with an inverse where 1 ≠ 0."""
    def title(d):
        t = [f"/-! THE CERTIFICATE (qz_cert.py, written with AI) of the QZ judge's lattice verdict {cert['verdict']!r}",
             f"for the claim `{cert['claim']}`. The questions:"]
        t += [f"  P{a['node'][1:]} = `{a['atom']}` ({a['kind']}: {a['spec']})" for a in cert["atoms"]]
        t += [f"Every matrix M* is of integers ((p, n) = p − n) and stands for P* = (1/{d})·M* (`QZ18.lit`). The theorems hold over",
              "every ordered field of the kernel with an inverse where 1 ≠ 0; `Cert.verdict_Q` is the kernel's rationals.",
              "The last theorem, `Cert.verdict`, is about the claim's own formula; `Cert.atom_*` tie each projection to its question. -/"]
        return t
    out, d, fix = lean_head(cert, title); w = out.append
    B, H, Z, DK = _B, _H, _Z, _DK
    K, X, nX, v = cert["K"], cert["X"], cert["nX"], cert["verdict"]
    w(f"/-- the claim `{cert['claim']}` -/"); w(f"def Claim {B} : Fm α := {fix(cert['claim_fm'])}"); w("")
    AK = f"(is_{K} F I h1)"
    def st(f, i):                                            # the statement, over the field f with the inverse i
        le = f"Le (matAlg {f} l nd) (val {f} {i} l (Know {f} {i}))"
        yes, no = f"(val {f} {i} l (Claim {f} {i}))", f"(val {f} {i} l (.neg (Claim {f} {i})))"
        return (f"{le} {yes}" if v == "true" else f"{le} {no}" if v == "false" else f"¬ {le} {yes} ∧ ¬ {le} {no}")
    if v == "true":
        w("/-- THE VERDICT true: in the lattice of projections, what is known is below the claim -/")
        w(f"theorem verdict {H} : {st('F', 'I')} := verdict_z {Z} {AK} (is_{X} F I h1) {DK}")
    elif v == "false":
        w("/-- THE VERDICT false: in the lattice of projections, what is known is below the claim's negation -/")
        w(f"theorem verdict {H} : {st('F', 'I')} := verdict_z {Z} {AK} (is_{nX} F I h1) {DK}")
    else:
        w("/-- THE VERDICT undetermined: what is known is below neither the claim nor its negation -/")
        w(f"theorem verdict {H} : {st('F', 'I')} :=")
        w(f"  ⟨verdict_not_z {Z} h1 {AK} (is_{X} F I h1) {DK}, verdict_not_z {Z} h1 {AK} (is_{nX} F I h1) {DK}⟩")
    w("/-- the same over the kernel's rationals -/")
    w(f"theorem verdict_Q : {st('QOF.qOF', 'QZ13.qInv')} := verdict QOF.qOF QZ13.qInv (by decide +kernel)")
    for nm in also:
        node, what = (X, "(val F I l (Claim F I))") if nm == "not_claim" else (nX, "(val F I l (.neg (Claim F I)))")
        w(f"/-- a witness: what is known is NOT below {'the claim' if nm == 'not_claim' else 'the negation of the claim'} -/")
        w(f"theorem {nm} {H} : ¬ Le (matAlg F l nd) (val F I l (Know F I)) {what} := verdict_not_z {Z} h1 {AK} (is_{node} F I h1) {DK}")
    w("end Cert"); w("")
    w("#print axioms Cert.verdict"); w("#print axioms Cert.verdict_Q")
    for nm in also: w(f"#print axioms Cert.{nm}")
    for a in cert["atoms"]: w(f"#print axioms Cert.atom_{a['node']}")
    return "\n".join(out) + "\n"


ZTL_LEAN = str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL/lean")


def kernel_check(path, timeout=600):
    """the Lean kernel on a certificate file -> {"ok", "seconds", "output"}. ok: no error, and the verdict and every
    atom theorem are printed as depending on no axioms. QZ_CERT_LEAN_PATH: extra directories with compiled files."""
    import subprocess, os, time
    lp = os.pathsep.join([x for x in (os.environ.get("QZ_CERT_LEAN_PATH"), ZTL_LEAN + "/.lake/build/lib/lean") if x])
    t0 = time.time()
    try:
        p = subprocess.run(["lean", os.path.abspath(path)], cwd=ZTL_LEAN, env=dict(os.environ, LEAN_PATH=lp),
                           capture_output=True, text=True, timeout=timeout)
        text, code = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired:
        text, code = f"timeout after {timeout} s", 1
    lines = [x for x in text.splitlines() if x.startswith("'Cert.")]
    with open(path, encoding="utf-8") as fh: want = sum(1 for x in fh if x.startswith("#print axioms"))
    ok = (code == 0 and "error" not in text and len(lines) == want and want > 0
          and all(x.endswith("does not depend on any axioms") for x in lines))
    return {"ok": ok, "seconds": round(time.time() - t0, 1), "output": text}


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2:
        print("usage: python3 qz_cert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try:
        c = build(d)
    except Refused as e:
        # THE OTHER CERTIFICATE (2026-11-29): what the matrices cannot reach - more than three qubits - the strings can,
        # where every question is a Pauli string (qz_scert.py over the kernel's QZ27). One door for both.
        import qz_scert
        try:
            c2 = qz_scert.build(d)
        except (Refused, qz_scert.Refused) as e2:      # run as a script this file is `__main__`, and qz_scert's Refused is `qz_cert`'s
            print("refused:", e); print("refused by the stabilizer certificate too:", e2); sys.exit(1)
        with open(args[1], "w", encoding="utf-8") as fh: fh.write(qz_scert.lean(c2))
        print(f"the dense certificate refuses ({e});")
        if c2["verdict"] == "inconsistent":
            print(f"STABILIZER certificate written: {args[1]} ({c2['n']} qubits, verdict INCONSISTENT) - it says \"what is known is "
                  f"the zero subspace\"; no certificate of the claim is written for such a document (every claim would pass)")
        elif c2["verdict"] == "undetermined":
            print(f"STABILIZER certificate written: {args[1]} ({c2['n']} qubits, lattice verdict undetermined, two rows of signs"
                  f") - it says \"what is known lies below neither the claim nor its negation\"; "
                  f"it gives no probability")
        else:
            print(f"STABILIZER certificate written: {args[1]} ({c2['n']} qubits, lattice verdict {c2['verdict']}"
                  + (", by the lattice's order" if c2.get("kind") == "excl" else f", {len(c2['qs'])} questions, {len(c2['common'])} common elements")
                  + f") - it says \"what is known <= the claim{'' if c2['verdict'] == 'true' else chr(39) + 's negation'}\", "
                  f"and that what is known is not the zero subspace - so the opposite does not hold")
        c = None
    if c is not None:
        with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(c))
        print(f"certificate written: {args[1]} ({len(c['nodes'])} matrices, {len(c['steps'])} steps, real dimension {c['n']}, "
              f"lattice verdict {c['verdict']})")
    if "--check" in sys.argv:
        k = kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print(k["output"][:3000]); sys.exit(1)
    else:
        print(f"check it: python3 qz_cert.py {args[0]} {args[1]} --check")
