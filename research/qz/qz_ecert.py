# -*- coding: utf-8 -*-
"""qz_ecert — the QZ judge's verdict on a record with EVOLUTION between the moments (`evolution`), as a CERTIFICATE
that the Lean kernel re-checks (2026-12-17, written with AI; the shape agreed with Logic2: stage (a), no new theory).

The judge reads every question asked later than a step pulled back through it (qz_judge._evolution). The certificate:

  the record         the certificate of qz_hcert.py, whole, for the document with the questions ALREADY pulled back
                     (its verdict, its probability, everything it says of itself);
  the pull-back      for every pulled question, on integers (`decide`): with O the projection of the question AS THE
                     DOCUMENT WRITES IT (`Cert.orig_*`: the kernel's projection of the document's vectors, or of its
                     Pauli string) and W the product of the steps before its moment, the first step rightmost,
                         d·(Wᵀ·O·W) = (w²·e)·M      (`Cert.pulled_*`)
                     where M/d is the projection the record's theorems are about, O/e the document's question, W/w the
                     evolution. The matrices are real, of twice the dimension (a + ib as [[a, −b], [b, a]]): there the
                     conjugate transpose is the transpose;
  every step         is unitary, from both sides: Uᵀ·U = u²·1 and U·Uᵀ = u²·1 on integers (`Cert.unitary_*`,
                     `Cert.counitary_*` - on a square matrix one follows from the other, but the kernel's lemmas ask
                     for both as evidence).

THE GENERAL LEMMAS these computed facts are the premises of are in the kernel since 2026-12-17 (Logic2, stage (b), zero
axioms): ZTL/lean/QZ17 `good_cj` - Wᵀ·P·W of a symmetric projection is a symmetric projection when W·Wᵀ = 1; and
ZTL/lean/QZ30 `weight_evolve` - the weight of a record with a step W between its questions equals the weight of the
record with the later questions pulled back, X ↦ Wᵀ·X·W, for any lengths, step by step. Their two premises are
PROVED here for every step, in the field (`Cert.step_*`: Wᵀ·W = 1 and W·Wᵀ = 1 for W = (1/u)·U, lifted from the integer
checks by QZ18 `lit_mul_eq`, `lit_one`). SAID ALOUD: the lemmas themselves are not yet APPLIED to the record's own
theorems - that the record certified above IS the pulled-back one of the document's record is read from `pulled_*`. A reader checks by eye: that `U_*` are the document's steps, in the order of their moments, and what
qz_hcert.py names for itself. LIMITS: rational numbers; those of qz_hcert.py; no `state` (a mixture) beside it yet.

    python3 research/qz/qz_ecert.py DOC.json OUT.lean --check
"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
import qz_hcert as H
from qz_cert import Refused
from functional import when

MUTANT = {}     # TEST-ONLY sabotage, each must be refused BY THE KERNEL:
                # "transpose" W and its transpose exchanged; "order" the steps multiplied in the wrong order;
                # "orig" another question in place of the document's; "unitary" one number of a step changed


def _real(m):
    """a complex matrix as (re, im) rows -> the real matrix [[Re, -Im], [Im, Re]]"""
    n = len(m); re_ = [[Fr(x) for x in r[0]] for r in m]; im_ = [[Fr(x) for x in r[1]] for r in m]
    return [re_[i] + [-x for x in im_[i]] for i in range(n)] + [im_[i] + re_[i] for i in range(n)]


def _mm(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def build(doc):
    """-> the certificate as data; raises Refused"""
    ev = doc.get("evolution")
    if ev is None: raise Refused("the document has no `evolution`: use qz_hcert.py")
    if doc.get("state") is not None: raise Refused("`evolution` beside a mixture: not certified yet")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    qz = r["report"].get("qz") or {}
    hs = qz.get("history")
    if not hs or not hs.get("evolution"): raise Refused(f"no record with evolution to certify: {qz.get('note') or qz.get('verdict')}")
    rows = {x["name"]: x for x in doc.get("rows") or [] if isinstance(x, dict) and isinstance(x.get("name"), str)}
    obs = {}
    for a, x in rows.items():
        if (x.get("observable") or "").strip(): obs[a] = ("pauli", x["observable"])
        elif (x.get("subspace") or "").strip(): obs[a] = ("subspace", x["subspace"])
    texts = [x.get("unitary") or "" for x in ev] + [s for k, s in obs.values() if k == "subspace"]
    if any(t in s for s in texts for t in ("r2", "r3", "r6")): raise Refused("numbers with square roots: not certified yet (rationals only)")
    make, info = J._evolution(doc, rows)
    L = make(obs); n2 = L.S.n
    steps = sorted(((when({"at": x.get("after")}), J.vectors(x["unitary"])) for x in ev), key=lambda z: z[0])
    US = [(t, _real(m)) for t, m in steps]
    pulled = info["pulled_back"]                                   # name -> the moments of the steps it went through
    # THE DOCUMENT WITH THE QUESTIONS ALREADY PULLED BACK: the judge's own subspaces, written as vectors
    new_rows = []
    for x in doc.get("rows") or []:
        a = x.get("name") if isinstance(x, dict) else None
        if a in pulled:
            n = n2 // 2
            vec = lambda v: " ".join(f"{v[i]}:{v[n + i]}" if v[n + i] != 0 else f"{v[i]}" for i in range(n))
            x = {k: v for k, v in x.items() if k != "observable"}; x["subspace"] = "; ".join(vec(v) for v in L.atom[a])
        new_rows.append(x)
    d2 = {k: v for k, v in doc.items() if k != "evolution"}; d2["rows"] = new_rows
    c = H.build(d2)
    q2 = J.run(d2)["report"]["qz"]; h2 = q2.get("history") or {}
    if (hs.get("verdict"), (hs.get("probability") or {}).get("exact")) != (h2.get("verdict"), (h2.get("probability") or {}).get("exact")):
        raise Refused("internal: the document with the questions pulled back is judged differently from the document with `evolution`")
    fr = c["frame"]; d = c["d"]
    fr0 = C.Frame(obs, sorted(a for a in pulled if a in fr.of_atom))    # the questions as the document writes them
    eye = [[Fr(int(i == j)) for j in range(n2)] for i in range(n2)]
    out = {"h": c, "verdict": c["verdict"], "judge": qz.get("verdict"), "claim": doc["claim"], "n": n2, "d": d, "steps": [], "pulls": []}
    for i, (t, U) in enumerate(US, 1):
        u = C._lcm([x for row in U for x in row]); Uz = [[x * u for x in row] for row in U]
        if MUTANT.get("unitary") and i == 1: Uz = [list(row) for row in Uz]; Uz[0][0] += 1
        out["steps"].append({"i": i, "after": str(t), "u": u, "Uz": Uz})
    for a0 in fr0.atoms:
        a = a0["atom"]; t = when(rows[a])
        idx = [s["i"] for s, (ts, _) in zip(out["steps"], US) if ts < t]           # in the order of time
        W = eye
        for i in idx: W = _mm([[Fr(x) for x in row] for row in out["steps"][i - 1]["Uz"]], W)   # W = U_last · ... · U_first
        w = 1
        for i in idx: w *= out["steps"][i - 1]["u"]
        O = fr0.nodes[a0["node"]][1]
        if MUTANT.get("orig"): O = [[eye[i][j] - O[i][j] for j in range(n2)] for i in range(n2)]
        vs_z = ws_z = None
        if a0["kind"] == "subspace":
            vs_z = [[x * C._lcm(v) for x in v] for v in a0["vs"]]; ws_z = [[x / C._lcm(v) for x in wv] for v, wv in zip(a0["vs"], a0["ws"])]
        e = C._lcm([x for row in O for x in row] + ([x for wv in ws_z for x in wv] if ws_z else []))
        M = fr.nodes[fr.of_atom[a]][1]
        Wt = [list(col) for col in zip(*W)]
        if not MUTANT and _mm(_mm(Wt, O), W) != [[x * w * w for x in row] for row in M]:
            raise Refused(f"internal: the pulled-back projection of {a!r} is not Wᵀ·O·W")
        out["pulls"].append({"atom": a, "node": fr.of_atom[a], "steps": idx, "w": w, "e": e, "O": O, "kind": a0["kind"], "spec": a0["spec"],
                             "obs": a0.get("M"), "vs": vs_z, "ws": ws_z})
    return out


def lean(m):
    """the Lean file: qz_hcert's, and before its end the steps and the pull-backs"""
    text = H.lean(m["h"]); cut = text.index("\nend Cert\n")
    B, Hh, DK = C._B, C._H, C._DK
    out = []; w = out.append; names = []
    w(""); w("/-! THE EVOLUTION (qz_ecert.py): the record above is of the questions ALREADY pulled back; here the kernel checks,")
    w("on integers, that each of them is Wᵀ·O·W for the document's own question O and the product W of the steps before its")
    w("moment, and that every step is unitary. Real matrices of twice the dimension: a + ib is [[a, −b], [b, a]]. -/")
    for s in m["steps"]:
        w(f"/-- the step after the moment {s['after']}: U = (1/{s['u']})·U_{s['i']} -/"); w(f"def U_{s['i']} : ZM := {C._zm(s['Uz'])}")
        u, i = s["u"], s["i"]; HU = f"(hu_{i} F h1)"
        w(f"theorem hu_{i} {{α : Type}} (F : OF α) (h1 : F.one ≠ F.zero) : nat F {u} ≠ F.zero := nat_ne_zero F h1 {u} (by decide)")
        w(f"theorem unitary_{i} : zchk l (zmm l (ztr U_{i}) U_{i}) (zscM {u} (zone {u})) = true := by decide +kernel")
        w(f"theorem counitary_{i} : zchk l (zmm l U_{i} (ztr U_{i})) (zscM {u} (zone {u})) = true := by decide +kernel")
        w(f"/-- THE STEP IN THE FIELD: W = (1/{u})·U_{i} has Wᵀ·W = 1 and W·Wᵀ = 1 - the two premises of QZ30.weight_evolve and of QZ17.good_cj -/")
        w(f"theorem step_{i} {Hh} : meq l (matMul F l (tr (lit F I {u} U_{i})) (lit F I {u} U_{i})) (matOne F) ∧")
        w(f"    meq l (matMul F l (lit F I {u} U_{i}) (tr (lit F I {u} U_{i}))) (matOne F) :=")
        w(f"  ⟨fun i j hi hj => ((lit_mul_eq F I l {u} {HU} (zchk_sound unitary_{i})) i j hi hj).trans")
        w(f"      ((lit_one F I l {u} {HU} (zchk_sound (by decide +kernel : zchk l (zone {u}) (zone {u}) = true))) i j hi hj),")
        w(f"   fun i j hi hj => ((lit_mul_eq F I l {u} {HU} (zchk_sound counitary_{i})) i j hi hj).trans")
        w(f"      ((lit_one F I l {u} {HU} (zchk_sound (by decide +kernel : zchk l (zone {u}) (zone {u}) = true))) i j hi hj)⟩")
        names += [f"unitary_{i}", f"counitary_{i}", f"step_{i}"]
    for p in m["pulls"]:
        k = p["node"]; e = p["e"]; idx = p["steps"] if not MUTANT.get("order") else list(reversed(p["steps"]))
        W = f"U_{idx[0]}"
        for i in idx[1:]: W = f"(zmm l U_{i} {W})"                                   # the later step on the left
        w(f"/-- `{p['atom']}` AS THE DOCUMENT WRITES IT ({p['kind']}: {p['spec']}): its projection is (1/{e})·O_{k} -/")
        w(f"def O_{k} : ZM := {C._zm(p['O'], e)}")
        w(f"theorem he_{k} {{α : Type}} (F : OF α) (h1 : F.one ≠ F.zero) : nat F {e} ≠ F.zero := nat_ne_zero F h1 {e} (by decide)")
        PO = f"(lit F I {e} O_{k})"; Ze = f"F I l nd {e} (he_{k} F h1)"
        if p["kind"] == "pauli":
            w(f"def ObsO_{k} : ZM := {C._zm(p['obs'])}")
            w(f"theorem orig_{k} {Hh} : meq l (matAdd F {PO} {PO}) (matAdd F (matOne F) (zmat F ObsO_{k})) ∧")
            w(f"    meq l (matMul F l (matAdd F (matOne F) (zmat F ObsO_{k})) {PO}) (matAdd F {PO} {PO}) := pauli_z {Ze} {DK}")
        else:
            pairs = ", ".join(f"(({C._zv(v)}), ({C._zv(x, e)}))" for v, x in zip(p["vs"], p["ws"]))
            w(f"def SpanO_{k} : List (ZV × ZV) := [{pairs}]")
            w(f"theorem orig_{k} {Hh} : meq l {PO} (projOf F I l (zvecs F SpanO_{k})) := span_z {Ze} {DK}")
        w(f"/-- the evolution before the moment of `{p['atom']}` (steps {p['steps']}, the first rightmost): (1/{p['w']})·W_{k} -/")
        w(f"def W_{k} : ZM := {W}")
        left, right = (f"(ztr W_{k})", f"W_{k}") if not MUTANT.get("transpose") else (f"W_{k}", f"(ztr W_{k})")
        w(f"/-- THE PULL-BACK of `{p['atom']}`: {m['d']}·(Wᵀ·O·W) = ({p['w']}²·{e})·{k}, on integers - the projection {k}/{m['d']} of the record's")
        w(f"theorems is Wᵀ·(O/{e})·W with W/{p['w']} the evolution -/")
        w(f"theorem pulled_{k} : zchk l (zscM {m['d']} (zmm l (zmm l {left} O_{k}) {right})) (zscM ({p['w']} * {p['w']} * {e}) {k}) = true := by decide +kernel")
        names += [f"orig_{k}", f"pulled_{k}"]
    return text[:cut] + "\n" + "\n".join(out) + text[cut:] + "".join(f"#print axioms Cert.{nm}\n" for nm in names)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2: print("usage: python3 qz_ecert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try: m = build(d)
    except Refused as e: print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(m))
    print(f"certificate of a record with evolution written: {args[1]} (verdict {m['verdict']}, {len(m['steps'])} step(s), "
          f"{len(m['pulls'])} question(s) pulled back, real dimension {m['n']})")
    if "--check" in sys.argv:
        k = C.kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print(k["output"][:3000]); sys.exit(1)
