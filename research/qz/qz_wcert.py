# -*- coding: utf-8 -*-
"""qz_wcert — the ARITHMETIC of the judge's entanglement verdict (`entanglement`: ENTANGLED AT c / NOT SHOWN AT c) as a
certificate the Lean kernel re-checks (2026-12-17, written with AI; stage 3 of the certificates, with Logic2).

entangle.py reads a witness F = Σ_P w_P·c_P = v'·rho^TB·v from the published coefficients c_P ± errors and says
ENTANGLED only when the whole interval of F lies below 0. Here, on integers (`decide`):

  estimate, sigma, quantile, interval    exactly as in qz_icert.py - the witness is a linear functional of published
                                         estimates, its coefficients the weights w_P (`CoefVal`), its constant w_II
  witness_verdict                        the high end of the interval is below 0 (ENTANGLED), or it is not (NOT SHOWN)

WHAT IS NOT A THEOREM HERE, said aloud - this file is the arithmetic and nothing more:
  (1) Peres' criterion (a separable state has a positive partial transpose, so F ≥ 0 for every v) is a theorem of
      the kernel since ZTL 9515f42 (lean/QZ31 `peres`, `form_add`, `form_smul`) - CITED here, not applied; (2) that the weights ARE (1/4)·v'·P^TB·v for the vector named below - computed by entangle.py in
      exact rationals, read here by eye; (3) the probability rule behind k and δ (the premise). That a partial sum
      of exp's series is below exp IS applied (`quantile_exp`, ZTL/lean/ZExpNatCert `quantile_sound`).
NOT SHOWN is not "separable"; where the outcomes are reconstructed the verdict is conditional (the judge's standing).

    python3 research/qz/qz_wcert.py DOC.json OUT.lean --check
"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
import qz_icert as IC
import functional as FN
import stats
from qz_cert import Refused

MUTANT = {}     # TEST-ONLY, refused BY THE KERNEL: "verdict" the other verdict; (the arithmetic's own: qz_icert.MUTANT)


def build(doc):
    e = doc.get("entanglement")
    if e is None: raise Refused("the document has no `entanglement`")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    rep = r["report"]["qz"].get("entanglement") or {}
    v = str(rep.get("verdict") or "")
    if not (v.startswith("ENTANGLED AT") or v.startswith("NOT SHOWN AT")): raise Refused(f"not certified: the judge says {v or rep!r}: {rep.get('note')}")
    if rep.get("found_from_data"):
        raise Refused("not certified: the vector was found from the same estimates, so no level holds for it - name it as `witness`")
    conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip(); delta = stats.confidence(conf)
    wt = {p: Fr(x) for p, x in rep["witness"]["weights"].items()}
    terms = [(wt.get("II", Fr(0)), [])] + [(x, [p]) for p, x in wt.items() if p != "II"]
    m = IC.estimates(terms, e, delta)
    if not IC.MUTANT and rep["interval"] != [FN._dec(m["lo"], m["lo"])[0], FN._dec(m["hi"], m["hi"])[1]]:
        raise Refused(f"internal: the certificate's interval is not the judge's ({rep['interval']})")
    verdict = "entangled" if m["hi"] < 0 else "not shown"
    if not IC.MUTANT and verdict != ("entangled" if v.startswith("ENTANGLED") else "not shown"): raise Refused("internal: the verdict is not the judge's")
    if MUTANT.get("verdict"): verdict = "not shown" if verdict == "entangled" else "entangled"
    m.update(conf=conf, delta=delta, verdict=verdict, judge=v, vector=rep["witness"]["vector"], found=rep["witness"]["found"], weights=wt,
             standing=rep.get("standing"))
    return m


def lean(m):
    out, names = IC.body(m, compare=False); hi = m["hi"]
    head = [f"/-! THE CERTIFICATE (qz_wcert.py, written with AI) of the ARITHMETIC of the QZ judge's verdict {m['judge'][:40]!r}:",
            f"the witness F = v'·rho^TB·v for v = ({', '.join(m['vector'])}) ({m['found']}),",
            "F = " + " + ".join(f"({x})·{'1' if p == 'II' else '<' + p + '>'}" for p, x in m["weights"].items()) + ",",
            f"read from the published coefficients; its interval at confidence {m['conf']} is [{float(m['lo']):.9f}, {float(hi):.9f}].",
            "Peres' criterion is a theorem of the kernel, CITED and not applied here: ZTL lean/QZ31 `peres` (a sum of products with weights ≥ 0 ⇒ 0 ≤ Re F(v, pt ρ) for every v), `form_add`, `form_smul` (F is linear in ρ).",
            "NOT a theorem here: that these weights are (1/4)·v'·P^TB·v for the state's decomposition, the probability rule.",
            f"The judge's standing: {m['standing']}. -/", "", "namespace Cert"]
    if m["verdict"] == "entangled":
        stmt, doc_ = f"({hi.numerator} : Int) < 0", "ENTANGLED: the whole interval of the witness lies below 0"
    else:
        stmt, doc_ = f"(0 : Int) ≤ {hi.numerator}", "NOT SHOWN: the interval of the witness reaches 0 (not a verdict of separability)"
    out += [f"/-- {doc_} (the high end is {hi.numerator}/{hi.denominator}) -/", f"theorem witness_verdict : {stmt} := by decide +kernel", "end Cert", ""]
    names.append("witness_verdict")
    return IC.with_import("\n".join(head + out)) + "".join(f"#print axioms Cert.{nm}\n" for nm in names)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2: print("usage: python3 qz_wcert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try: m = build(d)
    except Refused as e: print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(m))
    print(f"certificate of an entanglement witness's arithmetic written: {args[1]} (verdict {m['verdict']} at {m['conf']}, interval [{float(m['lo']):.6f}, {float(m['hi']):.6f}])")
    if "--check" in sys.argv:
        k = C.kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print("\n".join(x for x in k["output"].splitlines() if "does not depend" not in x)[:2500]); sys.exit(1)
