# -*- coding: utf-8 -*-
"""qz_ncert — the judge's verdict on COUNTED CLAIMS ABOUT A RECORD (`history_counts`: CONFLICT AT c / AGREES AT c) as a
CERTIFICATE the Lean kernel re-checks (2026-12-17, written with AI; stage 3 of the certificates, with Logic2).

For every counted claim: the certificate of qz_hcert.py for the document with that claim, whole, in `Cert.N<i>` - its
sequential probability p (`Cert.N<i>.probability`) - and then on integers (`decide`):

  hoeffding_i   δ·S_N(2·n·r²) ≥ 2·m, S_N the N-th partial sum of exp's series: so 2·exp(−2·n·r²) ≤ δ/m (m counted claims
                hold together - the union bound)
  interval_i    the interval of the counts k/n: [max(0, k/n − r), min(1, k/n + r)]
  inside_i  or  apart_i    where p lies against it
  and the verdict in words: CONFLICT when some claim is apart, AGREES when every one is inside.

NOT a theorem here: Hoeffding's inequality (the premise in which δ has its meaning). That the partial sum is below exp
IS applied since ZTL b52a1da: `hoeffding_i_exp`, by lean/ZExpNatCert `quantile_sound` (zero axioms). LIMITS: those of
qz_hcert.py, and every counted claim must have ONE exact rational probability (a range, or a number with a square
root, is not certified); the verdict NOT CONTRADICTED / NOT COMPARED is not certified.

    python3 research/qz/qz_ncert.py DOC.json OUT.lean --check
"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
import qz_hcert as H
import qz_icert as IC
import stats
from qz_cert import Refused

MUTANT = {}     # TEST-ONLY, each must be refused BY THE KERNEL: "union" the width without the union bound;
                # "interval" the interval narrowed; "side" inside and apart exchanged



def build(doc):
    hc = doc.get("history_counts")
    if not hc: raise Refused("the document has no `history_counts`")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    layer = r["report"]["qz"].get("history_counts") or {}
    v = str(layer.get("verdict") or "")
    if not (v.startswith("CONFLICT AT") or v.startswith("AGREES AT")): raise Refused(f"not certified: the judge says {v or layer!r}")
    conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip(); delta = stats.confidence(conf); m = len(hc)
    base = {k: x for k, x in doc.items() if k not in ("history_counts", "functional", "data", "entanglement")}
    out = {"conf": conf, "delta": delta, "m": m, "judge": v, "claims": []}
    for i, (e, said) in enumerate(zip(hc, layer["claims"]), 1):
        k_, n_ = (int(x) for x in str(e["counts"]).split("/"))
        c = H.build(dict(base, claim=e["claim"]))
        if not c.get("prob"): raise Refused(f"the claim {e['claim']!r} has no single exact probability in its certificate: not certified")
        p = Fr(c["prob"]["p"], c["prob"]["q"])
        rr = stats.sqrt_upper(stats.ln_upper(Fr(2 * (1 if MUTANT.get("union") else m)) / delta) / (2 * n_))
        N = IC._exp_steps(2 * n_ * rr.numerator ** 2, rr.denominator ** 2, 2 * m * delta.denominator, delta.numerator) if not MUTANT.get("union") else 40
        if N is None: raise Refused("internal: no partial sum certifies Hoeffding's width")
        f = Fr(k_, n_); lo, hi = max(Fr(0), f - rr), min(Fr(1), f + rr)
        if MUTANT.get("interval"): lo, hi = lo + rr / 2, hi - rr / 2
        inside = lo <= p <= hi
        if not MUTANT:
            S9 = 10 ** 9; d9 = lambda x: f"{x // S9}.{x % S9:09d}"
            if said.get("interval") != [d9((lo * S9).__floor__()), d9((hi * S9).__ceil__())] or said.get("inside") is not inside:
                raise Refused(f"internal: the certificate's interval for {e['claim']!r} is not the judge's ({said})")
        if MUTANT.get("side"): inside = not inside
        out["claims"].append({"i": i, "claim": e["claim"].strip(), "k": k_, "n": n_, "cert": c, "p": p, "r": rr, "N": N, "lo": lo, "hi": hi, "inside": inside})
    out["verdict"] = "conflict" if any(not x["inside"] for x in out["claims"]) else "agrees"
    if not MUTANT and out["verdict"] != ("conflict" if v.startswith("CONFLICT") else "agrees"): raise Refused("internal: the verdict is not the judge's")
    return out


def lean(m):
    imports, bodies, prints = [], [], []
    for x in m["claims"]:
        ns = f"Cert.N{x['i']}"
        for line in H.lean(x["cert"]).splitlines():
            if line.startswith("import "):
                if line not in imports: imports.append(line)
            elif line.startswith("#print axioms Cert."): prints.append(line.replace("#print axioms Cert.", f"#print axioms {ns}."))
            elif line == "namespace Cert": bodies.append(f"namespace {ns}")
            elif line == "end Cert": bodies.append(f"end {ns}")
            else: bodies.append(line)
        bodies.append("")
    dl = m["delta"]; dN, dD = dl.numerator, dl.denominator; z = lambda v: f"({int(v)} : Int)"
    if "import ZExpNatCert" not in imports: imports.append("import ZExpNatCert")
    out = list(imports) + ["", f"/-! THE CERTIFICATE (qz_ncert.py, written with AI) of the QZ judge's verdict {m['judge']!r} on counted claims about a record,",
                           f"at confidence {m['conf']} (δ = {dN}/{dD}), {m['m']} claim(s) together (the union bound):"]
    out += [f"  N{x['i']}: `{x['claim']}` counted {x['k']}/{x['n']}; its sequential probability {x['p']} is {'INSIDE' if x['inside'] else 'OUTSIDE'} the interval of the counts" for x in m["claims"]]
    out += ["Each claim's own certificate (qz_hcert.py) is below in `Cert.N<i>`; then the arithmetic, on integers.",
            "NOT a theorem here: Hoeffding's inequality (the premise). That a partial sum of exp's series is below exp IS applied: `hoeffding_i_exp` (ZTL lean/ZExpNatCert). -/", ""] + bodies
    out += ["namespace Cert"]
    names = []
    def th(name, stmt, doc):
        out.append(f"/-- {doc} -/"); out.append(f"theorem {name} : {stmt} := by decide +kernel"); names.append(name)
    for x in m["claims"]:
        i, r, k_, n_, p, lo, hi = x["i"], x["r"], x["k"], x["n"], x["p"], x["lo"], x["hi"]
        a_, b_ = 2 * n_ * r.numerator ** 2, r.denominator ** 2
        IC.exp_fact(out.append, names, f"hoeffding_{i}", a_, b_, x["N"], 2 * m["m"] * dD, dN,
                    f"HOEFFDING, claim {i}: with r = {r.numerator}/{r.denominator} the {x['N']}-th partial sum of exp at 2·{n_}·r² is already ≥ 2·{m['m']}/δ")
        low = (f"{z(lo.numerator)} * ({n_} * {r.denominator}) = ({z(k_)} * {r.denominator} - {r.numerator} * {n_}) * {lo.denominator}" if lo != 0 or Fr(k_, n_) == r else
               f"{z(lo.numerator)} = 0 ∧ {z(k_)} * {r.denominator} ≤ {r.numerator} * {n_}")
        high = (f"{z(hi.numerator)} * ({n_} * {r.denominator}) = ({z(k_)} * {r.denominator} + {r.numerator} * {n_}) * {hi.denominator}" if hi != 1 or Fr(k_, n_) + r == 1 else
                f"{z(hi.numerator)} = {hi.denominator} ∧ {z(n_)} * {r.denominator} ≤ {k_} * {r.denominator} + {r.numerator} * {n_}")
        th(f"interval_{i}", f"({low}) ∧ ({high})", f"claim {i}: the interval of {k_}/{n_} is [{lo.numerator}/{lo.denominator}, {hi.numerator}/{hi.denominator}] (cut to [0, 1])")
        if x["inside"]:
            th(f"inside_{i}", f"{z(lo.numerator)} * {p.denominator} ≤ {z(p.numerator)} * {lo.denominator} ∧ {z(p.numerator)} * {hi.denominator} ≤ {z(hi.numerator)} * {p.denominator}",
               f"claim {i}: the probability {p} of `N{i}.probability` lies INSIDE the interval")
        elif p < lo or (MUTANT.get("side") and not p > hi):
            th(f"apart_{i}", f"{z(p.numerator)} * {lo.denominator} < {z(lo.numerator)} * {p.denominator}", f"claim {i}: the probability {p} of `N{i}.probability` is BELOW the interval - the counts exclude it")
        else:
            th(f"apart_{i}", f"{z(hi.numerator)} * {p.denominator} < {z(p.numerator)} * {hi.denominator}", f"claim {i}: the probability {p} of `N{i}.probability` is ABOVE the interval - the counts exclude it")
    out += ["end Cert", ""]
    return "\n".join(out + prints) + "\n" + "".join(f"#print axioms Cert.{nm}\n" for nm in names)


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2: print("usage: python3 qz_ncert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try: m = build(d)
    except Refused as e: print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(m))
    print(f"certificate of counted claims written: {args[1]} (verdict {m['verdict']} at {m['conf']}; " + "; ".join(f"{x['claim']}: p {x['p']} {'in' if x['inside'] else 'OUT of'} [{float(x['lo']):.4f}, {float(x['hi']):.4f}]" for x in m["claims"]) + ")")
    if "--check" in sys.argv:
        k = C.kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print("\n".join(x for x in k["output"].splitlines() if "does not depend" not in x)[:2500]); sys.exit(1)
