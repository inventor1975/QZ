# -*- coding: utf-8 -*-
"""qz_mcert — the QZ judge's verdict on a document whose state is a MIXTURE (`state`: an ensemble), as a CERTIFICATE
that the Lean kernel re-checks (2026-12-17, written with AI; the shape agreed with Logic2; no new theory of the kernel).

The judge reads such a document once per component - the component standing as the preparation - and puts the answers
together (qz_judge._mixture). The certificate does the same with the certificates that already exist:

  a component        the document with that component as its verified preparation: its own certificate, whole - qz_cert.py
                     (questions of one moment: the lattice verdict) or qz_hcert.py (rows with `at`: the record, and the
                     probability where it is one number), in its own namespace `Cert.C<i>`;
  true / false       EVERY component's certificate says true (false). For positive weights the support of the state is
                     the span of the vectors, and the span lies in a subspace exactly when every vector does;
  undetermined       needs WITNESSES (Logic2): a component where the claim is NOT certain, and a component where its
                     negation is NOT certain (they may be one). Only the witnesses are in the file, and they are named:
                       one moment:  `Cert.C<i>.not_claim` / `Cert.C<j>.not_neg` (or `verdict` of an undetermined component);
                       a record:    `Cert.C<i>.happens*` - a record that can happen where the claim fails / where it holds;
  the probability    (records only - the certificate of one moment gives none, for a pure state either): the components'
                     numbers p_i/q_i are theirs (`Cert.C<i>.probability`); the mixture's p/q is the weighted sum, checked
                     on integers (`Cert.weighted_sum`).

WHAT A READER STILL CHECKS BY EYE: that the vectors and the weights in this file's comment are the document's, and
everything the component certificates say of themselves. NOT CERTIFIED: that the preparation IS this mixture (a ground of
the document), and the linearity itself - "the weight of a record in a mixture is the weighted sum of its weights in the
components" is the definition of a mixture here, not a theorem. LIMITS: those of qz_cert.py and qz_hcert.py (rational
amplitudes, the dimension, the number of measurements); no `evolution` yet.

    python3 research/qz/qz_mcert.py DOC.json OUT.lean --check
"""
import sys, json, re
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
import qz_hcert as H
from qz_cert import Refused
from functional import when

MUTANT = {}     # TEST-ONLY sabotage, each must be refused BY THE KERNEL or by the builder's cross-check:
                # "sum" another total probability; "witness" a component that is no witness named as one;
                # "drop" one component of a `true` left out (the builder must refuse: the file would not say "every")


def build(doc):
    """-> the certificate as data: the verdict, the components' certificates, the witnesses; raises Refused"""
    if doc.get("evolution") is not None: raise Refused(C.EVOLUTION)
    st = doc.get("state")
    if not isinstance(st, dict): raise Refused("the document has no `state` (a mixture): use qz_cert.py / qz_hcert.py")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    qz = r["report"].get("qz") or {}
    mx = qz.get("mixture")
    if qz.get("verdict") == "REFUSED" or not isinstance(mx, dict) or not isinstance(mx.get("components"), list):
        raise Refused(f"no verdict on a mixture to certify: {qz.get('note') or qz.get('verdict')}")
    lat = (qz.get("lattice") or {}).get("verdict")
    if lat not in ("true", "false", "undetermined"): raise Refused(f"the judge's answer {lat!r} is not a lattice verdict: not certified")
    rows = [x for x in doc.get("rows") or [] if isinstance(x, dict)]
    timed = any(when(x) is not None for x in rows)
    names = {x.get("name") for x in rows}; base = {k: v for k, v in doc.items() if k != "state"}
    comps = []
    for i, cm in enumerate(mx["components"], 1):
        nm = next(n_ for n_ in (f"qzmix{i}" + "x" * k for k in range(99)) if n_ not in names)
        prep = {"name": nm, "means": f"component {i} of the declared mixture", "subspace": cm["vector"], "status": "verified",
                "ground": "declared-mixture", "observable_ground": "declared-mixture"}
        d_i = dict(base, rows=rows + [prep])
        try: c_i = (H if timed else C).build(d_i)
        except Refused as e: raise Refused(f"component {i} ({cm['vector']}): {e}")
        if c_i["verdict"] != cm["verdict"]:
            raise Refused(f"internal: component {i} is {cm['verdict']!r} for the judge and {c_i['verdict']!r} for its certificate")
        comps.append({"i": i, "weight": Fr(cm["weight"]), "vector": cm["vector"], "verdict": cm["verdict"], "cert": c_i,
                      "said": cm.get("probability")})
    vs = [c["verdict"] for c in comps]
    mine = "true" if set(vs) == {"true"} else "false" if set(vs) == {"false"} else "undetermined"
    if mine != lat: raise Refused(f"internal: the components give {mine!r}, the judge says {lat!r}")
    out = {"verdict": lat, "claim": doc["claim"], "timed": timed, "judge": qz.get("verdict"), "prob": None, "witness": None}
    if lat == "undetermined":
        wa = next(c for c in comps if c["verdict"] != "true")       # the claim is not certain there
        wb = next(c for c in comps if c["verdict"] != "false")      # its negation is not certain there
        if MUTANT.get("witness"): wa = next((c for c in comps if c["verdict"] == "true"), wa)
        out["witness"] = (wa["i"], wb["i"])
        keep = [c for c in comps if c["i"] in (wa["i"], wb["i"])]
        for c in keep:
            c["also"] = ()
            if not timed:
                need = []
                if c is wa and c["verdict"] == "false" or (MUTANT.get("witness") and c is wa and c["verdict"] == "true"): need.append("not_claim")
                if c is wb and c["verdict"] == "true": need.append("not_neg")
                c["also"] = tuple(need)
    else:
        keep = comps
        for c in keep: c["also"] = ()
        if MUTANT.get("drop"): keep = keep[1:]
        if len(keep) != len(mx["components"]): raise Refused("internal: a verdict true / false needs EVERY component's certificate")
    out["comps"] = keep; out["all"] = [(str(c["weight"]), c["vector"], c["verdict"]) for c in comps]
    # THE PROBABILITY (records): every component's own number, and the weighted sum on integers
    said = (qz.get("probability") or {}).get("exact")
    if timed and said is not None:
        ps = []
        for c in comps:
            pr = c["cert"].get("prob")
            p_i = Fr(pr["p"], pr["q"]) if pr else Fr(1) if c["verdict"] == "true" else Fr(0) if c["verdict"] == "false" else None
            if p_i is None: ps = None; break
            ps.append((c["i"], c["weight"], p_i, bool(pr)))
        try: total = Fr(said)
        except ValueError: total = None                              # an irrational number: not certified
        if ps is not None and total is not None:
            if sum(w * p for _, w, p, _ in ps) != total: raise Refused(f"internal: the weighted sum is not the judge's {said}")
            if MUTANT.get("sum"): total = total + Fr(1, 7)
            out["prob"] = {"parts": ps, "total": total}
            if lat == "undetermined": out["comps"] = comps           # the sum names every component's number
            for c in out["comps"]: c.setdefault("also", ())
    return out


def lean(m):
    """the Lean file: the components' certificates, each whole in `Cert.C<i>`, then the mixture's own lines"""
    imports, bodies, prints = [], [], []
    for c in m["comps"]:
        text = (H.lean(c["cert"]) if m["timed"] else C.lean(c["cert"], also=c["also"]))
        ns = f"Cert.C{c['i']}"
        for line in text.splitlines():
            if line.startswith("import "):
                if line not in imports: imports.append(line)
            elif line.startswith("#print axioms Cert."): prints.append(line.replace("#print axioms Cert.", f"#print axioms {ns}."))
            elif line == "namespace Cert": bodies.append(f"namespace {ns}")
            elif line == "end Cert": bodies.append(f"end {ns}")
            else: bodies.append(line)
        bodies.append("")
    v = m["verdict"]; out = list(imports) + [""]
    out += [f"/-! THE CERTIFICATE (qz_mcert.py, written with AI) of the QZ judge's verdict {v!r} for the claim `{m['claim']}`",
            "on a MIXTURE: the system was prepared in one of these vectors (weight, vector, the component's own verdict):"]
    out += [f"  C{i}: {w}  ({vec})  {vd}" for i, (w, vec, vd) in enumerate(m["all"], 1)]
    if v in ("true", "false"):
        out += [f"The verdict {v}: EVERY component's certificate below says {v} (`Cert.C<i>.verdict`); the support of the state is",
                "the span of the vectors, and a span lies in a subspace exactly when every vector does."]
    else:
        a, b = m["witness"]
        how = ("a record that can happen (`happens*`)" if m["timed"] else "`not_claim` / `not_neg`, or `verdict` of an undetermined component")
        out += [f"The verdict undetermined, by WITNESSES: in C{a} the claim is not certain, in C{b} its negation is not certain",
                f"({how}). Only the witnesses' certificates are below" + (" - and, for the probability, every component's." if m["prob"] else ".")]
    out += ["NOT a theorem here: that the preparation is this mixture, and that a mixture's weights add (its definition). -/", ""]
    out += bodies
    if m["prob"]:
        parts, total = m["prob"]["parts"], m["prob"]["total"]
        den = 1
        for _, w, p, _ in parts: den *= w.denominator * p.denominator
        lhs = " + ".join(f"{w.numerator} * {p.numerator} * {den // (w.denominator * p.denominator)}" for _, w, p, _ in parts)
        out += ["namespace Cert",
                "/-- THE PROBABILITY of the mixture: the weighted sum of the components' numbers "
                + ", ".join(f"C{i}: {w} of {p}" + ("" if has else " (its verdict)") for i, w, p, has in parts)
                + f" is {total} - on integers, over the common denominator {den} -/",
                f"theorem weighted_sum : ({lhs}) * {total.denominator} = {total.numerator} * {den} := by decide", "end Cert", ""]
        prints.append("#print axioms Cert.weighted_sum")
    return "\n".join(out + prints) + "\n"


if __name__ == "__main__":
    args = [a for a in sys.argv[1:] if a != "--check"]
    if len(args) != 2: print("usage: python3 qz_mcert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(args[0], encoding="utf-8") as fh: d = json.load(fh)
    try: m = build(d)
    except Refused as e: print("refused:", e); sys.exit(1)
    with open(args[1], "w", encoding="utf-8") as fh: fh.write(lean(m))
    print(f"certificate of a mixture written: {args[1]} (verdict {m['verdict']}, {len(m['comps'])} of {len(m['all'])} component certificates"
          + (f", witnesses C{m['witness'][0]} and C{m['witness'][1]}" if m["witness"] else "")
          + (f", probability {m['prob']['total']}" if m["prob"] else "") + ")")
    if "--check" in sys.argv:
        k = C.kernel_check(args[1])
        print(("KERNEL: CHECKED, zero axioms" if k["ok"] else "KERNEL: NOT CHECKED") + f" ({k['seconds']} s)")
        if not k["ok"]: print(k["output"][:3000]); sys.exit(1)
