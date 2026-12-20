# -*- coding: utf-8 -*-
"""qz_guard - the compatibility guard of QZ over the ZTL judge (2026-11-27, the curator: "Да, в приватной"). With AI.

THE BOUNDARY IT GUARDS (measured, research/qz/degree_probe.py and research/qz/zfl_cases.py). The kernel's degree calculus is defined over
"every joint distribution" of the events (zdegree's own header); questions that cannot be asked together have no joint
distribution, so this is the edge of where the calculus applies, not an error in it (Logik2, 2026-11-27). Nothing in
ZFL states or checks that edge: it lets a document carry the degrees of two
questions that cannot be asked together (z1 = 1 and x1 = 0.5 in the state |00>). Both numbers are true. What is not
true is the classical calculus that joins them: the kernel's range for `z1 & x1` is [1/2, 1/2], the judge says EARNED,
and the probability is 0. Across contexts the kernel's range missed the true probability in 8296 of 48048 cases;
inside one context in 0 of 23320. The range that uses order only (min for &, max for |, 1 - p for ~) missed in 0.

THE RULE. A row may name its question:  "observable": "ZI"  (a Pauli string, one letter per qubit, optional sign).
Whether two questions can be asked together is COMPUTED from the strings, never declared. For the claim's atoms:
  * all pairwise compatible (or no observables named)  -> the judge's report stands as it is;
  * some pair incompatible                             -> the degree is replaced by the order-only range and judged
       against `need` by the same thresholds; `independent` and `if_stable` are dropped; an "IF STABLE" disposition
       of the judge is reported as not available (the lattice can refute what every stable reading earns:
       ZTL/lean/QZ1.lean, stable_refuted_by_lattice). The judge's strict verdicts stand everywhere (ZTL/lean/QZ3.lean,
       earned_sound and refuted_sound).
A decided degree verdict that uses a told (unverified) degree is held ON CREDIT - here for any told degree in the
claim, which is stricter than the kernel (it caps only what the answer rests on).

The kernel is not edited: this is a wrapper around zfl.run.     python3 research/qz/test_qz_guard.py
"""
import sys
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import zfl
from ztljudge import formalize

def pauli(s):
    """the letters of a signed Pauli string. CAPITALS ONLY, one sign at most (2026-11-29, Logic2's probe: "iZ" was read
    as the two-qubit IZ - small letters were accepted - so a phase written in front silently became a qubit)"""
    t = s.strip(); body = t[1:] if t[:1] in ("+", "-") else t
    if not body or set(body) - set("IXYZ"):
        small = bool(body) and not (set(body.upper()) - set("IXYZ"))
        raise ValueError(f"not a Pauli string: {t!r}" + (" - its letters are the capitals I, X, Y, Z, with one sign in front at most "
                         "(a small i reads as a phase, and i times a Pauli string is not an observable)" if small else ""))
    return body
def commute(p, q):
    """two Pauli strings commute iff they differ, both non-trivially, at an even number of places"""
    p, q = pauli(p), pauli(q)
    if len(p) != len(q): raise ValueError(f"different numbers of qubits: {p}, {q}")
    return sum(1 for a, b in zip(p, q) if a != "I" and b != "I" and a != b) % 2 == 0

def atoms(phi):
    return {phi} if isinstance(phi, str) else set().union(*[atoms(g) for g in phi[1:]])
def interval_of(row):
    d = (row.get("degree") or "").strip()
    if d:
        if d.startswith("["):
            lo, hi = (Fr(x.strip()) for x in d.strip("[]").split(","))
            return lo, hi
        return Fr(d), Fr(d)
    return {"verified": (Fr(1), Fr(1)), "refuted": (Fr(0), Fr(0))}.get(row.get("status"), (Fr(0), Fr(1)))
def order_range(phi, iv):
    """what order alone gives: sound in every lattice with a monotone probability and P(~x) = 1 - P(x)"""
    if isinstance(phi, str): return iv[phi]
    op = phi[0]
    if op == "not": lo, hi = order_range(phi[1], iv); return 1 - hi, 1 - lo
    if op in ("and", "or", "imp", "nand", "nor"):
        a = order_range(("not", phi[1]) if op == "imp" else phi[1], iv); b = order_range(phi[2], iv)
        if op in ("and", "nand"): r = (Fr(0), min(a[1], b[1]))
        else: r = (max(a[0], b[0]), Fr(1))
        return (1 - r[1], 1 - r[0]) if op in ("nand", "nor") else r
    return Fr(0), Fr(1)                                   # xor, xnor: order says nothing

def run(doc, _commute=commute):
    r = zfl.run(doc)
    if not r.get("ok"): return r
    phi = formalize(doc["claim"]); rows = {x["name"]: x for x in doc["rows"]}
    obs = {a: rows[a]["observable"] for a in sorted(atoms(phi)) if a in rows and (rows[a].get("observable") or "").strip()}
    names = sorted(obs)
    bad = [[a, b] for i, a in enumerate(names) for b in names[i + 1:] if not _commute(obs[a], obs[b])]
    rep = r["report"]
    qz = {"observables": obs, "incompatible": bad, "context": "none named" if not obs else "several" if bad else "one"}
    rep["qz"] = qz
    if not bad: return r
    disp = (rep.get("judge") or {}).get("disposition", "")
    if "IF STABLE" in disp:
        qz["if_stable"] = f"not available: {disp} assumes one value at every occurrence, and {bad[0][0]} and {bad[0][1]} cannot be asked together"
        qz["disposition"] = "OPEN"
    if "degree" in rep:
        old = rep["degree"]
        lo, hi = order_range(phi, {a: interval_of(rows[a]) if a in rows else (Fr(0), Fr(1)) for a in atoms(phi)})
        new = {"interval": [str(lo), str(hi)], "kernel_interval": old.get("interval"), "replaced": True,
               "why": "the claim joins questions that cannot be asked together; only the order-only range holds there"}
        if "need" in old:
            need = Fr(old["need"]); new["need"] = old["need"]
            v = "EARNED" if lo >= need else "REFUTED" if hi < need else "OPEN"
            told = sorted(a for a in atoms(phi) if a in rows and (rows[a].get("degree") or "").strip()
                          and rows[a].get("status") != "verified")
            if v != "OPEN" and told: new["polarity"] = "toward T" if v == "EARNED" else "toward F"; v = "ON CREDIT"; new["rests_on_told"] = told
            new["verdict"] = v
        rep["degree"] = new
    return r
