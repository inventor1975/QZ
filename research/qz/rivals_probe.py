# -*- coding: utf-8 -*-
"""QZ probe 2 (2026-11-27, written with AI): is it ZTL that fits the quantum lattice, or would another logic do as well?

The same 1208 cases as mo2_probe.py (MO2, 302 formulas over ~ & |, 4 runs). Each READING turns a case into
T, F or no decision; the lattice says true, false or undetermined. Counted per reading:
  sound      decided, and the lattice says the same
  over       decided, the lattice is undetermined
  opposite   decided, the lattice says the contrary
  missed     not decided, the lattice is decided
Lukasiewicz's three-valued logic has the same ~ & | as strong Kleene, so on this language it is the same row.

MEASURED 2026-11-27 (1208 cases):            sound  over  opposite  missed  both silent
  strong Kleene (= Lukasiewicz here)           604     0         0     376          228
  weak Kleene (Bochvar)                        148     0         0     832          228
  supervaluation (one hidden value)            668    16         0     312          212
  ZTL tables alone (the letter)                792   224       188       0            4
  ZTL judge: EARNED / REFUTED                  604     0         0     376          228     same values as strong Kleene, case by case
  ZTL judge: + IF STABLE                       668    16         0     312          212     = supervaluation
"""
import sys, collections
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import ztljudge
import mo2_probe as m

def strong(f, v):
    if len(f) == 1: return v[f[0]]
    if f[0] == "~": return {"T": "F", "F": "T", "U": "U"}[strong(f[1], v)]
    x, y = strong(f[1], v), strong(f[2], v)
    if f[0] == "&": return "F" if "F" in (x, y) else "T" if (x, y) == ("T", "T") else "U"
    return "T" if "T" in (x, y) else "F" if (x, y) == ("F", "F") else "U"
def weak(f, v):                      # Bochvar / weak Kleene: one U anywhere and the whole is U
    if len(f) == 1: return v[f[0]]
    parts = [weak(g, v) for g in f[1:]]
    if "U" in parts: return "U"
    return strong((f[0],) + tuple((p,) for p in parts), {"T": "T", "F": "F"})
def superval(f, v, other):           # one hidden value for the unasked atom, the same at every occurrence
    out = {strong(f, dict(v, **{other: o})) for o in "TF"}
    return out.pop() if len(out) == 1 else "U"

def main():
    rows = collections.OrderedDict((k, collections.Counter()) for k in (
        "strong Kleene (= Lukasiewicz here)", "weak Kleene (Bochvar)", "supervaluation (one hidden value)",
        "ZTL tables alone (the letter)", "ZTL judge: EARNED / REFUTED", "ZTL judge: + IF STABLE"))
    for asked, val, state in (("a", "T", "a"), ("a", "F", "A"), ("b", "T", "b"), ("b", "F", "B")):
        other = "b" if asked == "a" else "a"
        for f in m.formulas(2):
            x = m.q(f)
            lat = "T" if m.leq(state, x) else "F" if m.leq(state, m.neg(x)) else "U"
            v = {asked: val, other: "U"}
            r = ztljudge.judge(m.text(f), {asked: val, other: "Z"})
            d = r["disposition"]
            reads = {
                "strong Kleene (= Lukasiewicz here)": strong(f, v),
                "weak Kleene (Bochvar)": weak(f, v),
                "supervaluation (one hidden value)": superval(f, v, other),
                "ZTL tables alone (the letter)": r["verdict"] if r["verdict"] in "TF" else "U",
                "ZTL judge: EARNED / REFUTED": {"EARNED": "T", "REFUTED": "F"}.get(d, "U"),
                "ZTL judge: + IF STABLE": {"EARNED": "T", "REFUTED": "F", "EARNED IF STABLE": "T",
                                           "REFUTED IF STABLE": "F"}.get(d, "U"),
            }
            for name, got in reads.items():
                c = rows[name]
                if got == "U": c["missed" if lat != "U" else "both silent"] += 1
                elif lat == "U": c["over"] += 1
                elif lat == got: c["sound"] += 1
                else: c["opposite"] += 1
    print(f"{'reading':38s} {'sound':>6s} {'over':>6s} {'opposite':>9s} {'missed':>7s} {'both silent':>12s}")
    for name, c in rows.items():
        print(f"{name:38s} {c['sound']:6d} {c['over']:6d} {c['opposite']:9d} {c['missed']:7d} {c['both silent']:12d}")

if __name__ == "__main__":
    main()
