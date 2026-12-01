# -*- coding: utf-8 -*-
"""QZ probe 3 (2026-11-27, written with AI): one level deeper, where the distributive law itself can be written.

Depth 3 = a connective over two formulas of depth <= 2 (and the negations). The two readings that probe 2 found to
be the judge's two layers are computed in plain Python on EVERY case; the judge itself is asked on a fixed sample
and must agree with them there.

MEASURED 2026-11-27 (182410 new formulas, 729640 cases):   sound   over  opposite  missed  both silent
  strict (strong Kleene)                                  364820      0         0  262248       102572
  stable (supervaluation)                                 428372  14240      4576  194120        88332
  Shortest contrary case: ((a & b) | ~b) & a at a=T - every stable reading T, lattice value 0; the judge says
  "F, EARNED IF STABLE". Judge on a sample of 600 (seed 20261127): 0 disagreements with the two readings.
"""
import sys, collections, random
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import ztljudge
import mo2_probe as m
from rivals_probe import strong, superval

def main():
    base = m.formulas(2)
    deep = [("~", f) for f in base] + [(op, f, g) for op in "&|" for f in base for g in base]
    deep = [f for f in deep if f not in set(base)]
    runs = (("a", "T", "a"), ("a", "F", "A"), ("b", "T", "b"), ("b", "F", "B"))
    rows = {"strict (strong Kleene)": collections.Counter(), "stable (supervaluation)": collections.Counter()}
    first_opp = []; cases = []
    for asked, val, state in runs:
        other = "b" if asked == "a" else "a"
        for f in deep:
            x = m.q(f)
            lat = "T" if m.leq(state, x) else "F" if m.leq(state, m.neg(x)) else "U"
            v = {asked: val, other: "U"}
            got = {"strict (strong Kleene)": strong(f, v), "stable (supervaluation)": superval(f, v, other)}
            for name, g in got.items():
                c = rows[name]
                if g == "U": c["missed" if lat != "U" else "both silent"] += 1
                elif lat == "U": c["over"] += 1
                elif lat == g: c["sound"] += 1
                else:
                    c["opposite"] += 1
                    if name.startswith("stable"): first_opp.append((len(m.text(f)), m.text(f), asked, val, g, x))
            cases.append((f, asked, val, other, got))
    print(f"new formulas of depth 3: {len(deep)}; runs: 4; cases: {len(cases)}")
    print(f"{'reading':26s} {'sound':>8s} {'over':>7s} {'opposite':>9s} {'missed':>8s} {'both silent':>12s}")
    for name, c in rows.items():
        print(f"{name:26s} {c['sound']:8d} {c['over']:7d} {c['opposite']:9d} {c['missed']:8d} {c['both silent']:12d}")
    first_opp.sort()
    print("\nshortest cases where the stable reading and the lattice say the contrary:")
    for _, t, asked, val, g, x in first_opp[:4]:
        r = ztljudge.judge(t, {asked: val, ("b" if asked == "a" else "a"): "Z"})
        print(f"   {t}   [asked {asked}={val}]  stable reading {g}, lattice value {x};  judge: {r['verdict']}, {r['disposition']}")
    # the judge on a fixed sample: its two layers must be these two readings
    random.seed(20261127); sample = random.sample(cases, 600); bad = 0
    for f, asked, val, other, got in sample:
        d = ztljudge.judge(m.text(f), {asked: val, other: "Z"})["disposition"]
        strict = {"EARNED": "T", "REFUTED": "F"}.get(d, "U")
        stable = {"EARNED": "T", "REFUTED": "F", "EARNED IF STABLE": "T", "REFUTED IF STABLE": "F"}.get(d, "U")
        bad += (strict != got["strict (strong Kleene)"]) or (stable != got["stable (supervaluation)"])
    print(f"\njudge on a sample of {len(sample)} (seed 20261127): disagreements with the two readings: {bad}")

if __name__ == "__main__":
    main()
