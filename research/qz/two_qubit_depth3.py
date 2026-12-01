# -*- coding: utf-8 -*-
"""QZ probe 5 (2026-11-27, written with AI): two qubits at depth 3, where a reading can be CONTRARY to the lattice.

Depth 3 = one connective over two formulas of depth <= 2: about 21 million formulas. They are not walked one by one:
two formulas of depth <= 2 with the same subspace AND the same three-valued table (81 rows: each of the four atoms
T, F or not established) behave alike in every reading and every run, so the census runs over pairs of such classes,
each pair weighted by the number of formulas it stands for. Negations add nothing new at this depth for the question
asked (a negation swaps true and false in the lattice and in every reading at once), so only & and | are walked.

MEASURED 2026-11-27 (212 classes; 21047072 formulas, 24 runs, 505129728 cases; 4 min 11 s):
                                     sound       over   opposite      missed  both silent
  strict                         210470720          0          0   151865840    142793168
  stable                         232417088    2340800     200896   129718576    140452368
  by the stamp                   217445568       3584          0   144890992    142789584
  by the stamp, split by the redeemable atoms the formula depends on:
    none in play                 174120096          0          0
    redeemable, one context       22161440          0          0
    redeemable, two contexts      21164032       3584          0
  So "compatible with everything asked" is not enough for the stable reading: the redeemable atoms must be compatible
  with each other too. Inside one context: no error in 67 million cases.
"""
import sys, itertools, collections
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import two_qubit_probe as t
from rivals_probe import strong

AT = ("z1", "x1", "z2", "x2")
ROWS = list(itertools.product("TFU", repeat=4)); IDX = {r: i for i, r in enumerate(ROWS)}
def table(f): return tuple(strong(f, dict(zip(AT, r))) for r in ROWS)
def kand(x, y): return "F" if "F" in (x, y) else "T" if (x, y) == ("T", "T") else "U"
def kor(x, y): return "T" if "T" in (x, y) else "F" if (x, y) == ("F", "F") else "U"
AND = {(x, y): kand(x, y) for x in "TFU" for y in "TFU"}; OR = {(x, y): kor(x, y) for x in "TFU" for y in "TFU"}

def read(tab, asked, free):
    """one hidden value for each atom in `free`; the other unasked atoms not established"""
    out = set()
    for bits in itertools.product("TF", repeat=len(free)):
        v = dict(asked); v.update(zip(free, bits))
        out.add(tab[IDX[tuple(v.get(a, "U") for a in AT)]])
        if len(out) > 1: return "U"
    return out.pop()
def depends(tab, u):
    i = AT.index(u)
    return any(tab[IDX[r]] != tab[IDX[r[:i] + (x,) + r[i + 1:]]] for r in ROWS for x in "TFU")

def main():
    F = t.formulas(2)
    cls = collections.Counter((t.q(f), table(f)) for f in F)
    keys = list(cls); print(f"formulas of depth <= 2: {len(F)}; classes (same subspace, same table): {len(keys)}")
    runs = list(t.runs()); full = t.rref(t.E)
    S = []
    for asked in runs:
        s = full
        for a, v in asked.items(): s = t.meet(s, t.ATOM[a] if v == "T" else t.comp(t.ATOM[a]))
        un = [a for a in AT if a not in asked]
        red = [u for u in un if all(t.compatible(u, a) for a in asked)]
        S.append((asked, s, un, red))
    names = ("strict", "stable", "by the stamp")
    total = {n: collections.Counter() for n in names}; split = collections.defaultdict(collections.Counter)
    mcache = {}; ex = {}; n_formulas = 0
    for (qa, ta), (qb, tb) in itertools.product(keys, repeat=2):
        w = cls[(qa, ta)] * cls[(qb, tb)]
        for opname, opq, optab in (("&", t.meet, AND), ("|", t.join, OR)):
            k = (opname, qa, qb)
            if k not in mcache: mcache[k] = opq(qa, qb); mcache[("c", mcache[k])] = t.comp(mcache[k])
            x = mcache[k]; xc = mcache[("c", x)]
            tab = tuple(optab[p] for p in zip(ta, tb)); n_formulas += w
            dep = None
            for asked, s, un, red in S:
                lat = "T" if t.leq(s, x) else "F" if t.leq(s, xc) else "U"
                got = {"strict": read(tab, asked, []), "stable": read(tab, asked, un), "by the stamp": read(tab, asked, red)}
                for n, g in got.items():
                    kind = (("missed" if lat != "U" else "both silent") if g == "U" else
                            "over" if lat == "U" else "sound" if lat == g else "opposite")
                    total[n][kind] += w
                    if n == "by the stamp":
                        if dep is None: dep = {u for u in AT if depends(tab, u)}
                        r = [u for u in red if u in dep]
                        c = ("no redeemable atom in play" if not r else "redeemable, one context"
                             if all(t.compatible(u, v) for u in r for v in r) else "redeemable, two contexts")
                        split[c][kind] += w
                        if kind in ("over", "opposite"): ex.setdefault((c, kind), (opname, dict(asked), g))
    print(f"depth-3 formulas stood for: {n_formulas}; runs: {len(runs)}; cases: {n_formulas * len(runs)}")
    hdr = f"{'':30s} {'sound':>11s} {'over':>10s} {'opposite':>10s} {'missed':>11s} {'both silent':>12s}"
    print("\nREADINGS against the lattice\n" + hdr)
    for n in names:
        c = total[n]; print(f"{n:30s} {c['sound']:11d} {c['over']:10d} {c['opposite']:10d} {c['missed']:11d} {c['both silent']:12d}")
    print("\nBY THE STAMP, split by the redeemable atoms the formula really depends on\n" + hdr)
    for cname in ("no redeemable atom in play", "redeemable, one context", "redeemable, two contexts"):
        c = split[cname]; print(f"{cname:30s} {c['sound']:11d} {c['over']:10d} {c['opposite']:10d} {c['missed']:11d} {c['both silent']:12d}")
    for k, v in sorted(ex.items()): print("  example class:", k, v)

if __name__ == "__main__":
    main()
