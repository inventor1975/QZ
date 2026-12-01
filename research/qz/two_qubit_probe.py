# -*- coding: utf-8 -*-
"""QZ probe 4 (2026-11-27, written with AI): two qubits - where a question can be UNASKED AND STILL COMPATIBLE.

The lattice: subspaces of the four-dimensional space of two qubits, in exact rational arithmetic (meet = intersection,
join = span, negation = orthogonal complement). Four atoms: z1, x1 (first qubit up along Z, along X), z2, x2 (second
qubit). z1 and x1 exclude each other as questions, so do z2 and x2; a question on one qubit is compatible with any
question on the other.

A RUN asks one or two compatible questions and gets answers; what is then known is a subspace S. A formula is true
when S lies inside its subspace, false when S lies inside the complement, else undetermined.
An unasked atom is, by the kernel's rule (dilemmas/kochen_specker.py), REDEEMABLE if it is compatible with every asked
one and PERMANENT otherwise. Readings compared with the lattice:

  strict          strong Kleene: every unasked atom not established (the judge's EARNED / REFUTED)
  stable          one hidden value for every unasked atom (the judge's IF STABLE)
  by the stamp    one hidden value for the REDEEMABLE atoms only, permanent ones not established
  by the context  the same, but only when the redeemable atoms of the formula are also compatible with each other

Nothing is assumed about the outcome; the table is printed as it comes out.

MEASURED 2026-11-27 (3244 formulas, 24 runs, 77856 cases):   sound  over  opposite  missed  both silent
  strict                                                      32440     0         0   18064        27352
  stable                                                      34296   160         0   16208        27192
  by the stamp                                                33016     0         0   17488        27352
  by the context                                              32888     0         0   17616        27352
  Judge on a sample of 1500 (seed 20261127): 0 disagreements with strict / stable. Depth 3: two_qubit_depth3.py.
"""
import sys, itertools, collections, random
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import ztljudge
import mo2_probe as m
from rivals_probe import strong

# ---- exact subspaces of Q^4: a subspace is its reduced row echelon basis ----
def rref(rows):
    rows = [[Fr(x) for x in r] for r in rows]; out = []; col = 0
    while rows and col < 4:
        piv = next((r for r in rows if r[col] != 0), None)
        if piv is None: col += 1; continue
        rows.remove(piv); piv = [x / piv[col] for x in piv]
        rows = [[x - r[col] * p for x, p in zip(r, piv)] for r in rows]
        out = [[x - r[col] * p for x, p in zip(r, piv)] for r in out] + [piv]
        rows = [r for r in rows if any(r)]; col += 1
    return tuple(sorted(tuple(r) for r in out))
def join(A, B): return rref(list(A) + list(B))
def comp(A):
    piv = [next(i for i, x in enumerate(r) if x != 0) for r in A]
    free = [j for j in range(4) if j not in piv]; basis = []
    for j in free:
        v = [Fr(0)] * 4; v[j] = Fr(1)
        for r, p in zip(A, piv): v[p] = -r[j]
        basis.append(v)
    return rref(basis)
def meet(A, B): return comp(join(comp(A), comp(B)))
def leq(A, B): return join(A, B) == B

E = [[1 if i == j else 0 for j in range(4)] for i in range(4)]          # index = 2*q1 + q2
ATOM = {"z1": rref([E[0], E[1]]), "z2": rref([E[0], E[2]]),
        "x1": rref([[1, 0, 1, 0], [0, 1, 0, 1]]), "x2": rref([[1, 1, 0, 0], [0, 0, 1, 1]])}
def compatible(u, v): return u == v or u[1] != v[1]
for u in ATOM:                                                          # the physics of the four atoms, checked
    for v in ATOM:
        P, Q = ATOM[u], ATOM[v]
        dist = meet(P, join(Q, comp(Q))) == join(meet(P, Q), meet(P, comp(Q)))
        assert dist == compatible(u, v), (u, v)

def q(f):
    if len(f) == 1: return ATOM[f[0]]
    if f[0] == "~": return comp(q(f[1]))
    return (meet if f[0] == "&" else join)(q(f[1]), q(f[2]))
def formulas(depth):
    level = [(a,) for a in ("z1", "x1", "z2", "x2")]
    for _ in range(depth):
        new = level + [("~", f) for f in level] + [(op, f, g) for op in "&|" for f in level for g in level]
        level = list(dict.fromkeys(new))
    return level
def sv(f, v, free):
    """one hidden value for each atom in `free`, the rest as in v; decided only if every assignment agrees"""
    free = sorted(free); out = set()
    for bits in itertools.product("TF", repeat=len(free)):
        out.add(strong(f, dict(v, **dict(zip(free, bits)))))
        if len(out) > 1: return "U"
    return out.pop()

def runs():
    for a in ("z1", "x1", "z2", "x2"):
        for s in "TF": yield {a: s}
    for a, b in (("z1", "z2"), ("z1", "x2"), ("x1", "z2"), ("x1", "x2")):
        for s, t in itertools.product("TF", repeat=2): yield {a: s, b: t}

NAMES = ("strict", "stable", "by the stamp", "by the context")
def main(depth=2):
    F = formulas(depth); Q = {f: q(f) for f in F}; AT = {f: m.atoms(f) for f in F}
    full = rref(E)
    total = {n: collections.Counter() for n in NAMES}
    by_class = collections.defaultdict(collections.Counter); ex = {}; cases = []
    for asked in runs():
        S = full
        for a, s in asked.items(): S = meet(S, ATOM[a] if s == "T" else comp(ATOM[a]))
        for f in F:
            x = Q[f]; lat = "T" if leq(S, x) else "F" if leq(S, comp(x)) else "U"
            un = AT[f] - set(asked)
            red = {u for u in un if all(compatible(u, a) for a in asked)}; perm = un - red
            v = {a: asked.get(a, "U") for a in ("z1", "x1", "z2", "x2")}
            red_ok = all(compatible(u, w) for u in red for w in red)
            got = {"strict": strong(f, v), "stable": sv(f, v, un), "by the stamp": sv(f, v, red),
                   "by the context": sv(f, v, red) if red_ok else strong(f, v)}
            cls = ("all asked" if not un else "some permanent" if perm else
                   "redeemable, one context" if red_ok else "redeemable, two contexts")
            for n, g in got.items():
                kind = (("missed" if lat != "U" else "both silent") if g == "U" else
                        "over" if lat == "U" else "sound" if lat == g else "opposite")
                total[n][kind] += 1
                if n == "stable":
                    by_class[cls][kind] += 1
                    if kind in ("over", "opposite"):
                        t = m.text(f); k = (cls, kind)
                        if k not in ex or len(t) < len(ex[k][0]): ex[k] = (t, dict(asked), g)
                if n in ("by the stamp", "by the context") and kind in ("over", "opposite"):
                    t = m.text(f); k = (n, kind)
                    if k not in ex or len(t) < len(ex[k][0]): ex[k] = (t, dict(asked), g)
            cases.append((f, asked, un, got))
    print(f"formulas: {len(F)} (depth <= {depth}); runs: {len(list(runs()))}; cases: {len(cases)}")
    hdr = f"{'':28s} {'sound':>7s} {'over':>6s} {'opposite':>9s} {'missed':>7s} {'both silent':>12s}"
    print("\nREADINGS against the lattice\n" + hdr)
    for n in NAMES:
        c = total[n]; print(f"{n:28s} {c['sound']:7d} {c['over']:6d} {c['opposite']:9d} {c['missed']:7d} {c['both silent']:12d}")
    print("\nTHE STABLE READING, by what the formula's unasked atoms are\n" + hdr)
    for cls in ("all asked", "redeemable, one context", "redeemable, two contexts", "some permanent"):
        c = by_class[cls]; print(f"{cls:28s} {c['sound']:7d} {c['over']:6d} {c['opposite']:9d} {c['missed']:7d} {c['both silent']:12d}")
    print("\nshortest examples")
    for k in sorted(ex): print(f"   {k[0]}, {k[1]}: {ex[k][0]}   asked {ex[k][1]}   reading {ex[k][2]}")
    random.seed(20261127); bad = 0; sample = random.sample(cases, 1500)
    for f, asked, un, got in sample:
        mark = {a: asked.get(a, "Z") for a in ("z1", "x1", "z2", "x2")}
        d = ztljudge.judge(m.text(f), mark)["disposition"]
        strict = {"EARNED": "T", "REFUTED": "F"}.get(d, "U")
        stable = {"EARNED": "T", "REFUTED": "F", "EARNED IF STABLE": "T", "REFUTED IF STABLE": "F"}.get(d, "U")
        bad += (strict != got["strict"]) or (stable != got["stable"])
    print(f"\njudge on a sample of {len(sample)} (seed 20261127): disagreements with strict / stable: {bad}")

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
