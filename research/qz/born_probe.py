# -*- coding: utf-8 -*-
"""QZ probe 6 (2026-11-27, written with AI): where the logic is silent, what does the quantum PROBABILITY say?

The curator's idea: the cases the strict reading leaves open - does quantum probability settle them? Two qubits,
depth <= 2 (two_qubit_probe.py), the 16 runs that ask two compatible questions: what is known is then one state, and
every formula has an exact Born probability in it (rational arithmetic). Counted: the probability of each formula,
against what the lattice, the strict reading and the ZTL letter say.

MEASURED 2026-11-27 (3244 formulas, 16 runs, 51904 cases):
  lattice true <-> P = 1 (18128), false <-> P = 0 (18128), undetermined <-> 0 < P < 1 (15648), no exception.
  Strict reading silent in 25952: P = 0 in 5152, P = 1 in 5152, between in 15648
  (P = 1/2: 10080; 1/4 and 3/4: 2592 each; 1/3 and 2/3: 192 each).
  Each formula comes with its mirror (P and 1 - P counts are equal): "half true, half false" is the census, not physics.
"""
import sys, collections
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import ztljudge
import mo2_probe as m, two_qubit_probe as t
from rivals_probe import strong

def solve(G, b):
    n = len(G); A = [list(r) + [x] for r, x in zip(G, b)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0); A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0: A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [A[r][n] for r in range(n)]
def born(B, psi):
    """the probability that the state psi is found in the subspace with basis B"""
    if not B: return Fr(0)
    Bp = [sum(x * y for x, y in zip(r, psi)) for r in B]
    G = [[sum(x * y for x, y in zip(r, s)) for s in B] for r in B]
    y = solve(G, Bp)
    return sum(a * b for a, b in zip(Bp, y)) / sum(x * x for x in psi)

def main():
    F = t.formulas(2); Q = {f: t.q(f) for f in F}; full = t.rref(t.E)
    lat_p = collections.Counter(); silent = collections.Counter(); letterF = collections.Counter()
    for asked in t.runs():
        if len(asked) != 2: continue
        S = full
        for a, s in asked.items(): S = t.meet(S, t.ATOM[a] if s == "T" else t.comp(t.ATOM[a]))
        assert len(S) == 1; psi = S[0]
        mark = {a: asked.get(a, "Z") for a in ("z1", "x1", "z2", "x2")}
        v = {a: asked.get(a, "U") for a in ("z1", "x1", "z2", "x2")}
        for f in F:
            x = Q[f]; p = born(x, psi)
            assert p + born(t.comp(x), psi) == 1
            lat = "true" if t.leq(S, x) else "false" if t.leq(S, t.comp(x)) else "undetermined"
            lat_p[(lat, p)] += 1
            if strong(f, v) == "U":
                silent[p] += 1
                if ztljudge.judge(m.text(f), mark)["verdict"] == "F": letterF[p] += 1
    print("LATTICE against the probability (cases):")
    for (lat, p), n in sorted(lat_p.items(), key=lambda kv: (kv[0][0], kv[0][1])): print(f"   lattice {lat:13s} P = {str(p):5s} {n:7d}")
    print("\nWHERE THE STRICT READING IS SILENT, the probability is:")
    for p, n in sorted(silent.items()): print(f"   P = {str(p):5s} {n:7d}")
    print("\nOF THOSE, WHERE THE ZTL LETTER IS F, the probability is:")
    for p, n in sorted(letterF.items()): print(f"   P = {str(p):5s} {n:7d}")

if __name__ == "__main__":
    main()
