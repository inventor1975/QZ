# T5 (⇐) by a FORMULA, not a search (Logik2, 2026-11-30; written with AI). The 8 distinct correlator vectors of the 16
# stable readings are the points of {±1}^4 with an even number of −1: four antipodal pairs ±h_k along the rows of the
# Hadamard matrix (h1 ++++, h2 ++−−, h3 +−+−, h4 +−−+), mutually orthogonal. With y_k = <E, h_k>/4, E = Σ y_k h_k, and
#   E is a mixture of stable readings  <=>  |y1|+|y2|+|y3|+|y4| <= 1  <=>  16 linear inequalities: |E_i| <= 1 and the 8 CHSH.
# The mixture is explicit: weight |y_k| on sign(y_k)·h_k, the rest 1 − Σ|y_k| half on h1, half on −h1.
# Checked here in EXACT rational arithmetic against the LP of fine_check.py on random boxes (and on rational grid points).
import itertools, sys
from fractions import Fraction as Q
import numpy as np
from fine_check import mixture as lp_mixture
H = [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
def stable_vertices():
    out = set()
    for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
        A, B = (a0, a1), (b0, b1); out.add(tuple(A[x] * B[y] for x in (0, 1) for y in (0, 1)))
    return out
V = stable_vertices()
assert V == {tuple(s * c for c in h) for h in H for s in (1, -1)}, "the 8 correlator vertices are ±h_k"
def ineqs(E):                       # the 16: Σ_k s_k <E,h_k> <= 4 for every sign vector s
    d = [sum(e * c for e, c in zip(E, h)) for h in H]
    return all(sum(s * x for s, x in zip(S, d)) <= 4 for S in itertools.product((1, -1), repeat=4))
def weights(E):                     # vertex -> weight, by the formula
    y = [sum(e * c for e, c in zip(E, h)) / 4 for h in H]
    w = {}
    for yk, h in zip(y, H):
        v = tuple((1 if yk >= 0 else -1) * c for c in h); w[v] = w.get(v, 0) + abs(yk)
    r = 1 - sum(abs(t) for t in y)
    w[H[0]] = w.get(H[0], 0) + r / 2; m = tuple(-c for c in H[0]); w[m] = w.get(m, 0) + r / 2
    return w
def reproduces(E, w):
    return all(x >= 0 for x in w.values()) and sum(w.values()) == 1 and \
        all(sum(wt * v[i] for v, wt in w.items()) == E[i] for i in range(4))
# the 16 inequalities ARE |E_i| <= 1 and the 8 CHSH
def chsh_and_cube(E):
    cube = all(abs(e) <= 1 for e in E)
    e = [[E[0], E[1]], [E[2], E[3]]]
    chsh = all(abs(sum(e[x][y] * (-1 if (x, y) == bad else 1) for x in (0, 1) for y in (0, 1))) <= 2 for bad in itertools.product((0, 1), repeat=2))
    return cube and chsh
rng = np.random.default_rng(7); n = agree_lp = agree_f = local = 0; bad = []
for _ in range(20000):
    E = tuple(Q(int(rng.integers(-60, 61)), 50) for _ in range(4))      # rationals in [−1.2, 1.2], many outside the polytope
    inside = ineqs(E); w = weights(E)
    lp = lp_mixture(np.array([float(x) for x in E])) if all(abs(x) <= 1 for x in E) else False
    n += 1; local += inside
    agree_f += (inside == reproduces(E, w)) and (inside == chsh_and_cube(E))
    agree_lp += (inside == lp)
    if inside != reproduces(E, w) or inside != chsh_and_cube(E): bad.append(E)
print(f"{n} rational boxes: inside {local}; 16 inequalities == (|E|<=1 and 8 CHSH) == the formula's weights valid: {agree_f}/{n}")
print(f"  == the LP of fine_check.py (independent, floating): {agree_lp}/{n}")
tsir_like = (Q(7, 10), Q(7, 10), Q(7, 10), Q(-7, 10))                    # S = 2.8 > 2
print(f"  S = 2.8 box: inside {ineqs(tsir_like)}, the formula's least weight {min(weights(tsir_like).values())} (negative = no mixture)")
sys.exit(0 if not bad and agree_lp == n else 1)
