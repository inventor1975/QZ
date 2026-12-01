# T5 measurement (Fine 1982, in ZTL terms): a no-signalling CHSH box (four ±1 correlators E(x,y), marginals 0 for
# simplicity: the standard correlator form) is a MIXTURE OF STABLE READINGS (one value per question A0 A1 B0 B1, the 16
# deterministic assignments) iff all 8 CHSH inequalities |E00 + E01 + E10 − E11| ≤ 2 (and its sign/position variants) hold.
# Checked by exact LP feasibility (scipy, highs) on random correlator vectors in [−1,1]^4 near the boundary. Logik2, 28.11.
import itertools, numpy as np
from scipy.optimize import linprog
det = []
for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
    A, B = (a0, a1), (b0, b1); det.append([A[x] * B[y] for x in (0, 1) for y in (0, 1)])
det = np.array(det, float).T                         # 4 x 16: correlators of each stable reading
def mixture(E):                                       # exists w >= 0, sum w = 1, det @ w = E ?
    r = linprog(np.zeros(16), A_eq=np.vstack([det, np.ones(16)]), b_eq=np.append(E, 1), bounds=[(0, None)] * 16, method="highs")
    return r.status == 0
def chsh_ok(E, tol=1e-12):
    e = E.reshape(2, 2)
    return all(abs(sum(e[x, y] * (-1 if (x, y) == bad else 1) for x in (0, 1) for y in (0, 1))) <= 2 + tol for bad in itertools.product((0, 1), repeat=2))
rng = np.random.default_rng(1); agree = disagree = 0; n_local = 0
for _ in range(20000):
    E = rng.uniform(-1, 1, 4) * rng.choice([1.0, 1.0, 1.3])   # some boxes beyond the cube are clipped below
    E = np.clip(E, -1, 1)
    m, c = mixture(E), chsh_ok(E); n_local += m
    agree += (m == c); disagree += (m != c)
tsir = np.array([1, 1, 1, -1]) / np.sqrt(2)
print(f"random boxes: {agree} agree, {disagree} disagree (mixture of stable readings <=> all 8 CHSH); local {n_local}/20000")
print(f"Tsirelson box (S = 2√2): mixture {mixture(tsir)}, CHSH {chsh_ok(tsir)}  (expected False, False)")
