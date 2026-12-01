# Independent float check of K3/K4 (numpy, no judge code).
import numpy as np
from functools import reduce
P = {"I": np.eye(2), "X": np.array([[0, 1], [1, 0]]), "Y": np.array([[0, -1j], [1j, 0]]), "Z": np.diag([1, -1])}
op = lambda s: reduce(np.kron, [P[c] for c in s])
sq = [["XI", "IX", "XX"], ["IZ", "ZI", "ZZ"], ["XZ", "ZX", "YY"]]
prod = lambda ss: reduce(np.matmul, [op(s) for s in ss])
sign = lambda M: "+I" if np.allclose(M, np.eye(len(M))) else "-I" if np.allclose(M, -np.eye(len(M))) else "?"
print("K3 rows:", [sign(prod(r)) for r in sq], " columns:", [sign(prod([sq[i][j] for i in range(3)])) for j in range(3)])
g = np.zeros(8); g[0] = g[7] = 1 / np.sqrt(2)
print("K4 GHZ expectation:", {s: round(float(np.real(g @ op(s) @ g)), 12) for s in ["XXX", "XYY", "YXY", "YYX"]})
