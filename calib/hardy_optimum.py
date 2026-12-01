# Hardy's optimum (5√5 − 11)/2 ≈ 0.09017, checked numerically (Logik2, 2026-11-28): maximise P(a1=1, b1=1) over real
# two-qubit states and real measurement angles, subject to P(a0=1,b0=1)=0... in Hardy's form:
#   P(A0=0,B0=0)=0, P(A1=1,B0=1)... we use the form of our Hardy check: zeros of (A0+, B1-), (A1-, B0+), (A0-, B0-),
#   target (A1-, B1-). Real states suffice for the known optimum. Many random starts; constraint penalty + SLSQP.
import numpy as np
from scipy.optimize import minimize
def proj(t, plus):  # projector on the +/- eigenvector of cos t Z + sin t X
    v = np.array([np.cos(t / 2), np.sin(t / 2)]) if plus else np.array([-np.sin(t / 2), np.cos(t / 2)])
    return np.outer(v, v)
def parts(x):
    a0, a1, b0, b1 = x[:4]; s = x[4:8]; s = s / np.linalg.norm(s)
    P = lambda A, B: float(s @ np.kron(A, B) @ s)
    zeros = [P(proj(a0, 1), proj(b1, 0)), P(proj(a1, 0), proj(b0, 1)), P(proj(a0, 0), proj(b0, 0))]
    return P(proj(a1, 0), proj(b1, 0)), zeros
rng = np.random.default_rng(0); best = 0
for _ in range(300):
    x0 = rng.uniform(-np.pi, np.pi, 8)
    r = minimize(lambda x: -parts(x)[0], x0, method="SLSQP",
                 constraints=[{"type": "eq", "fun": (lambda x, k=k: parts(x)[1][k])} for k in range(3)], options={"maxiter": 500, "ftol": 1e-14})
    p, z = parts(r.x)
    if r.success and max(z) < 1e-9 and p > best: best = p
print(f"numerical optimum {best:.10f}   (5√5−11)/2 = {(5*5**0.5-11)/2:.10f}   our rational example 1/12 = {1/12:.10f}")
