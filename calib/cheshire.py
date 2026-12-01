# Third case for F4: the quantum Cheshire cat (Aharonov, Popescu, Rohrlich, Skrzypczyk, NJP 15 (2013) 113015).
# Path L/R ⊗ polarization H/V. Pre (i|L> + |R>)|H>/√2, post (|L>|H> + |R>|V>)/√2.
# Question: does F4's shape (ABL-CERTAIN answers, inconsistent when joined) apply, or is the effect weak-value only?
import numpy as np
L, R = np.array([1, 0]), np.array([0, 1]); H, V = np.array([1, 0]), np.array([0, 1]); D = (H + V) / np.sqrt(2); A_ = (H - V) / np.sqrt(2)
k = np.kron; pr = lambda v: np.outer(v, v.conj())
pre = (1j * k(L, H) + k(R, H)) / np.sqrt(2); post = (k(L, H) + k(R, V)) / np.sqrt(2)
I2 = np.eye(2); PL, PR = pr(L), pr(R)
def weak(Op): return complex(post.conj() @ Op @ pre / (post.conj() @ pre))
def abl(P):
    a = abs(post.conj() @ P @ pre) ** 2; b = abs(post.conj() @ (np.eye(4) - P) @ pre) ** 2; return round(a / (a + b), 12)
sz_hv = pr(H) - pr(V); sz_da = pr(D) - pr(A_)
print("weak values: Π_L", weak(k(PL, I2)), " Π_R", weak(k(PR, I2)),
      " Π_R⊗σ(HV)", weak(k(PR, sz_hv)), " Π_R⊗σ(DA)", weak(k(PR, sz_da)), " Π_L⊗σ(DA)", weak(k(PL, sz_da)))
print("strong ABL: P(in L)", abl(k(PL, I2)), " P(R and D)", abl(k(PR, pr(D))), " P(R and A)", abl(k(PR, pr(A_))),
      " P(R and H)", abl(k(PR, pr(H))), " P(R and V)", abl(k(PR, pr(V))))
