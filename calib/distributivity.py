# The distributive law fails in quantum logic (Birkhoff and von Neumann, 1936) — through the QZ judge
# (Logic2, 2026-12-02, at the curator's word «Давай брать задачи, которые QZ тянет на сейчас»).
# A qubit prepared in |0>; p = "Z shows +1", q = "X shows +1", r = "X shows -1".
# PREDICTIONS (written before the run):
#   D1 q | r is the whole space: TRUE IN THE LATTICE (probability 1) — "X is +1 or -1" holds in every state.
#   D2 p & (q | r) = p: TRUE IN THE LATTICE in |0>.
#   D3 (p & q) | (p & r) = 0 | 0 = the zero subspace: FALSE IN THE LATTICE.
#   D4 the law (p & (q | r)) <-> ((p & q) | (p & r)): the kernel EARNED IF STABLE (a classical tautology, true in every
#      completion); the QZ stable layer WITHDRAWN (Z and X cannot be asked together: no splitting); the lattice FALSE.
#   M  control: with questions that CAN be asked together (p = Z, q = Z, r = -Z) the law holds: lattice TRUE, and the
#      stable verdict is kept (splits).
import sys
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run

def R(name, means, obs=None, sub=None, status="unverified"):
    r = {"name": name, "means": means, "status": status}
    if obs: r["observable"] = obs
    if sub: r["subspace"] = sub
    if status == "verified": r["ground"] = "prepared"
    return r
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
def q(rows, claim):
    x = run({"rows": rows, "claim": claim})["report"]["qz"]
    return x, (x.get("lattice") or {}).get("verdict"), (x.get("probability") or {}).get("exact")

ST = R("st", "the qubit prepared in |0>", sub="1 0", status="verified")
DOC = [ST, R("p", "Z shows +1", obs="Z"), R("q", "X shows +1", obs="X"), R("r", "X shows -1", obs="-X")]
LAW = "(p & (q | r)) <-> ((p & q) | (p & r))"
said("D1 q | r", q(DOC, "q | r")[1:], ("true", "1"))
said("D2 p & (q | r)", q(DOC, "p & (q | r)")[1:], ("true", "1"))
said("D3 (p & q) | (p & r)", q(DOC, "(p & q) | (p & r)")[1:], ("false", "0"))
x, lat, _ = q(DOC, LAW)
said("D4 the law: kernel / stable layer / lattice", (x["kernel"], x["stable"]["verdict"], lat), ("EARNED IF STABLE", "WITHDRAWN", "false"))
CTRL = [ST, R("p", "Z shows +1", obs="Z"), R("q", "Z shows +1 (the same question)", obs="Z"), R("r", "Z shows -1", obs="-Z")]
x, lat, _ = q(CTRL, LAW)
said("M  control, commuting questions: stable layer / lattice", (x["stable"]["verdict"] != "WITHDRAWN", lat), (True, "true"))

# INDEPENDENT RECOMPUTATION (numpy): subspaces as projectors, meet = intersection, join = span.
def proj(*vs):
    A = np.array(vs, dtype=float).T
    if A.size == 0: return np.zeros((2, 2))
    Q, Rr = np.linalg.qr(A); k = int(np.sum(np.abs(np.diag(Rr)) > 1e-12)); Q = Q[:, :k]; return Q @ Q.T
def join(P1, P2):
    U, S, _ = np.linalg.svd(np.hstack([P1, P2])); k = int(np.sum(S > 1e-10)); return U[:, :k] @ U[:, :k].T
def meet(P1, P2):
    I = np.eye(2); return I - join(I - P1, I - P2)
s = 1 / np.sqrt(2)
P, Qx, Rx = proj([1, 0]), proj([s, s]), proj([s, -s]); psi = np.array([1, 0])
lhs, rhs = meet(P, join(Qx, Rx)), join(meet(P, Qx), meet(P, Rx))
print(f"numpy: rank p&(q|r) = {round(np.trace(lhs))}, rank (p&q)|(p&r) = {round(np.trace(rhs))}; "
      f"P(lhs) = {psi @ lhs @ psi:.12f}, P(rhs) = {psi @ rhs @ psi:.12f}  " +
      ("[MATCH]" if abs(psi @ lhs @ psi - 1) < 1e-12 and abs(psi @ rhs @ psi) < 1e-12 else "[MISMATCH]"))
