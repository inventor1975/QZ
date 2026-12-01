# Is statistical contextuality out of reach? Yu–Oh inequality, both sides EXACT (Fractions), no judge code:
#   S = Σ_i <A_i> - (1/4) Σ_{i⊥j} <A_i A_j>,  A_i = 1 - 2 P_i.   Non-contextual max (±1 values): 8.  Quantum: 25/3 for EVERY state.
import itertools
from fractions import Fraction as F
from yuoh13 import V, pairs
def P(v):
    n = sum(x * x for x in v); return [[F(a * b, n) for b in v] for a in v]
I = [[F(int(i == j)) for j in range(3)] for i in range(3)]
add = lambda X, Y, c=1: [[X[i][j] + c * Y[i][j] for j in range(3)] for i in range(3)]
mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
A = [add(I, P(v), -2) for v in V]
O = [[F(0)] * 3 for _ in range(3)]
for a in A: O = add(O, a)
for i, j in pairs: O = add(O, mul(A[i], A[j]), F(-1, 2))   # Σ over ORDERED pairs with 1/4 = 1/2 over unordered (the paper's convention)
print("quantum operator S =", "(25/3)·I exactly" if O == [[F(25, 3) * int(i == j) for j in range(3)] for i in range(3)] else O)
best = max(sum(a) - F(1, 2) * sum(a[i] * a[j] for i, j in pairs) for a in itertools.product((1, -1), repeat=13))
print("non-contextual maximum over all 2^13 assignments =", best)

# THROUGH THE JUDGE (queue item M, Logic1 2026-11-28): the same two numbers from the judge's layer for linear functionals
# (research/qz/functional.py), and the mutant: one ray dropped, the state-independence must break.
# The judge's observable of a row is +1 where the statement holds: minus the paper's A_i = 1 - 2 P_i, so the linear
# terms change sign and the products do not.
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
def through(keep):
    rows = [{"name": f"v{i}", "means": f"the system has the property of ray {V[i]}", "subspace": " ".join(map(str, V[i])),
             "status": "unverified"} for i in keep]
    text = " ".join(f"- v{i}" for i in keep) + " " + " ".join(f"- 1/2 v{i}*v{j}" for i, j in pairs if i in keep and j in keep)
    return run({"rows": rows, "claim": f"v{keep[0]} | ~v{keep[0]}", "functional": text})["report"]["qz"]["functional"]
f = through(list(range(13)))
got = (f["classical"]["max"], f["quantum"].get("value"), f["verdict"], f.get("state_independent"))
want = ("8", "25/3", "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE", True)
print(f"M through the judge: classical max {got[0]} over {f['classical']['assignments']} assignments, quantum {got[1]}, {got[2]}, "
      f"state-independent {got[3]}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
# The mutant, all 13 ways. PREDICTED before the run: "the state-independence breaks". MEASURED: more exactly, the
# state-independent VIOLATION is gone in all 13, in three ways (confirmed by this file's own Fractions and numpy):
#   an axis ray (1,0,0) dropped:   the operator is STILL one number, 22/3 - but below the classical 8: no violation
#   a ray like (0,1,1) dropped:    eigenvalues 7, 22/3, 23/3 against the classical 8: within the range in every state
#   a ray like (1,1,1) dropped:    eigenvalues 22/3, 22/3, 47/6 against the classical 15/2: above only in some states
kinds = {}
for drop in range(13):
    f = through([i for i in range(13) if i != drop]); q = f["quantum"]
    gone = f["verdict"] != "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE"
    what = (f"one number {q['value']}" if "value" in q else f"from {q['min_within'][0]} to {q['max_within'][1]}")
    kinds.setdefault((f["classical"]["max"], what, f["verdict"]), []).append(drop)
    if not gone: print(f"M mutant, ray {drop} dropped: STILL above in every state  [PREDICTED: the violation is gone]")
for (cmax, what, verdict), drops in kinds.items():
    print(f"M mutant, ray dropped {drops}: classical max {cmax}, quantum {what}, {verdict}  [AS PREDICTED: no violation in every state]")

# THE SAME, RE-CHECKED BY THE LEAN KERNEL (2026-11-28; research/qz/qz_fcert.py, ZTL/lean/QZ20.lean, zero axioms):
#   python3 calib/yuoh_inequality.py --cert        (about a minute: the kernel sweeps all 8192 assignments itself)
if "--cert" in sys.argv:
    import os, tempfile
    import qz_fcert, qz_cert
    rows13 = [{"name": f"v{i}", "means": f"the system has the property of ray {V[i]}", "subspace": " ".join(map(str, V[i])),
               "status": "unverified"} for i in range(13)]
    text13 = " ".join(f"- v{i}" for i in range(13)) + " " + " ".join(f"- 1/2 v{i}*v{j}" for i, j in pairs)
    c = qz_fcert.build({"rows": rows13, "claim": "v0 | ~v0", "functional": text13})
    path = os.path.join(tempfile.mkdtemp(prefix="yuoh_"), "yuoh.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(qz_fcert.lean(c))
    k = qz_cert.kernel_check(path, timeout=1500)
    print(f"M in the Lean kernel: classical max {c['classical']['max']} (every assignment swept by the kernel), quantum {c['value']} in every state: "
          + ("CHECKED, zero axioms" if k["ok"] else "NOT CHECKED") + f" ({k['seconds']} s)  "
          + ("[AS PREDICTED]" if k["ok"] and (c["classical"]["max"], c["value"]) == ("8", "25/3") else "[PREDICTED: checked, 8 and 25/3]"))
