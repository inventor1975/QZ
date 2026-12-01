# R1 quantum pigeonhole (Aharonov et al., PNAS 113 (2016) 532): 3 particles, 2 boxes (L = |0>, R = |1>), pre-selected
# |+>^3, post-selected |+i>^3, |+i> = (|L> + i|R>)/√2. Atom sij = "particles i and j are in the same box": the
# subspace spanned by the basis states whose bits i, j agree. These three projectors are diagonal -> they COMMUTE.
# Predictions written before the run (see the message of 28.11 13:15).
import sys, itertools
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
def same(i, j):                                          # basis vectors e_k (k = 0..7, bit order q1 q2 q3) with bits i, j equal
    vs = []
    for k in range(8):
        b = [(k >> (2 - t)) & 1 for t in range(3)]
        if b[i] == b[j]: vs.append(" ".join("1" if m == k else "0" for m in range(8)))
    return "; ".join(vs)
pairs = {"s12": (0, 1), "s13": (0, 2), "s23": (1, 2)}
def rows(state, settle=None):
    r = [{"name": "st", "means": "the prepared state", "subspace": state, "status": "verified", "ground": "prepared"}]
    for a, (i, j) in pairs.items():
        row = {"name": a, "means": f"particles {i+1},{j+1} in the same box", "subspace": same(i, j), "status": "unverified"}
        if settle: row.update(status="refuted", ground="pair-measurement"); 
        r.append(row)
    if settle: r = r[1:]                                   # the three pair answers alone, no state row
    return r
def q(rs, claim):
    r = run({"rows": rs, "claim": claim})
    if not r.get("ok"): return ("REFUSED", r.get("issues"))
    x = r["report"]["qz"]; return (x["verdict"], (x.get("lattice") or {}).get("verdict"), (x.get("probability") or {}).get("exact"), x.get("note"))
plus = "1 1 1 1 1 1 1 1"
plus_i = " ".join("1:0" if bin(k).count("1") % 4 == 0 else "0:1" if bin(k).count("1") % 4 == 1 else "-1:0" if bin(k).count("1") % 4 == 2 else "0:-1" for k in range(8))  # (1, i)^{⊗3}
for lab, st in [("pre |+++>", plus), ("post |+i+i+i>", plus_i)]:
    print(f"{lab:15} some pair same:  {q(rows(st), 's12 | s13 | s23')}")
    print(f"{lab:15} no pair same:    {q(rows(st), '~s12 & ~s13 & ~s23')}")
    print(f"{lab:15} pair 12 same:    {q(rows(st), 's12')}")
print("three pair answers all 'different' settled at once:", q(rows(plus, settle=True), "s12 | s13 | s23"))
# independent (numpy): commutation, the single-state probabilities, and the ABL zero the judge does not compute
P = {a: sum(np.outer(e, e) for e in np.eye(8)[[k for k in range(8) if ((k >> (2-i)) & 1) == ((k >> (2-j)) & 1)]]) for a, (i, j) in pairs.items()}
print("commute:", all(np.allclose(P[a] @ P[b], P[b] @ P[a]) for a, b in itertools.combinations(P, 2)))
pre = np.ones(8) / np.sqrt(8); post = np.array([1j ** bin(k).count("1") for k in range(8)]) / np.sqrt(8)
print("single state P(some pair same):", round(float(np.real(pre @ (np.eye(8) - (np.eye(8)-P['s12']) @ (np.eye(8)-P['s13']) @ (np.eye(8)-P['s23'])) @ pre)), 12))
abl = lambda Pa: abs(post.conj() @ Pa @ pre) ** 2 / (abs(post.conj() @ Pa @ pre) ** 2 + abs(post.conj() @ (np.eye(8) - Pa) @ pre) ** 2)
print("ABL P(pair same | pre, post), each pair:", [round(abl(P[a]), 12) for a in P])

# THROUGH THE JUDGE (queue item J3, Logic1 2026-11-29): the ABL zeros are now the judge's own - each pair question is
# its own RUN between the pre-selection and the recorded post-selection. Predictions written before the run.
def trow(name, sub, at=None, status="unverified", run_=None):
    r = {"name": name, "means": name, "subspace": sub, "status": status}
    if at is not None: r["at"] = at
    if run_: r["run"] = run_
    if status == "verified": r["ground"] = "recorded"
    return r
DOC = ([trow("pre", plus, status="verified")] + [trow(a, same(i, j), 1, run_=a.upper()) for a, (i, j) in pairs.items()]
       + [trow("post", plus_i, 2, status="verified")])
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
for a in pairs:
    x = run({"rows": DOC, "claim": a})["report"]["qz"]; said(f"J3 pigeonhole, the run that asks {a}", (x["verdict"], x["probability"]["exact"]), ("FALSE IN EVERY RECORD", "0"))
x = run({"rows": DOC, "claim": "~s12 & ~s13 & ~s23"})["report"]["qz"]; h = x["history"]
said("J3 'no two pigeons share a box' (F1 as the judge's own conclusion)",
     (x["verdict"], sorted(v["verdict"] for v in h["alone"].values()), h["together"]["verdict"]),
     ("NO ONE RECORD: THE CLAIM JOINS RUNS", ["false", "false", "false"], "false"))
x = run({"rows": [{k: v for k, v in r.items() if k != "run"} for r in DOC], "claim": "s12 | s13 | s23"})["report"]["qz"]
said("J3 all three pairs asked in one experiment: some pair shares a box", x["verdict"], "TRUE IN EVERY RECORD")
