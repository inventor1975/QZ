# Is F1 a pattern? The three-box paradox (Aharonov–Vaidman 1991): one particle, boxes 1 2 3, pre |1>+|2>+|3>,
# post |1>+|2>-|3>. ABL: opening box 1 finds it with certainty; opening box 2 finds it with certainty.
# Prediction (written before the run): in any single state P(in 1 and in 2) = 0, both answers settled together
# INCONSISTENT; the ABL 1s are real (numpy) and live only in the pre/post-selection layer.
import sys
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
box = {"b1": "1 0 0", "b2": "0 1 0", "b3": "0 0 1"}
def rows(state=None, settle=()):
    r = [{"name": "st", "means": "the prepared state", "subspace": state, "status": "verified", "ground": "prepared"}] if state else []
    for a, s in box.items():
        x = {"name": a, "means": f"the particle is in box {a[1]}", "subspace": s, "status": "unverified"}
        if a in settle: x.update(status="verified", ground="box-opened")
        r.append(x)
    return r
def q(rs, claim):
    x = run({"rows": rs, "claim": claim})["report"]["qz"]
    return (x["verdict"], (x.get("probability") or {}).get("exact"))
for lab, st in [("pre 1+2+3", "1 1 1"), ("post 1+2-3", "1 1 -1")]:
    print(f"{lab:11} in 1: {q(rows(st), 'b1')}   in 2: {q(rows(st), 'b2')}   in 1 and in 2: {q(rows(st), 'b1 & b2')}")
print("in box 1 AND in box 2, both settled:", q(rows(settle=("b1", "b2")), "b1 | b2 | b3"))
pre = np.array([1, 1, 1]) / np.sqrt(3); post = np.array([1, 1, -1]) / np.sqrt(3)
def abl(k):
    P = np.zeros((3, 3)); P[k, k] = 1; Q = np.eye(3) - P
    a, b = abs(post @ P @ pre) ** 2, abs(post @ Q @ pre) ** 2; return a / (a + b)
print("numpy ABL P(in box k | pre, post) for the measurement {box k, not box k}:", [round(abl(k), 12) for k in range(3)])

# THROUGH THE JUDGE (queue item J3, Logic1 2026-11-29): the ABL numbers above are now the judge's own - rows with `at`
# (pre-selection: a preparation row; the box opened at moment 1; post-selection: a recorded outcome at moment 2), and
# the three ways of opening a box as three RUNS of one document. Predictions written before the run.
def trow(name, sub, at=None, status="unverified", run_=None):
    r = {"name": name, "means": name, "subspace": sub, "status": status}
    if at is not None: r["at"] = at
    if run_: r["run"] = run_
    if status == "verified": r["ground"] = "recorded"
    return r
DOC = [trow("pre", "1 1 1", status="verified"), trow("b1", "1 0 0", 1, run_="A"), trow("b2", "0 1 0", 1, run_="B"),
       trow("b3", "0 0 1", 1, run_="C"), trow("post", "1 1 -1", 2, status="verified")]
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
for a, want in (("b1", ("TRUE IN EVERY RECORD", "1")), ("b2", ("TRUE IN EVERY RECORD", "1")), ("b3", ("OPEN (probability 1/5)", "1/5"))):
    x = run({"rows": DOC, "claim": a})["report"]["qz"]; said(f"J3 three boxes, the run that opens {a}", (x["verdict"], x["probability"]["exact"]), want)
x = run({"rows": DOC, "claim": "b1 & b2"})["report"]["qz"]; h = x["history"]
said("J3 'in box 1 and in box 2' (F4 as the judge's own conclusion)",
     (x["verdict"], h["alone"]["b1"]["verdict"], h["alone"]["b2"]["verdict"], h["together"]["verdict"]),
     ("NO ONE RECORD: THE CLAIM JOINS RUNS", "true", "true", "false"))
x = run({"rows": [r for r in DOC if r["name"] != "post"], "claim": "b1"})["report"]["qz"]
said("J3 mutant: no post-selection", x["probability"]["exact"], "1/3")
