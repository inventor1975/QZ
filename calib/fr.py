# Calibration of the judge on Frauchiger and Renner's protocol (Logic1, 2026-11-29; queue item A, research target R2).
# The protocol in the Heisenberg picture is Hardy's state on (coin, spin): (|h,down> + |t,down> + |t,up>)/sqrt 3.
#   F-bar measures the coin (tails?), F the spin (up?), W-bar the lab of F-bar in the basis ok-bar/fail-bar (X on the
#   coin, ok-bar = the -1 eigenvector), W the lab of F likewise. The paper's three inferences are each made in a
#   DIFFERENT run (a different pair of measurements actually made):
#     A  (W-bar, F):     ok-bar  ->  spin up            B  (F, F-bar):   spin up  ->  tails
#     C  (F-bar, W):     tails   ->  W sees fail        D  (W-bar, W):   the conclusion ok-bar -> fail ... P(ok-bar & ok) = 1/12
# Predictions written before the run (the paper's numbers).
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
def m(name, obs, at, runs): return {"name": name, "means": name, "observable": obs, "status": "unverified", "at": at, "run": runs}
ROWS = [{"name": "psi", "means": "the two labs after the preparation", "subspace": "1 0 1 1", "status": "verified", "ground": "protocol"},
        m("tails", "-ZI", 1, "B C"), m("up", "-IZ", 2, "A B"), m("okb", "-XI", 3, "A D"), m("ok", "-IX", 4, "C D")]
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
for claim, r_ in (("okb -> up", "A"), ("up -> tails", "B"), ("tails -> ~ok", "C")):
    q = run({"rows": ROWS, "claim": claim})["report"]["qz"]; said(f"A '{claim}'", (q["verdict"], q["history"]["run"]), ("TRUE IN EVERY RECORD", r_))
q = run({"rows": ROWS, "claim": "okb & ok"})["report"]["qz"]; said("A both outer agents see ok", q["probability"]["exact"], "1/12")
q = run({"rows": ROWS, "claim": "((okb -> up) & (up -> tails) & (tails -> ~ok)) -> (okb -> ~ok)"})["report"]["qz"]; h = q["history"]
said("A the chain of the three inferences", (q["kernel"], q["verdict"], [(p["run"], p["verdict"], p.get("probability")) for p in h["parts"]]),
     ("EARNED IF STABLE", "NO ONE RECORD: THE CLAIM JOINS RUNS", [("A", "true", "1"), ("B", "true", "1"), ("C", "true", "1"), ("D", "undetermined", "11/12")]))
print("   " + q["note"][:230])
q = run({"rows": [dict(r, **({"run": ""} if "run" in r else {})) for r in ROWS], "claim": "okb & ok"})["report"]["qz"]
said("A mutant: all four measurements made in ONE run (the inner agents' outcomes are records)", q["probability"]["exact"], "1/4")

# A2 (2026-11-29): THE ERASED RECORDS, derived. The kernel's own script (ZTL/dilemmas/wigner_friends.py, W2) sets by
# hand that "F-bar saw tails" and "F saw up" are Z_PERMANENT at W's time. Here the judge DERIVES it: the friends'
# outcomes are kept only inside their labs ("record": "inside"), and each is erased by the first later measurement
# that cannot be asked together with it. Prediction (= the kernel script's assertions): 'W saw ok' EARNED; the chain
# REFUTED, weak links tails and up, both Z_PERMANENT, the ceiling frozen.
def mi(name, obs, at, status="unverified", inside=False):
    r = {"name": name, "means": name, "observable": obs, "status": status, "at": at}
    if status != "unverified": r["ground"] = "seen"
    if inside: r["record"] = "inside"
    return r
ONE = [ROWS[0], mi("tails", "-ZI", 1, inside=True), mi("up", "-IZ", 2, inside=True), mi("okb", "-XI", 3, "verified"), mi("ok", "-IX", 4, "verified")]
q = run({"rows": ONE, "claim": "ok"})["report"]["qz"]; said("A2 'W saw ok' in the contested run", q["verdict"], "EARNED")
q = run({"rows": ONE, "claim": "okb & (okb -> up) & (up -> tails) & (tails -> ~ok) & ~ok"})["report"]["qz"]; w = q["history"]["witness"]
said("A2 the chain at W's time", (w["kernel"], w["weak_links"], sorted((a, v["by"], v["stamp"]) for a, v in w["at_the_end"]["erased"].items()), w["ceiling_frozen"]),
     ("REFUTED", ["tails", "up"], [("tails", "okb", "Z_PERMANENT"), ("up", "ok", "Z_PERMANENT")], True))
print("   " + w["says"][:220])
