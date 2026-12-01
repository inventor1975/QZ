# The recorded IBM counts THROUGH THE JUDGE (Logic1, 2026-11-29; queue item S). No hardware call: reads
# ibm_e1b_counts.json (ibm_fez, 28.11, 20000 shots per circuit). Predictions written before the run, from the
# numbers Logik2's ibm_e1b_analyse.py found by hand: Mermin 3.750 (above 2), mean CHSH win 0.8406 (above 0.75),
# and the lesson of the device - an exact value is NOT earned (GHZ <XXX> = 0.946, not 1).
import sys, json
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
d = json.load(open(__file__.rsplit("/", 1)[0] + "/ibm_e1b_counts.json")); C = dict(zip(d["names"], d["counts"])); JOB = d["backend"].replace(" ", "-")
def row(n, obs, status="unverified"):
    r = {"name": n, "means": n, "observable": obs, "status": status}
    if status == "verified": r["ground"] = "prepared"
    return r
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
# Mermin on the GHZ state: the device's strings are little-endian (the leftmost character is the LAST qubit)
rows = [row("x1", "XII"), row("x2", "IXI"), row("x3", "IIX"), row("y1", "YII"), row("y2", "IYI"), row("y3", "IIY"),
        row("a", "ZZI", "verified"), row("b", "IZZ", "verified"), row("c", "XXX", "verified")]
data = [{"measures": ["x3", "x2", "x1"], "counts": C["GHZ <XXX>"], "ground": JOB}, {"measures": ["y3", "y2", "x1"], "counts": C["GHZ <XYY>"], "ground": JOB},
        {"measures": ["y3", "x2", "y1"], "counts": C["GHZ <YXY>"], "ground": JOB}, {"measures": ["x3", "y2", "y1"], "counts": C["GHZ <YYX>"], "ground": JOB}]
f = run({"rows": rows, "claim": "x1 | ~x1", "functional": "x1*x2*x3 - x1*y2*y3 - y1*x2*y3 - y1*y2*x3", "data": data, "confidence": "0.99"})["report"]["qz"]["functional"]
dd = f["data"]
said("S Mermin on ibm_fez", (f["classical"]["max"], f["quantum"]["value"], dd["estimate"][:5], dd["verdict"], dd["against_exact"]["inside"]),
     ("2", "4", "3.749", "ABOVE THE CLASSICAL MAXIMUM AT 0.99", False))
print(f"   interval at 99%: {dd['interval']}; {dd['against_exact']['says']}")
# the CHSH game: the four settings' wins as counted rows; the mean win rate above 3/4 ?
wins = {k: sum(n for s, n in C[k].items() if s.count("1") % 2 == (1 if k.endswith("x=1,y=1") else 0)) for k in C if k.startswith("CHSH")}
tot = sum(wins.values()); runs = 4 * d["shots"]
W = {"name": "win", "means": "the CHSH game is won (the four settings in equal numbers)", "status": "verified", "ground": JOB, "counts": f"{tot}/{runs}"}
q = run({"rows": [W], "claim": "win", "need": "0.75"})["report"]["qz"]
said("S CHSH mean win above 3/4", (q["verdict"], q["statistics"]["rows"]["win"]["frequency"] == str(__import__("fractions").Fraction(tot, runs))), ("EARNED AT 0.99", True))
print(f"   win {tot}/{runs} = {tot / runs:.4f}; interval at 99%: {q['statistics']['rows']['win']['interval']}")
q = run({"rows": [W], "claim": "win", "need": "0.8535"})["report"]["qz"]
said("S the ideal win rate cos^2(pi/8) = 0.8536 is not earned", q["verdict"], "REFUTED AT 0.99")
G = {"name": "xxx", "means": "X on all three shows +1", "status": "verified", "ground": JOB, "observable": "XXX",
     "counts": f"{sum(n for s, n in C['GHZ <XXX>'].items() if s.count('1') % 2 == 0)}/{d['shots']}"}
q = run({"rows": [G], "claim": "xxx", "need": "1"})["report"]["qz"]
said("S an exact value from the device: XXX = +1 with certainty", q["verdict"], "REFUTED AT 0.99")
print(f"   XXX counts {G['counts']}; interval at 99%: {q['statistics']['rows']['xxx']['interval']}")
