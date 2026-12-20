# Calibration of the judge's TIME layers (Logic1, 2026-11-29; queue items J1, J2). Predictions written before the run;
# each is a published or hand-computable number.
#   J1  Leggett-Garg, a qubit under H = w*sigma_x, sigma_z at three moments, Bloch angle pi/3 per step:
#       K3 = C12 + C23 - C13 = cos(pi/3) + cos(pi/3) - cos(2pi/3) = 3/2 in every state; macrorealism gives at most 1.
#   J2  z, then x, then z: the second z repeats the first with probability 1/2, whatever the state (Lueders).
#   ABL prepared |0>, x measured (outcome open), then found along (3, 4)/5:  P(x = +) = 49/50.
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
def row(n, obs=None, sub=None, at=None, status="unverified"):
    r = {"name": n, "means": n, "status": status}
    if obs: r["observable"] = obs
    if sub: r["subspace"] = sub
    if at is not None: r["at"] = at
    if status != "unverified": r["ground"] = "recorded"
    return r
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
LG = [row("q1", sub="1 0", at=1), row("q2", sub="1/2r3 0:1/2", at=2), row("q3", sub="1/2 0:1/2r3", at=3)]
f = run({"rows": LG, "claim": "q1 | ~q1", "functional": "q1*q2 + q2*q3 - q1*q3"})["report"]["qz"]["functional"]
said("J1 Leggett-Garg K3", (f["classical"]["max"], f["quantum"].get("value"), f["verdict"]), ("1", "3/2", "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE"))
f = run({"rows": [{k: v for k, v in r.items() if k != "at"} for r in LG], "claim": "q1 | ~q1", "functional": "q1*q2 + q2*q3 - q1*q3"})["report"]["qz"]["functional"]
said("J1 mutant: no moments on the rows", f["verdict"], "REFUSED")
q = run({"rows": [row("z1", "Z", at=1), row("x2", "X", at=2), row("z3", "Z", at=3)], "claim": "z3 = z1"})["report"]["qz"]
said("J2 z, x, z: the second z repeats the first", (q["verdict"], q["probability"]["exact"]), ("OPEN (probability 1/2)", "1/2"))
q = run({"rows": [row("z1", "Z", at=1), row("z3", "Z", at=3)], "claim": "z3 = z1"})["report"]["qz"]
said("J2 mutant: the x in between left out", q["verdict"], "TRUE IN EVERY RECORD")
q = run({"rows": [row("psi", sub="1 0", status="verified"), row("x1", "X", at=1), row("f", sub="3 4", at=2, status="verified")], "claim": "x1"})["report"]["qz"]
said("ABL: |0>, x open, then found along (3,4)/5", q["probability"]["exact"], "49/50")
q = run({"rows": [row("z1", "Z", at=1, status="verified"), row("z2", "Z", at=2, status="refuted")], "claim": "z1"})["report"]["qz"]
said("an impossible record: z +, then z -", q["verdict"], "INCONSISTENT")
# J1 WRITTEN NATURALLY (Logic1, 2026-12-17): the SAME question three times, and the rotation by the Bloch angle pi/3
# about x between the moments as `evolution` - the judge pulls the later questions back itself. Must equal J1 above.
T = "1/2r3 0:-1/2; 0:-1/2 1/2r3"
f = run({"rows": [row("q1", sub="1 0", at=1), row("q2", sub="1 0", at=2), row("q3", sub="1 0", at=3)], "claim": "q1 | ~q1",
         "functional": "q1*q2 + q2*q3 - q1*q3",
         "evolution": [{"after": 1, "unitary": T, "ground": "the-drive"}, {"after": 2, "unitary": T, "ground": "the-drive"}]})["report"]["qz"]["functional"]
said("J1 with the evolution in the document", (f["classical"]["max"], f["quantum"].get("value"), f["verdict"]), ("1", "3/2", "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE"))
