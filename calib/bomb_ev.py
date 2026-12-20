# The Elitzur–Vaidman bomb tester (1993) through the QZ judge (Logic2, 2026-12-02, at the curator's word «Давай с нее»).
# A Mach–Zehnder interferometer: after the first splitter the photon is (u + l)/sqrt2, u the arm with the bomb, l the
# other; the dark port is D = (u - l)/sqrt2. A LIVE bomb absorbs a photon in u (it explodes); a DUD lets it pass.
# The claim the experiment is famous for: "D clicked, so the bomb is live — and the photon never touched it."
#
# ENCODING. The judge has no evolution between moments; as in time_j1j2.py the later questions are written already
# pulled back through what happens in between (the Heisenberg picture). Basis (u, l, a), a = absorbed. A live bomb sends
# u -> a before the second splitter, so the dark port pulled back is (a - l)/sqrt2, and "it exploded" pulled back is u.
# A dud absorbs nothing: the dark port stays (u - l)/sqrt2.
#
# PREDICTIONS (written before the run; hand-computable):
#   P1 live bomb, D recorded: the photon took the other arm — certain (ABL = 1); it went through the bomb — 0.
#   P2 live bomb: P(D) = 1/4, P(explosion) = 1/2.
#   P3 dud: P(D) = 0 — the dark port never clicks without a bomb.
#   P4 dud, but the path ASKED at moment 1 (a which-path detector instead of a bomb): written 1/4 before the run — WRONG,
#      and the mistake was mine, not the judge's: nothing is absorbed, so P(D) = 1/2*1/2 + 1/2*1/2 = 1/2 (the judge and
#      the numpy recomputation both gave 1/2; I had carried over the live bomb's 1/4). Corrected to 1/2. The point
#      stands: asking the path destroys the interference — the stable reading ("the photon had a path") predicts D in
#      half the runs for the dud, where the quantum answer is never.
#   M  mutant (a deliberately wrong encoding): the live bomb written as a non-destructive path question (no absorption):
#      then P(other arm | D) = 1/2 — the judge must NOT give the famous certainty for it.
import sys
from fractions import Fraction
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run

def trow(name, sub, at=None, status="unverified", means=None):
    r = {"name": name, "means": means or name, "subspace": sub, "status": status}
    if at is not None: r["at"] = at
    if status == "verified": r["ground"] = "recorded"
    return r
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
def q(rows, claim):
    x = run({"rows": rows, "claim": claim})["report"]["qz"]
    return x["verdict"], (x.get("probability") or {}).get("exact")

PRE = trow("pre", "1 1 0", status="verified", means="after the first splitter: (u + l)/sqrt2")
UP, LOW = trow("up", "1 0 0", 1, means="the photon is in the bomb's arm"), trow("low", "0 1 0", 1, means="the other arm")
D_LIVE = trow("D", "0 -1 1", 2, status="verified", means="the dark detector clicked (live bomb)")
said("P1 live, D clicked: the other arm", q([PRE, LOW, D_LIVE], "low"), ("TRUE IN EVERY RECORD", "1"))
said("P1 live, D clicked: through the bomb", q([PRE, UP, D_LIVE], "up"), ("FALSE IN EVERY RECORD", "0"))
said("P2 live: P(D)", q([PRE, trow("Dq", "0 -1 1", 2)], "Dq"), ("OPEN (probability 1/4)", "1/4"))
said("P2 live: P(explosion)", q([PRE, trow("boom", "1 0 0", 2)], "boom"), ("OPEN (probability 1/2)", "1/2"))
said("P3 dud: P(D)", q([PRE, trow("Dq", "1 -1 0", 2)], "Dq"), ("FALSE IN EVERY RECORD", "0"))
said("P4 dud, path asked at 1: P(D)", q([PRE, trow("path", "1 0 0", 1), trow("Dq", "1 -1 0", 2)], "Dq"), ("OPEN (probability 1/2)", "1/2"))
said("M  mutant (no absorption): P(other arm | D)", q([PRE, LOW, trow("D", "1 -1 0", 2, status="verified")], "low"), ("OPEN (probability 1/2)", "1/2"))

# INDEPENDENT RECOMPUTATION (numpy, exact fractions at the end): the same numbers from the interferometer itself,
# Schrödinger picture, with the bomb as absorption (a non-unitary removal of the u amplitude) — no pulled-back questions.
s = 1 / np.sqrt(2)
psi = np.array([s, s])                          # (u, l) after the first splitter
D = np.array([s, -s]); C = np.array([s, s])     # the second splitter's dark and bright ports
amp_D_live = D @ np.array([0, psi[1]])          # live: u absorbed, only l reaches the second splitter
p_boom = abs(psi[0]) ** 2
p_D_dud = abs(D @ psi) ** 2
p_D_asked = sum(abs(D @ v) ** 2 * abs(c) ** 2 for v, c in ((np.array([1, 0]), psi[0]), (np.array([0, 1]), psi[1])))
for name, val, want in (("P(D) live", abs(amp_D_live) ** 2, Fraction(1, 4)), ("P(explosion)", p_boom, Fraction(1, 2)),
                        ("P(D) dud", p_D_dud, Fraction(0)), ("P(D) dud, path asked", p_D_asked, Fraction(1, 2))):
    print(f"numpy {name}: {val:.12f}  " + ("[MATCH]" if abs(val - float(want)) < 1e-12 else f"[EXPECTED {want}]"))

# THE SAME EXPERIMENT WRITTEN NATURALLY (Logic1, 2026-12-17): the judge now reads `evolution` - a step between moments -
# and pulls the later questions back itself. The live bomb is a unitary exchanging u and "absorbed" after moment 1; the
# dark port and "it exploded" are written as they are AT the detectors. Every number must equal the hand-pulled-back one above.
def qe(rows, claim, ev):
    x = run({"rows": rows, "claim": claim, "evolution": ev})["report"]["qz"]
    return x["verdict"], (x.get("probability") or {}).get("exact")
LIVE = [{"after": 1, "unitary": "0 0 1; 0 1 0; 1 0 0", "ground": "a-live-bomb"}]
DUD = [{"after": 1, "unitary": "1 0 0; 0 1 0; 0 0 1", "ground": "a-dud"}]
said("E1 live, D clicked: the other arm (evolution in the document)", qe([PRE, LOW, trow("D", "1 -1 0", 2, status="verified")], "low", LIVE), ("TRUE IN EVERY RECORD", "1"))
said("E1 live, D clicked: through the bomb", qe([PRE, UP, trow("D", "1 -1 0", 2, status="verified")], "up", LIVE), ("FALSE IN EVERY RECORD", "0"))
said("E2 live: P(D)", qe([PRE, trow("Dq", "1 -1 0", 2)], "Dq", LIVE), ("OPEN (probability 1/4)", "1/4"))
said("E2 live: P(explosion)", qe([PRE, trow("boom", "0 0 1", 2)], "boom", LIVE), ("OPEN (probability 1/2)", "1/2"))
said("E3 dud: P(D)", qe([PRE, trow("Dq", "1 -1 0", 2)], "Dq", DUD), ("FALSE IN EVERY RECORD", "0"))
