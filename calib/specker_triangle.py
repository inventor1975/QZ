# Specker's parable (1960): a box with three gems; any two may be opened together, and always exactly one of the two is
# lit. Classically impossible (three two-valued answers cannot differ pairwise). Quantum mechanics does not rescue it:
# questions that are pairwise compatible are jointly compatible, and the parable's claim is false in every state.
# Through the QZ judge (Logic2, 2026-12-02). A qutrit; a, b, c = the three basis directions (pairwise compatible).
# PREDICTIONS (written before the run):
#   S1 "exactly one of each pair": (a ^ b) & (b ^ c) & (a ^ c): the kernel REFUTED IF STABLE (no assignment makes it true);
#      the QZ stable layer KEEPS it (the questions commute: the claim splits); the lattice FALSE in every state tried.
#   S2 the weaker "at most one of each pair": ~(a & b) & ~(b & c) & ~(a & c): TRUE in the lattice (orthogonal questions
#      are exclusive), probability 1 in every state.
#   S3 "exactly one of the three" (a ^ b ^ c with exclusivity, written as a | b | c): TRUE in the lattice (they span C^3).
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run

def R(name, means, sub, status="unverified"):
    r = {"name": name, "means": means, "subspace": sub, "status": status}
    if status == "verified": r["ground"] = "prepared"
    return r
def said(label, got, want): print(f"{label}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
GEMS = [R("a", "gem a is lit", "1 0 0"), R("b", "gem b is lit", "0 1 0"), R("c", "gem c is lit", "0 0 1")]
STATES = {"|a>": "1 0 0", "(a+b+c)/r3": "1 1 1", "(a+2b-2c)/3": "1 2 -2"}
for lab, st in STATES.items():
    doc = [R("st", f"the qutrit prepared in {lab}", st, "verified")] + GEMS
    x = run({"rows": doc, "claim": "(a ^ b) & (b ^ c) & (a ^ c)"})["report"]["qz"]
    said(f"S1 in {lab}: kernel / stable layer / lattice",
         (x["kernel"], x["stable"]["verdict"] != "WITHDRAWN", (x.get("lattice") or {}).get("verdict")), ("REFUTED IF STABLE", True, "false"))
    for tag, claim, want in (("S2", "~(a & b) & ~(b & c) & ~(a & c)", ("true", "1")), ("S3", "a | b | c", ("true", "1"))):
        y = run({"rows": doc, "claim": claim})["report"]["qz"]
        said(f"{tag} in {lab}", ((y.get("lattice") or {}).get("verdict"), (y.get("probability") or {}).get("exact")), want)
