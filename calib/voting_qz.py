# The doctrinal paradox and Condorcet's cycle beside CHSH, through the QZ judge (Logic2, 2026-12-22).
# Predictions frozen BEFORE this file: ZTL dilemmas/voting.PREDICTION.md, V4a-V4c (commit 2dc32e4).
# Three voters, k = 3 sentences that cannot all hold, each voter rejects one. One basis state per voter: a sentence is
# the span of the voters who hold it. The voters ARE the joint table, so the shares cannot pass k - 1 (the logical Bell
# bound, Abramsky-Hardy 2012). CHSH: k = 4 jointly contradictory sentences on a Bell pair; the shares pass 3.
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
from subspace import R2
MISSES = []
def said(tag, got, want):
    ok = got == want
    print(f"{tag}: judge {got}  " + ("[AS PREDICTED]" if ok else f"[MISS, PREDICTED {want}]"))
    if not ok: MISSES.append(tag)
def qz(doc, claim): return run(dict(doc, claim=claim))["report"]["qz"]
def exact(x): return (x.get("probability") or {}).get("exact")
def layer(x): return (x["kernel"], (x.get("stable") or {}).get("verdict"), (x.get("lattice") or {}).get("verdict"))
def q(name, means, sub): return {"name": name, "means": means, "subspace": sub, "status": "unverified", "observable_ground": "declared"}

VOTERS = {"rows": [q("x", "a over b (voters 1, 3)", "1 0 0; 0 0 1"), q("y", "b over c (voters 1, 2)", "1 0 0; 0 1 0"),
                   q("z", "c over a (voters 2, 3)", "0 1 0; 0 0 1")],
          "state": {"mixture": [{"weight": "1/3", "vector": v} for v in ("1 0 0", "0 1 0", "0 0 1")], "ground": "one-voter-drawn"}}
print("V4a. THE CYCLE: one voter drawn at random")
said("   shares of x, y, z", [exact(qz(VOTERS, c)) for c in "xyz"], ["2/3"] * 3)
said("   shares of the pairs", [exact(qz(VOTERS, c)) for c in ("x & y", "y & z", "x & z")], ["1/3"] * 3)
said("   lattice: all three / an order", [layer(qz(VOTERS, c))[2] for c in ("x & y & z", "~(x & y & z) & (x | y | z)")], ["false", "true"])

BELL = {"rows": [{"name": "s", "means": "the Bell pair", "subspace": "1 0 0 1", "status": "verified", "ground": "prepared", "observable_ground": "declared"},
                 q("a0", "left, Z", "1 0 0 0; 0 1 0 0"), q("a1", "left, X", "1 0 1 0; 0 1 0 1"),
                 q("b0", "right, (Z+X)/r2", "1 -1+r2 0 0; 0 0 1 -1+r2"), q("b1", "right, (Z-X)/r2", "1 1-r2 0 0; 0 0 1 1-r2")]}
FOUR = ["(a0 <-> b0)", "(a0 <-> b1)", "(a1 <-> b0)", "~(a1 <-> b1)"]
print("V4b. CHSH as four sentences that cannot all hold")
p = [exact(qz(BELL, c)) for c in FOUR]
said("   shares", p, ["1/2+1/4r2"] * 4)
if all(p):
    tot = R2.parse(p[0])
    for t in p[1:]: tot = tot + R2.parse(t)
    said("   sum, and above 3", (str(tot), tot > 3), ("2+r2", True))
print("V4c. THE LAYERS on 'all of them at once'")
c, b = layer(qz(VOTERS, "x & y & z")), layer(qz(BELL, " & ".join(FOUR)))
print("   cycle:", c, "  CHSH:", b)
said("   CHSH kernel, stable layer", (b[0], b[1] == "WITHDRAWN"), ("REFUTED IF STABLE", True))
said("   cycle stable layer withdrawn", c[1] == "WITHDRAWN", False)
print("   (the last line holds emptily: the kernel says", c[0], "there, so there is no stable verdict to withdraw)")
fair = "x & y & z & ~(x & y & z) & (x | y | z)"
print("   (not predicted) the like claim on the cycle, all three and an order:", layer(qz(VOTERS, fair)))
print(f"{len(MISSES)} miss(es) {MISSES}")
