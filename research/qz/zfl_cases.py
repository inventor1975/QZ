# -*- coding: utf-8 -*-
"""QZ, the probability in the judge's own language (2026-11-27, written with AI): three ZFL documents through zfl.run.

A row's DEGREE is the probability that the statement is true (ZTL degrees, in ZFL since 2026-11-05). Here a degree is
the exact Born probability of an atom in a prepared two-qubit state, and the true probability of the claim is computed
beside it from the claim's subspace (two_qubit_probe / born_probe).

  1  one context, state (3,4)/5 x (3,4)/5: z1 and z2 are compatible questions; both degrees may be measured
  2  across contexts, state |00>, WRONG document: z1 and x1 entered as two measured degrees
  3  the same, QZ rule: x1 cannot be measured beside z1, so it carries no degree (it is Z)
"""
import sys, json
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import zfl
import two_qubit_probe as t
from born_probe import born
from degree_probe import kron

def row(name, degree=None, means=""):
    r = {"name": name, "means": means or name}
    if degree is None: r["status"] = "unverified"
    else: r.update(status="verified", ground="born-rule", degree=degree)
    return r
def show(title, doc, true_p):
    r = zfl.run(doc); assert r["ok"], r.get("issues")
    d = r["report"].get("degree") or {}
    keep = {k: d[k] for k in ("interval", "independent", "if_stable", "verdict", "polarity") if k in d}
    print(f"{title}\n   claim: {doc['claim']}   need: {doc.get('need')}   judge: {json.dumps(keep)}\n   true Born probability: {true_p}\n")

psi = kron([3, 4], [3, 4])
P = born(t.meet(t.ATOM["z1"], t.ATOM["z2"]), psi)
show("1  one context (z1, z2 compatible), state (3,4)/5 x (3,4)/5",
     {"rows": [row("z1", "0.36"), row("z2", "0.36")], "claim": "z1 & z2", "need": "0.1"}, P)
show("1' the same, the two questions declared independent (a product state)",
     {"rows": [row("z1", "0.36"), row("z2", "0.36")], "claim": "z1 & z2", "need": "0.1", "independent": True}, P)
psi = [1, 0, 0, 0]
P = born(t.meet(t.ATOM["z1"], t.ATOM["x1"]), psi)
show("2  across contexts, WRONG: z1 and x1 both entered as measured degrees, state |00>",
     {"rows": [row("z1", "1"), row("x1", "0.5")], "claim": "z1 & x1", "need": "0.4"}, P)
show("3  across contexts, QZ rule: x1 cannot be measured beside z1 - no degree",
     {"rows": [row("z1", "1"), row("x1")], "claim": "z1 & x1", "need": "0.4"}, P)
