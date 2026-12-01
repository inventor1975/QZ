# -*- coding: utf-8 -*-
"""Checks of qz_guard (2026-11-27, written with AI): both sides, and the guard switched off must fail.   python3 research/qz/test_qz_guard.py"""
import sys, itertools, random
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_guard as g
import mo2_probe as m, two_qubit_probe as t
from born_probe import born
from degree_probe import kron, states

OBS = {"z1": "ZI", "x1": "XI", "z2": "IZ", "x2": "IX"}
N = [0]
def ok(cond, what):
    N[0] += 1
    if not cond: print("FAIL:", what); sys.exit(1)

# 1. commutation is computed, and is the physics of the four atoms (two_qubit_probe asserts the same by distributivity)
for a, b in itertools.product(OBS, repeat=2): ok(g.commute(OBS[a], OBS[b]) == t.compatible(a, b), f"commute {a} {b}")
ok(g.commute("XX", "ZZ") and not g.commute("XI", "ZI") and g.commute("+XY", "-YX"), "pauli strings")
try: g.commute("XI", "Z"); ok(False, "length")
except ValueError: ok(True, "length")

def row(name, degree=None, status=None):
    r = {"name": name, "means": name, "observable": OBS[name]}
    if degree is None: r["status"] = status or "unverified"
    else: r.update(status=status or "verified", degree=degree)
    if r["status"] == "verified": r["ground"] = "born-rule"
    return r
def deg(doc, **kw):
    r = g.run(doc, **kw); ok(r["ok"], r.get("issues")); return r["report"]

# 2. one context: the judge's report is untouched
doc = {"rows": [row("z1", "0.36"), row("z2", "0.36")], "claim": "z1 & z2", "need": "0.1", "independent": True}
rep = deg(doc)
ok(rep["qz"]["context"] == "one" and rep["degree"]["independent"] == ["81/625", "81/625"] and rep["degree"]["verdict"] == "EARNED", "one context")
ok(born(t.meet(t.ATOM["z1"], t.ATOM["z2"]), kron([3, 4], [3, 4])) == Fr(81, 625), "born 81/625")

# 3. the hole: two incompatible measured degrees. The kernel says EARNED at [1/2, 1/2]; the true probability is 0.
doc = {"rows": [row("z1", "1"), row("x1", "0.5")], "claim": "z1 & x1", "need": "0.4"}
P = born(t.meet(t.ATOM["z1"], t.ATOM["x1"]), [1, 0, 0, 0])
rep = deg(doc)
ok(P == 0 and rep["qz"]["incompatible"] == [["x1", "z1"]] and rep["degree"]["kernel_interval"] == ["1/2", "1/2"], "hole seen")
ok(rep["degree"]["interval"] == ["0", "1/2"] and rep["degree"]["verdict"] == "OPEN", "hole closed")
# the guard switched off (everything declared compatible) must give the wrong EARNED back
rep = deg(doc, _commute=lambda p, q: True)
ok(rep["degree"]["verdict"] == "EARNED" and rep["degree"]["interval"] == ["1/2", "1/2"], "sabotage: without the guard the judge is wrong")

# 4. IF STABLE across contexts is not available; the strict verdict stands
doc = {"rows": [row("z1", status="verified"), row("x1")], "claim": "((z1 & x1) | ~x1) & z1"}
rep = deg(doc)
ok("IF STABLE" in rep["judge"]["disposition"] and rep["qz"].get("disposition") == "OPEN", "if stable withdrawn")
f = ("&", ("|", ("&", ("z1",), ("x1",)), ("~", ("x1",))), ("z1",))
ok(t.q(f) == () and "qz" in rep, "the lattice value of that claim is the zero subspace")
doc = {"rows": [row("z1", status="verified"), row("x1")], "claim": "z1 | x1"}
rep = deg(doc)
ok(rep["judge"]["disposition"] == "EARNED" and "disposition" not in rep["qz"], "strict stands")

# 5. a told degree across contexts is held on credit
doc = {"rows": [row("z1", "0.9", status="unverified"), row("x1", "0.2")], "claim": "z1 | x1", "need": "0.5"}
rep = deg(doc)
ok(rep["degree"]["verdict"] == "ON CREDIT" and rep["degree"]["rests_on_told"] == ["z1"], "told degree")

# 6. the census: the guarded range never misses the true probability (22 states, a fixed sample through the whole guard)
F = t.formulas(2); random.seed(20261127); sample = random.sample(F, 150); miss = replaced = 0
NAME = {"~": "~", "&": "&", "|": "|"}
for kind, psi in states():
    p = {a: born(t.ATOM[a], psi) for a in OBS}
    for f in sample:
        at = sorted(m.atoms(f))
        doc = {"rows": [row(a, str(p[a])) for a in at], "claim": m.text(f)}
        rep = deg(doc)
        lo, hi = (Fr(x) for x in rep["degree"]["interval"])
        replaced += bool(rep["degree"].get("replaced"))
        miss += not (lo <= born(t.q(f), psi) <= hi)
ok(miss == 0 and replaced > 0, f"census: {miss} misses")
# 7. the range of theorem 5 (research/qz/QZ5.lean, `rng`) on the connectives the census above does not have: -> and <->, read in
#    the lattice by the kernel's own definitions (QZ3.qe). Every formula (op, f, g) over the 40 formulas of depth <= 1.
from ztljudge import formalize
small = t.formulas(1); miss7 = n7 = 0
def lat_imp(x, y): return t.join(t.comp(x), y)
def lat_xnor(x, y): return t.join(t.meet(x, y), t.meet(t.comp(x), t.comp(y)))
for kind, psi in states():
    p = {a: (born(t.ATOM[a], psi),) * 2 for a in OBS}
    for f in small:
        for h in small:
            for sym, lat in (("->", lat_imp), ("<->", lat_xnor)):
                lo, hi = g.order_range(formalize(f"({m.text(f)}) {sym} ({m.text(h)})"), p)
                P = born(lat(t.q(f), t.q(h)), psi); n7 += 1
                miss7 += not (lo <= P <= hi)
ok(miss7 == 0 and n7 > 0, f"-> and <->: {miss7} misses of {n7}")
print(f"QZ GUARD: -> and <-> over 22 states: {n7} cases, 0 misses")
print(f"QZ GUARD: all {N[0]} checks hold; census 22 states x 150 formulas = 3300 documents, {replaced} ranges replaced, 0 misses")
