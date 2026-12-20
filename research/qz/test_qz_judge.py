# -*- coding: utf-8 -*-
"""Checks of qz_judge (2026-11-27, written with AI): each layer on both sides, and the detector of a wrong layer.   python3 research/qz/test_qz_judge.py"""
import sys, random
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import mo2_probe as m, two_qubit_probe as t

N = [0]
def ok(cond, what):
    N[0] += 1
    if not cond: print("FAIL:", what); sys.exit(1)
def row(name, obs, status="unverified", degree=None):
    r = {"name": name, "means": name, "observable": obs, "status": status}
    if status in ("verified", "refuted"): r["ground"] = "run-1"
    if degree: r["degree"] = degree
    return r
def qz(doc):
    r = J.run(doc); ok(r["ok"], r.get("issues")); q = r["report"]["qz"]
    ok("CONTRADICTION" not in q, f"layers contradict: {doc['claim']} {q.get('CONTRADICTION')}")
    return q
Z1, X1, Z2, X2 = ("z1", "ZI"), ("x1", "XI"), ("z2", "IZ"), ("x2", "IX")

# 1. strict: the kernel's verdict, and the lattice agrees
q = qz({"rows": [row(*Z1, "verified"), row(*X1)], "claim": "z1 | x1"})
ok(q["verdict"] == "EARNED" and q["strict"] and q["lattice"]["verdict"] == "true", "strict earned")
q = qz({"rows": [row(*Z1, "refuted"), row(*X1)], "claim": "z1 & x1"})
ok(q["verdict"] == "REFUTED" and q["lattice"]["verdict"] == "false", "strict refuted")

# 2. stable, inside one context: kept
q = qz({"rows": [row(*Z1, "verified"), row(*Z2)], "claim": "z2 | ~z2"})
ok(q["kernel"] == "EARNED IF STABLE" and q["stable"]["splits"] and q["verdict"] == "EARNED IN CONTEXT", "stable kept")
# ... even when something that cannot be asked with the claim's question is known (x1 beside z1: theorem 4d)
q = qz({"rows": [row(*X1, "verified"), row(*Z1)], "claim": "z1 | ~z1"})
ok(q["stable"]["splits"] and q["verdict"] == "EARNED IN CONTEXT" and q["lattice"]["verdict"] == "true", "stable kept beside an incompatible fact")

# 3. stable, across contexts: withdrawn, and the lattice says the contrary
doc3 = {"rows": [row(*Z1, "verified"), row(*X1)], "claim": "((z1 & x1) | ~x1) & z1"}
q = qz(doc3)
ok(q["kernel"] == "EARNED IF STABLE" and not q["stable"]["splits"] and q["stable"]["verdict"] == "WITHDRAWN"
   and q["lattice"]["verdict"] == "false" and q["verdict"] == "FALSE IN THE LATTICE", "stable withdrawn")
# the detector: were the stable verdict kept there, the layers would contradict - and the judge must say so
keep = J.Lattice.splits; J.Lattice.splits = lambda self, s, xs: True
r = J.run(doc3); J.Lattice.splits = keep
ok("CONTRADICTION" in r["report"]["qz"], "sabotage: a stable verdict kept across contexts is caught")

# 4. the lattice decides where the kernel is open
q = qz({"rows": [row(*Z1, "verified"), row(*X1)], "claim": "z1 & x1"})
ok(q["kernel"] == "OPEN" and q["verdict"] == "FALSE IN THE LATTICE", "lattice decides")

# 5. a settled state: the exact probability
q = qz({"rows": [row(*Z1, "verified"), row(*Z2, "verified"), row(*X1)], "claim": "x1"})
ok(q["lattice"]["verdict"] == "undetermined" and q["probability"]["exact"] == "1/2" and q["verdict"] == "OPEN (probability 1/2)", "born 1/2")
q = qz({"rows": [row(*Z1, "verified"), row(*Z2, "verified"), row(*X1), row(*X2)], "claim": "x1 & x2"})
ok(q["probability"]["exact"] == "1/4", "born 1/4")

# 6. complex amplitudes: Y
q = qz({"rows": [row("y1", "YI", "verified"), row("z2", "IZ", "verified"), row(*X1)], "claim": "x1"})
ok(q["probability"]["exact"] == "1/2", "Y against X")
q = qz({"rows": [row("y1", "YI", "verified"), row("yn", "-YI")], "claim": "yn"})
ok(q["lattice"]["verdict"] == "false", "the sign of an observable")

# 7. answers that cannot hold together
r = J.run({"rows": [row(*Z1, "verified"), row(*X1, "verified")], "claim": "z1 & x1"})
ok(r["report"]["qz"]["verdict"] == "INCONSISTENT", "z1 and x1 both known: no such state")

# 8. the Mermin-Peres square: nine dirty questions, the six laws together
sq = [("xi", "XI"), ("ix", "IX"), ("xx", "XX"), ("iz", "IZ"), ("zi", "ZI"), ("zz", "ZZ"), ("xz", "XZ"), ("zx", "ZX"), ("yy", "YY")]
law = lambda a, b, c: f"({a} <-> ({b} <-> {c}))"
six = " & ".join([law("xi", "ix", "xx"), law("iz", "zi", "zz"), law("xz", "zx", "yy"),
                  law("xi", "iz", "xz"), law("ix", "zi", "zx"), "~" + law("xx", "zz", "yy")])
q = qz({"rows": [row(n, o) for n, o in sq], "claim": six})
ok(q["kernel"] == "REFUTED IF STABLE" and q["stable"]["verdict"] == "WITHDRAWN" and q["lattice"]["verdict"] == "true"
   and q["verdict"] == "TRUE IN THE LATTICE", f"the square: {q['kernel']}, {q['lattice']}")
q = qz({"rows": [row(n, o) for n, o in sq], "claim": law("xi", "ix", "xx")})
ok(q["lattice"]["verdict"] == "true" and q["kernel"] == "OPEN", "one law of the square: the lattice knows it, the kernel cannot")

# 9. three qubits: the state prepared by three commuting questions, then the fourth law
ghz = [row("a", "XZZ", "verified"), row("b", "ZXZ", "verified"), row("c", "ZZX", "verified"),
       row("x1", "XII"), row("x2", "IXI"), row("x3", "IIX")]
q = qz({"rows": ghz, "claim": "~(x1 <-> (x2 <-> x3))"})
ok(q["lattice"]["verdict"] == "true" and q["probability"]["exact"] == "1" and q["lattice"]["knowledge_dimension"] == 1, "GHZ: the fourth law")
q = qz({"rows": ghz, "claim": "x1"})
ok(q["probability"]["exact"] == "1/2", "GHZ: one qubit alone is one half")

# 10. degrees: the kernel's range inside one context, the order-only range across
q = qz({"rows": [row(*Z1, "verified", "0.36"), row(*Z2, "verified", "0.36")], "claim": "z1 & z2"})
ok(q["probability"]["range_kind"].startswith("kernel") and q["probability"]["range"] == ["0", "9/25"], "range in one context")
r = J.run({"rows": [row(*Z1, "verified", "1"), row(*X1, "unverified", "0.5")], "claim": "z1 & x1"})
p = r["report"]["qz"]["probability"]
ok(p["range_kind"].startswith("order only") and p["range"] == ["0", "1/2"] and p["kernel_range_withdrawn"] == ["1/2", "1/2"], "range across contexts")

# 12. the declaration of an observable is a ground: without a witness the lattice part stands on credit
q = qz({"rows": [row(*Z1, "verified"), row(*X1)], "claim": "z1 & x1"})
ok(q["standing"].startswith("on credit") and q["declarations"]["not_grounded"] == ["x1", "z1"], "declared, not grounded")
g = lambda r, w: dict(r, observable_ground=w)
q = qz({"rows": [g(row(*Z1, "verified"), "calib-1"), g(row(*X1), "calib-1")], "claim": "z1 & x1"})
ok(q["standing"] == "grounded" and q["verdict"] == "FALSE IN THE LATTICE", "grounded declarations")
q = qz({"rows": [g(row(*Z1, "verified"), "calib-1"), row(*X1)], "claim": "z1 & x1"})
ok(q["standing"].startswith("on credit") and q["declarations"]["not_grounded"] == ["x1"], "one declaration without a witness is enough")
q = qz({"rows": [row(*Z1, "verified"), row(*X1)], "claim": "z1 | x1"})
ok(q["standing"] == "grounded in the kernel" and q["verdict"] == "EARNED", "the strict verdict does not rest on the declarations")
# a row cannot declare itself grounded: only a named witness counts (an empty or blank one does not)
q = qz({"rows": [g(row(*Z1, "verified"), "  "), g(row(*X1), "")], "claim": "z1 & x1"})
ok(q["standing"].startswith("on credit"), "a blank witness is no witness")

# 13. a question that is not a Pauli string: a tilted direction on qubit 1, given as its subspace
W1 = ("w1", "3 0 4 0; 0 3 0 4")
def srow(name, sub, status="unverified"):
    r = {"name": name, "means": name, "subspace": sub, "status": status}
    if status in ("verified", "refuted"): r["ground"] = "run-1"
    return r
q = qz({"rows": [row(*Z1, "verified"), row(*Z2, "verified"), srow(*W1)], "claim": "w1"})
ok(q["lattice"]["verdict"] == "undetermined" and q["probability"]["exact"] == "9/25", f"tilted: {q['probability']}")
q = qz({"rows": [row(*Z1, "verified"), srow(*W1)], "claim": "z1 & w1"})
ok(q["verdict"] == "FALSE IN THE LATTICE", "z1 and a tilted question of the same qubit")
# a Pauli question and the same question written as a subspace are one element (Y: complex amplitudes, 1 and i)
L = J.Lattice({"p": ("pauli", "Y"), "s": ("subspace", "1 0:1")})
ok(L.atom["p"] == L.atom["s"], "Y as a Pauli string and as the ray (1, i)")

# 14. a three-level system (dimension 3, not qubits)
E1, E2, D = ("e1", "1 0 0"), ("e2", "0 1 0"), ("d", "1 1 1")
q = qz({"rows": [srow(*E1, "verified"), srow(*D)], "claim": "d"})
ok(q["lattice"]["space_dimension"] == 3 and q["probability"]["exact"] == "1/3", f"qutrit: {q['probability']}")
q = qz({"rows": [srow(*E1, "verified"), srow(*E2)], "claim": "e2"})
ok(q["lattice"]["verdict"] == "false" and q["probability"]["exact"] == "0", "an orthogonal ray")
q = qz({"rows": [srow(*E1, "verified"), srow(*D)], "claim": "d | ~d"})
ok(q["kernel"] == "EARNED IF STABLE" and q["verdict"] == "EARNED IN CONTEXT", "qutrit: stable kept")
q = qz({"rows": [srow(*E1, "verified"), srow(*D)], "claim": "((e1 & d) | ~d) & e1"})
ok(q["stable"]["verdict"] == "WITHDRAWN" and q["lattice"]["verdict"] == "false", "qutrit: stable withdrawn, the lattice refutes")

# 15. four qubits
four = [row("a1", "ZIII", "verified"), row("a2", "IZII", "verified"), row("a3", "IIZI", "verified"), row("a4", "IIIZ", "verified"), row("b4", "IIIX")]
q = qz({"rows": four, "claim": "b4"})
ok(q["lattice"]["space_dimension"] == 16 and q["lattice"]["knowledge_dimension"] == 1 and q["probability"]["exact"] == "1/2", "four qubits")
q = qz({"rows": four[:1] + four[4:], "claim": "a1 & b4"})
ok(q["lattice"]["verdict"] == "undetermined" and q["lattice"]["knowledge_dimension"] == 8, "four qubits, one question asked")

# 16. refused by form: questions of different dimensions, more than MAX_DIM, a malformed vector
r = J.run({"rows": [row(*Z1, "verified"), srow("t", "1 0 0")], "claim": "z1 & t"})
ok(r["report"]["qz"]["verdict"] == "REFUSED" and "dimensions" in r["report"]["qz"]["note"], "mixed dimensions")
r = J.run({"rows": [srow("big", "1" + " 0" * 31)], "claim": "big"})
ok(r["report"]["qz"]["verdict"] == "REFUSED", "five qubits by a subspace: beyond the dense path")
r = J.run({"rows": [srow("u", "1 0; 1 0 0")], "claim": "u"})
ok(r["report"]["qz"]["verdict"] == "REFUSED", "vectors of different lengths")

# 17. an ordinary statement joined with quantum questions: settled -> its value; dirty -> tried both ways
def prow(name, status="unverified"):
    r = {"name": name, "means": name, "status": status}
    if status in ("verified", "refuted"): r["ground"] = "ledger-1"
    return r
q = qz({"rows": [prow("paid", "verified"), row(*Z1, "verified"), row(*X1)], "claim": "paid & z1"})
ok(q["verdict"] == "EARNED" and q["lattice"]["verdict"] == "true" and q["ordinary_atoms"]["settled"] == ["paid"], "ordinary settled")
q = qz({"rows": [prow("paid"), row(*Z1, "verified"), row(*X1)], "claim": "paid | (z1 & x1)"})
ok(q["lattice"]["verdict"] == "undetermined" and q["ordinary_atoms"]["tried_both_ways"] == ["paid"], "ordinary dirty: true one way, false the other")
q = qz({"rows": [prow("paid", "refuted"), row(*Z1, "verified"), row(*X1)], "claim": "paid | (z1 & x1)"})
ok(q["verdict"] == "FALSE IN THE LATTICE", "ordinary refuted: the quantum part decides")
q = qz({"rows": [prow("paid"), row(*Z1, "verified"), row(*Z2)], "claim": "(paid | ~paid) & (z2 | ~z2)"})
ok(q["kernel"] == "EARNED IF STABLE" and q["verdict"] == "EARNED IN CONTEXT" and q["lattice"]["verdict"] == "true", "ordinary dirty inside a stable verdict")
q = qz({"rows": [prow("paid"), row(*Z1, "verified"), row(*Z2, "verified"), row(*X1)], "claim": "paid & x1"})
ok(q["probability"] is None or "exact" not in (q["probability"] or {}), "no exact probability while an ordinary atom is open")
# a claim with no quantum question at all: the kernel's verdict and nothing else
q = qz({"rows": [prow("paid", "verified"), prow("sent")], "claim": "paid | sent"})
ok(q["verdict"] == "EARNED" and q["lattice"] is None and "kernel's verdict only" in q["note"], "a purely ordinary claim")

# 15. amplitudes with the square root of 2 (subspace.R2, exact): CHSH at its optimal directions, on the judge
from subspace import R2
from fractions import Fraction as Fr
t8 = R2.parse("-1+r2")                                              # tan(pi/8)
def ket(u, v): return [u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1]]
def sub(*vs): return "; ".join(" ".join(str(R2.of(x)) for x in v) for v in vs)
Ap, Am = (1, 0), (0, 1)                                             # Alice at 0: the half-angle directions
A2p, A2m = (1, 1), (-1, 1)                                          # Alice at pi/2
Bp, Bm = (1, t8), (-t8, 1)                                          # Bob at pi/4
B2p, B2m = (1, -t8), (t8, 1)                                        # Bob at -pi/4
agree = {"ab": sub(ket(Ap, Bp), ket(Am, Bm)), "ab2": sub(ket(Ap, B2p), ket(Am, B2m)),
         "a2b": sub(ket(A2p, Bp), ket(A2m, Bm)), "a2b2": sub(ket(A2p, B2p), ket(A2m, B2m))}
PHI = srow("phi", "1 0 0 1", "verified")                            # the state (|00> + |11>) / sqrt 2, as its ray
P = {}
for name, sp in agree.items():
    q = qz({"rows": [PHI, srow(name, sp)], "claim": name})
    ok(q["lattice"]["verdict"] == "undetermined" and "within" in q["probability"], f"CHSH {name}: {q['probability']}")
    P[name] = R2.parse(q["probability"]["exact"])
    qn = qz({"rows": [PHI, srow(name, sp)], "claim": "~" + name})
    ok(P[name] + R2.parse(qn["probability"]["exact"]) == 1, f"CHSH {name}: P and P of the negation sum to 1")
ok(str(P["ab"]) == "1/2+1/4r2" and P["ab"] == P["ab2"] == P["a2b"] and str(P["a2b2"]) == "1/2-1/4r2", f"CHSH probabilities: {P}")
E = {k: 2 * v - 1 for k, v in P.items()}                             # the correlation: P(agree) - P(differ)
S_chsh = E["ab"] + E["ab2"] + E["a2b"] - E["a2b2"]
ok(str(S_chsh) == "2r2" and S_chsh * S_chsh == 8 and S_chsh > 2, f"CHSH: S = {S_chsh}, exactly 2*sqrt(2), above the classical 2")
# Boole's condition (any joint distribution of the four outcomes): P(a2b2) >= P(ab) + P(ab2) + P(a2b) - 2. It fails, exactly.
ok(P["a2b2"] < P["ab"] + P["ab2"] + P["a2b"] - 2, "CHSH as Boole's condition: violated in exact arithmetic")
lo, hi = [Fr(x) for x in qz({"rows": [PHI, srow("ab", agree["ab"])], "claim": "ab"})["probability"]["within"]]
ok(lo <= Fr(853553390, 10 ** 9) <= hi and hi - lo < Fr(1, 10 ** 8), f"the decimal enclosure holds cos^2(pi/8) = 0.853553390...: [{lo}, {hi}]")
# the other side: a rational subspace written through r2 is the same element, the same verdict, the same probability
qa = qz({"rows": [row(*Z1, "verified"), row(*Z2, "verified"), srow(*W1)], "claim": "w1"})
qb = qz({"rows": [row(*Z1, "verified"), row(*Z2, "verified"), srow("w1", "3r2 0 4r2 0; 0 3 0 4")], "claim": "w1"})
ok(qa["lattice"] == qb["lattice"] and qa["probability"]["exact"] == qb["probability"]["exact"] == "9/25" and qa["verdict"] == qb["verdict"],
   "a rational subspace scaled by sqrt 2 is the same question")
# a malformed number is refused by form, not read as something else
for bad in ("1 r5 0 0", "1 2rr3 0 0", "1 r3r6 0 0", "1 r2r2 0 0", "1 1/2r21/2 0 0", "1/0 0 0 1", "1 2rr2 0 0", "1 +-r2 0 0"):
    rr = J.run({"rows": [PHI, srow("x", bad)], "claim": "x"})["report"]["qz"]
    ok(rr.get("verdict") == "REFUSED", f"malformed component refused: {bad!r} -> {rr.get('verdict')}")
# PLANTED: a wrong product in the field (the 2*b*b' term dropped) - the probabilities stop summing to 1
real_mul = R2.__mul__
R2.__mul__ = lambda self, o: R2(self.a * R2.of(o).a, self.a * R2.of(o).b + self.b * R2.of(o).a)
try:
    r1_ = J.run({"rows": [PHI, srow("ab", agree["ab"])], "claim": "ab"})["report"]["qz"]
    r2_ = J.run({"rows": [PHI, srow("ab", agree["ab"])], "claim": "~ab"})["report"]["qz"]
    seen = ("CONTRADICTION" in r1_ or "CONTRADICTION" in r2_ or r1_.get("verdict") == "REFUSED"
            or R2.parse(r1_["probability"]["exact"]).a + R2.parse(r2_["probability"]["exact"]).a != 1
            or R2.parse(r1_["probability"]["exact"]).b + R2.parse(r2_["probability"]["exact"]).b != 0
            or str(R2.parse(r1_["probability"]["exact"])) != "1/2+1/4r2")
finally:
    R2.__mul__ = real_mul
ok(seen, "PLANTED a wrong product in Q(sqrt 2): seen")

# 16. EPOCHS (2026-11-28, step 1): a row that expires on an event is read as unverified after it, in every QZ layer
def erow(name, obs, event):
    return {"name": name, "means": name, "observable": obs, "status": "verified", "ground": "run-1",
            "ground_kind": "certificate", "expires_on": event}
EV = {"name": "decoherence", "means": "the qubit decoheres", "status": "unverified"}
q = qz({"rows": [erow("up", "Z", "decoherence"), row("x1", "X"), EV], "claim": "up"})
ok(q["verdict"] == "EARNED" and q["probability"]["exact"] == "1" and q["until"] == ["decoherence"]
   and q["standing"].endswith("until decoherence"), f"before the event: EARNED, P = 1, and it says until when ({q['standing']})")
e = q["epochs"][0]
ok(e["event"] == "decoherence" and e["expires"] == ["up"] and e["after"]["verdict"] == "OPEN"
   and e["after"]["lattice"] == "undetermined" and e["survives"] is False and e["kernel_after"]["verdict"] == "Z",
   f"after the event: OPEN, lattice undetermined - as the kernel's epoch says ({e})")
# a claim the lattice holds by itself outlives the knowledge, but not as EARNED: up | x1 is the whole space of a qubit
q = qz({"rows": [erow("up", "Z", "decoherence"), row("x1", "X"), EV], "claim": "up | x1"})
ok(q["verdict"] == "EARNED" and q["epochs"][0]["after"]["verdict"] == "TRUE IN THE LATTICE"
   and q["epochs"][0]["after"]["lattice"] == "true" and q["until"] == ["decoherence"]
   and q["epochs"][0]["after"]["standing"].startswith("on credit"),
   f"up | x1: EARNED before; after - true in the lattice, on credit (the kernel no longer earns it): {q['epochs'][0]['after']}")
# the other side: an expiring row the claim does not rest on - the verdict outlives the event
q = qz({"rows": [erow("up", "ZI", "decoherence"), row("z2", "IZ", "verified"), EV], "claim": "z2"})
ok(q["epochs"][0]["survives"] is True and "until" not in q and "until" not in q["standing"], f"a claim that does not rest on the expiring row survives: {q['epochs']}")
# no expires_on -> no epochs field, the report as before
q = qz({"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "up"})
ok("epochs" not in q and "until" not in q, "no expiry: no epochs in the report")
# the stable layer after an event: before - EARNED IN CONTEXT rests on z1 settled; after - z1 is dirty too, still one context
q = qz({"rows": [erow("z1", "ZI", "decoherence"), row(*Z2), EV], "claim": "z2 | ~z2"})
ok(q["epochs"][0]["after"]["stable"] in ("EARNED IN CONTEXT", None) and "CONTRADICTION" not in q, f"stable layer judged again after the event: {q['epochs'][0]['after']}")
# CENSUS with expiry: every settled row of a sample of the census expires on one event; no layer may contradict another,
# before or after, and the kernel's epoch must agree with the kernel judged again (both are checked inside `run`)
random.seed(20261128); n_ep = 0; n_change = 0
for asked in list(t.runs())[:12]:
    for f in random.sample(t.formulas(2), 12):
        rows_e = []
        for a in ("z1", "x1", "z2", "x2"):
            st = {"T": "verified", "F": "refuted"}.get(asked.get(a), "unverified")
            r_ = row(a, dict([Z1, X1, Z2, X2])[a], st)
            if st != "unverified": r_["expires_on"] = "decoherence"; r_["ground_kind"] = "certificate"
            rows_e.append(r_)
        rr = J.run({"rows": rows_e + [EV], "claim": m.text(f)})
        ok(rr["ok"], rr.get("issues")); qq = rr["report"]["qz"]
        ok("CONTRADICTION" not in qq, f"epoch census: layers contradict: {m.text(f)} {qq.get('CONTRADICTION')}")
        if qq.get("epochs"):
            n_ep += 1; n_change += any(not e_["survives"] for e_ in qq["epochs"])
ok(n_ep > 50 and n_change > 10, f"epoch census: {n_ep} documents with an event, the verdict changes in {n_change}")

# 17. THE PROBABILITY WITH ORDINARY ATOMS LEFT OPEN (2026-11-28): the exact range over their cases
PAID = {"name": "paid", "means": "paid", "status": "unverified"}
q = qz({"rows": [row("up", "Z", "verified"), row("x1", "X"), PAID], "claim": "x1 & paid"})
ok(q["probability"]["exact_range"] == ["0", "1/2"] and "exact" not in q["probability"], f"x1 & paid: between 0 and 1/2 ({q['probability']})")
q = qz({"rows": [row("up", "Z", "verified"), row("x1", "X"), PAID], "claim": "x1 | paid"})
ok(q["probability"]["exact_range"] == ["1/2", "1"], f"x1 | paid: between 1/2 and 1 ({q['probability']})")
q = qz({"rows": [row("up", "Z", "verified"), row("x1", "X"), PAID], "claim": "up | paid"})
ok(q["probability"]["exact_range"] == ["1", "1"] and q["lattice"]["verdict"] == "true", "up | paid: 1 in both cases, the lattice says true")
q = qz({"rows": [row("up", "Z", "verified"), row("x1", "X"), dict(PAID, status="verified", ground="receipt")], "claim": "x1 & paid"})
ok(q["probability"].get("exact") == "1/2" and "exact_range" not in q["probability"], "the ordinary atom settled: one exact value, as before")

# 17a. A CLAIM THAT COMPARES NUMBERS BESIDE A CLOCK (2026-12-17; the kernel's clock reads such claims since ZTL 775397d).
# The QZ layers have no verdict for it, so `survives` is the kernel's own - both sides, and the sabotage
def _num_ep(claim):
    rows_ = [{"name": "x", "status": "verified", "ground": "meter", "value": "[2,3]", "means": "x", "expires_on": "recal",
              "ground_kind": "certificate"},
             {"name": "y", "status": "verified", "ground": "meter", "value": "[0,1]", "means": "y"},
             {"name": "recal", "status": "unverified", "means": "recalibration"}]
    return J.run({"rows": rows_, "claim": claim})["report"]
_r = _num_ep("x > 1"); q = _r["qz"]; e = q["epochs"][0]
ok(e.get("floor") == "numeric" and e["survives"] is False and q.get("until") == ["recal"] and "CONTRADICTION" not in q
   and e["kernel_after"]["disposition"] == "ON CREDIT" and _r["epoch"][0]["survives"] is False,
   f"x > 1 on a value that expires: EARNED before, ON CREDIT after - it does NOT survive, as the kernel's epoch says ({e})")
q = _num_ep("y < 2")["qz"]; e = q["epochs"][0]
ok(e.get("floor") == "numeric" and e["survives"] is True and "until" not in q and "CONTRADICTION" not in q,
   f"y < 2, a value the clock does not hold: it survives ({e})")
J.MUTANT_EPOCH_NUMERIC = True
q = _num_ep("x > 1")["qz"]
ok(q["epochs"][0]["survives"] is True and "until" not in q, "sabotage (numeric entries read as before 2026-12-17): the false `survives: true` is back")
J.MUTANT_EPOCH_NUMERIC = False

# 17b. a degree, an ordinary atom and two questions of different contexts in one claim (crashed until 2026-11-28)
q = qz({"rows": [row("z", "Z", degree="0.3"), row("x", "X"), {"name": "p", "means": "p", "status": "unverified"}],
        "claim": "(z | x) & p"})
ok(q["probability"]["range_kind"].startswith("order only") and q["probability"]["range"] == ["0", "1"],
   f"order-only range with an ordinary atom: {q['probability']}")
q = qz({"rows": [row("z", "Z", degree="0.3"), row("x", "X"), {"name": "p", "means": "p", "status": "unverified"}],
        "claim": "(z | x) | p"})
ok(q["probability"]["range"] == ["3/10", "1"], f"order-only range, a join: {q['probability']}")

# 18. MORE THAN FOUR QUBITS (2026-11-28): Pauli questions on the stabilizer formalism (stabilizer.py), no matrices
import stabilizer, copy, time
def ghz(n): return ([row(f"zz{i}", "I" * i + "ZZ" + "I" * (n - i - 2), "verified") for i in range(n - 1)]
                    + [row("xall", "X" * n, "verified")])
NQ = 12
more = [row("yy01", "YY" + "X" * (NQ - 2)), row("yy23", "XXYY" + "X" * (NQ - 4)), row("y4", "YYYY" + "X" * (NQ - 4)),
        row("z0", "Z" + "I" * (NQ - 1)), row("x0", "X" + "I" * (NQ - 1)), row("zall", "Z" * NQ)]
q = qz({"rows": ghz(NQ) + more, "claim": "~yy01 & ~yy23 & y4"})
ok(q["verdict"] == "TRUE IN THE LATTICE" and q["probability"]["exact"] == "1" and q["lattice"]["qubits"] == NQ
   and q["lattice"]["knowledge_dimension"] == 1, f"GHZ on {NQ} qubits, Mermin's signs: two Y give -1, four give +1: {q['verdict']}")
q = qz({"rows": ghz(NQ) + more, "claim": "yy01 | ~y4"})
ok(q["verdict"] == "FALSE IN THE LATTICE" and q["probability"]["exact"] == "0", "the contrary is false")
q = qz({"rows": ghz(NQ) + more, "claim": "z0"})
ok(q["lattice"]["verdict"] == "undetermined" and q["probability"]["exact"] == "1/2", "one qubit of a GHZ state: 1/2")
q = qz({"rows": ghz(NQ) + more, "claim": "z0 = zall"})          # NQ even: Z...Z is in the group (the product of the pairs)
ok(q["lattice"]["verdict"] == "undetermined" and q["probability"]["exact"] == "1/2", f"z0 against the parity: {q['probability']}")
q = qz({"rows": ghz(NQ) + more, "claim": "zall"})
ok(q["verdict"] == "TRUE IN THE LATTICE", "the parity of an even GHZ state is settled by the pairs")
q = qz({"rows": ghz(NQ)[:-1] + more, "claim": "zall & (z0 | ~z0)"})
ok(q["lattice"]["verdict"] == "true" and q["lattice"]["knowledge_dimension"] == 2 and q["probability"] is None,
   "without the X question the knowledge is a plane: a verdict, no probability")
# literals that exclude each other (2026-11-29, stabilizer.reduce_claim): two anticommuting questions meet in zero and join
# to everything, so such parts of a claim are settled before anything is refused
q = qz({"rows": ghz(NQ) + more, "claim": "z0 & x0"})
ok(q["verdict"] == "FALSE IN THE LATTICE" and q["lattice"]["claim_dimension"] == 0,
   f"beyond four qubits: z0 & x0 is the zero subspace - false, not refused: {q['verdict']}")
q = qz({"rows": ghz(NQ) + more, "claim": "(z0 | x0) & (yy01 | ~yy01)"})
ok(q["verdict"] == "TRUE IN THE LATTICE" and q["lattice"]["claim_dimension"] == 2 ** NQ,
   f"z0 | x0 is the whole space, and so is a question with its negation: {q['verdict']}")
r = J.run({"rows": ghz(NQ) + more, "claim": "(z0 & zall) | x0"})
ok(r["report"]["qz"]["verdict"] == "REFUSED" and "do not commute" in r["report"]["qz"]["note"],
   "a claim whose non-commuting questions no conjunction and no disjunction settles is still refused, and says why")
G5 = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
DET5 = "~(g1 & g2 & g3 & g4 & e) & ~(g1 & g2 & g3 & g4 & ~e)"            # the code space meets neither e nor ~e
det5 = lambda e, st="unverified": qz({"rows": [row(f"g{i + 1}", g, st) for i, g in enumerate(G5)] + [row("e", e)], "claim": DET5})
anti5 = lambda e: any(sum(1 for x, y in zip(e, g) if "I" not in (x, y) and x != y) % 2 for g in G5)
low = ["".join(c if k == i else d if k == j else "I" for k in range(5)) for i in range(5) for j in range(i, 5)
       for c in "XYZ" for d in ("XYZ" if j > i else "X")]
low = sorted({e for e in low if e.strip("I")}); got5 = [det5(e)["verdict"] for e in low]
ok(len(low) == 105 and all(anti5(e) for e in low) and got5.count("TRUE IN THE LATTICE") == 105,
   f"[[5,1,3]] detects every error on one or two qubits (105 of them, each anticommutes with a generator): {got5.count('TRUE IN THE LATTICE')} judged true with nothing known")
q = det5("XXXXX"); q2 = det5("XXXXX", "verified")
ok(not anti5("XXXXX") and q["lattice"]["verdict"] == "undetermined" and q2["lattice"]["verdict"] == "false",
   f"the logical operator XXXXX is NOT detected: undetermined with nothing known, false with the code space prepared ({q['lattice']['verdict']}, {q2['lattice']['verdict']})")
r = J.run({"rows": ghz(NQ) + [row("no", "-" + "X" * NQ, "verified")], "claim": "xall"})
ok(r["report"]["qz"]["verdict"] == "INCONSISTENT", "X...X and its negative both verified")
r = J.run({"rows": ghz(NQ) + [row("z0", "Z" + "I" * (NQ - 1), "verified")], "claim": "xall"})
ok(r["report"]["qz"]["verdict"] == "INCONSISTENT", "a settled answer that anticommutes with another")
q = qz({"rows": ghz(NQ) + more + [{"name": "paid", "means": "paid", "status": "unverified"}], "claim": "z0 & paid"})
ok(q["probability"]["exact_range"] == ["0", "1/2"], f"an ordinary atom left open on {NQ} qubits: {q['probability']}")
t0 = time.time(); q = qz({"rows": ghz(100) + [row("yy", "YY" + "X" * 98)], "claim": "~yy"}); wide_s = time.time() - t0
ok(q["verdict"] == "TRUE IN THE LATTICE" and q["lattice"]["qubits"] == 100, "GHZ on 100 qubits")
# the two paths agree where both run: random Pauli documents on 1-3 qubits, every layer of the report compared
def pauli_doc(rnd):
    n = rnd.choice([1, 2, 2, 3, 3]); rs = []
    for i in range(rnd.randint(2, 5)):
        s = ("-" if rnd.random() < 0.25 else "") + "".join(rnd.choice("IXYZ") for _ in range(n))
        r_ = row(f"a{i}", s, rnd.choice(["verified", "refuted", "unverified", "unverified", "unverified"]),
                 rnd.choice([None] * 6 + ["0.3", "0.5..0.8"]))
        rs.append(r_)
    if rnd.random() < 0.2: rs.append({"name": "p", "means": "p", "status": "unverified"})
    names = [r_["name"] for r_ in rs]
    def f(d):
        if d == 0 or rnd.random() < 0.3:
            a = rnd.choice(names); return a if rnd.random() < 0.7 else "~" + a
        return "(" + f(d - 1) + " " + rnd.choice(["&", "|", "->", "^", "="]) + " " + f(d - 1) + ")"
    return {"rows": rs, "claim": f(rnd.choice([1, 2, 2]))}
def both(d):
    J.FORCE_STABILIZER = False; a = J.run(copy.deepcopy(d))
    J.FORCE_STABILIZER = True
    try: b = J.run(copy.deepcopy(d))
    finally: J.FORCE_STABILIZER = False
    if not a.get("ok"): return None
    qa, qb = copy.deepcopy(a["report"].get("qz")), copy.deepcopy(b["report"].get("qz"))
    if (qb.get("verdict") == "REFUSED" and "do not commute" in (qb.get("note") or "")): return "refused"
    for q_ in (qa, qb):
        if q_.get("lattice"): q_["lattice"].pop("method", None); q_["lattice"].pop("qubits", None)
    return qa == qb
def stab_census(k):
    rnd = random.Random(20261128); n = {True: 0, False: 0, "refused": 0, None: 0}
    for _ in range(k): n[both(pauli_doc(rnd))] += 1
    return n
sc = stab_census(700)
ok(sc[False] == 0 and sc[True] >= 300, f"stabilizer path against the dense path: {sc}")
stabilizer.MUTANT["no_sign"] = True
try: mc = stab_census(700)
finally: stabilizer.MUTANT.clear()
ok(mc[False] > 0, "the census does not see a stabilizer path that forgets the signs")
stabilizer.MUTANT["reduce_flip"] = True
try: mr = stab_census(700)
finally: stabilizer.MUTANT.clear()
ok(mr[False] > 0, "the census does not see literals that exclude each other given the wrong constant")
print(f"  stabilizer path: {sc[True]} random Pauli documents equal to the dense path in every layer, {sc['refused']} refused "
      f"(non-commuting claim no rule settles), 0 different; with the signs forgotten {mc[False]} differ, with the wrong constant "
      f"for excluding literals {mr[False]}; MEASURED GHZ on 100 qubits: {wide_s:.2f} s")

# 19. THE SQUARE ROOTS OF 3 AND 6 (2026-11-28, queue item F): Q(sqrt 2, sqrt 3) exact; directions at multiples of pi/12
from subspace import R23, number
import math
rnd = random.Random(7); wrong = 0
for _ in range(3000):
    f4 = lambda: Fr(rnd.randint(-9, 9), rnd.randint(1, 5))
    x = R23(R2(f4(), f4()), R2(f4(), f4())); y = R23(R2(rnd.randint(-5, 5), rnd.randint(-5, 5)), R2(rnd.randint(-5, 5), rnd.randint(-5, 5)))
    fl = lambda z: float(z.u.a) + float(z.u.b) * math.sqrt(2) + float(z.v.a) * math.sqrt(3) + float(z.v.b) * math.sqrt(6)
    lo, hi = x.approx(12)
    wrong += (abs(fl(x)) > 1e-9 and (x.sign() > 0) != (fl(x) > 0)) + (R23.parse(str(x)) != x) + (bool(y) and (x / y) * y != x)
    wrong += (abs(fl(x * y) - fl(x) * fl(y)) > 1e-6) + (not (lo <= hi and hi - lo < Fr(1, 10 ** 9) and float(lo) - 1e-9 <= fl(x) <= float(hi) + 1e-9))
ok(wrong == 0, f"Q(sqrt 2, sqrt 3): sign, product, quotient, text and enclosure against floats: {wrong} wrong")
UP = srow("up", "1 0", "verified")
q = qz({"rows": [UP, srow("d", "1 2-r3")], "claim": "d"})                      # the direction at pi/12, by its tangent
ok(q["probability"]["exact"] == "1/2+1/4r3" and q["probability"]["within"] == ["0.933012701", "0.933012702"]
   and q["probability"]["r3"] == "the square root of 3", f"cos^2(pi/12) = (2 + sqrt 3)/4: {q['probability']}")
q = qz({"rows": [UP, srow("d", "1/4r6+1/4r2 1/4r6-1/4r2")], "claim": "d"})    # the same direction by cos and sin
ok(q["probability"]["exact"] == "1/2+1/4r3", f"the same by cos(pi/12), sin(pi/12): {q['probability']}")
q = qz({"rows": [srow("a", "1 2-r3", "verified"), srow("b", "1/4r6+1/4r2 1/4r6-1/4r2")], "claim": "b"})
ok(q["verdict"] == "TRUE IN THE LATTICE", "one direction written two ways is one question")
q = qz({"rows": [UP, srow("d", "r3 1")], "claim": "d"}); ok(q["probability"]["exact"] == "3/4", "cos^2(pi/6) = 3/4")
q = qz({"rows": [UP, srow("d", "1 r3")], "claim": "d"}); ok(q["probability"]["exact"] == "1/4", "cos^2(pi/3) = 1/4")
q = qz({"rows": [srow("e", "1 -1+r2", "verified"), srow("d", "1 2-r3")], "claim": "d"})   # pi/8 against pi/12: both roots in one document
p_ = number(q["probability"]["exact"]); lo_, hi_ = p_.approx(12)
ok(abs(float(lo_) - math.cos(math.pi / 8 - math.pi / 12) ** 2) < 1e-9, f"cos^2(pi/8 - pi/12), exact in Q(sqrt 2, sqrt 3): {q['probability']}")
r = J.run({"rows": [UP, srow("d", "1 r5")], "claim": "d"})
ok(not r.get("ok") or r["report"]["qz"]["verdict"] == "REFUSED", "r5 is not a number of the judge: refused, not guessed")

# 20. AN IMPLICATION ACROSS CONTEXTS (2026-11-28, calibration K7): ~p | q has no modus ponens; the Sasaki hook beside it
q = qz({"rows": [row("up", "Z", "verified"), row("x", "X")], "claim": "up -> x"})
ok(q["verdict"].startswith("TRUE IN THE LATTICE") and q["probability"]["exact"] == "1", "the kernel's reading: ~up | x is the whole space")
ok(q["verdict"] == "TRUE IN THE LATTICE (-> READ AS ~p | q; AS THE SASAKI HOOK: FALSE)",
   f"the verdict LINE carries the hook's reading where the two differ (2026-11-29): {q['verdict']!r}")
ok(q["lattice"]["sasaki"] == {"verdict": "false", "claim_dimension": 1, "probability": "0"} and "no modus ponens" in q["lattice"]["warning"],
   f"the hook's reading is said beside it: {q['lattice'].get('sasaki')}")
HARDY = [srow("psi", "1 1 1 0", "verified"), row(*Z1), row(*Z2), row(*X1), row(*X2)]
q = qz({"rows": HARDY, "claim": "(~(z1 & ~x2) & ~(~x1 & z2) & ~(~z1 & ~z2)) -> ~(~x1 & ~x2)"})
ok(q["lattice"]["verdict"] == "true" and q["lattice"]["sasaki"]["verdict"] == "false" and q["lattice"]["sasaki"]["probability"] == "0",
   f"Hardy's classical inference: true as ~p | q, false as the hook: {q['lattice']}")
q = qz({"rows": HARDY, "claim": "~x1 & ~x2"}); ok(q["probability"]["exact"] == "1/12", "and the event it forbids happens with probability 1/12")
q = qz({"rows": [row(*Z1, "verified"), row(*Z2)], "claim": "z1 -> z2"})
ok("sasaki" not in q["lattice"] and "warning" not in q["lattice"], "inside one context the two readings are one: nothing is added")
q = qz({"rows": [row("up", "Z", "verified"), row("x", "X"), {"name": "paid", "means": "paid", "status": "unverified"}], "claim": "(up -> x) | paid"})
ok(q["lattice"]["sasaki"]["probability_range"] == ["0", "1"] and q["lattice"]["sasaki"]["verdict"] == "undetermined"
   and q["lattice"]["verdict"] == "true", f"with an ordinary atom left open: {q['lattice']}")
# <-> needs no second reading, and the hook keeps modus ponens where ~p | q does not: random subspaces of Q^4
from subspace import Space
rnd = random.Random(3); S4 = Space(4); eq_ = mp_h = mp_m = 0
for _ in range(1500):
    p_, q_ = (S4.rref([[rnd.randint(-2, 2) for _ in range(4)] for _ in range(rnd.randint(0, 4))]) for _ in range(2))
    hk = lambda a, b: S4.join(S4.comp(a), S4.meet(a, b))
    eq_ += S4.meet(hk(p_, q_), hk(q_, p_)) == S4.join(S4.meet(p_, q_), S4.meet(S4.comp(p_), S4.comp(q_)))
    mp_h += S4.leq(S4.meet(p_, hk(p_, q_)), q_); mp_m += S4.leq(S4.meet(p_, S4.join(S4.comp(p_), q_)), q_)
ok(eq_ == 1500 and mp_h == 1500 and mp_m < 1500, f"<-> is the Sasaki biconditional {eq_}/1500; modus ponens: hook {mp_h}, ~p | q {mp_m}")

# 21. OVER THE KERNEL'S CAP (2026-11-28, calibration K5): the stable reading only, said aloud; Kochen-Specker sets reach the layers
# UPDATED 2026-12-01 (Logik2, the curator's word «что можешь делай» while Logic1 is away; logged for Logic1): since ZTL 59b9bee
# the kernel takes 18 repeated atoms ITSELF — no E_TOOBIG, no stable-only route. The checks below assert today's facts,
# measured the same day: full set REFUTED IF STABLE; eight bases OPEN (was QZ's UNSETTLED — the same fact: the completions
# disagree); the degree document is judged, not refused. stable_only and its census stay (Logic1's call; reachable only
# over the 64-atom / 16-comparison cap).
sys.path.insert(0, __file__.rsplit("/", 1)[0] + "/../../calib")
import ks18_set
KN = {v: f"v{i}" for i, v in enumerate(ks18_set.vecs)}
def one_of(b):
    a = [KN[v] for v in b]
    return "(" + " & ".join(["(" + " | ".join(a) + ")"] + [f"~({x} & {y})" for i, x in enumerate(a) for y in a[i + 1:]]) + ")"
def ks_doc(bs): return {"rows": [srow(KN[v], " ".join(map(str, v))) for v in ks18_set.vecs], "claim": " & ".join(one_of(b) for b in bs)}
r = J.zfl.run(ks_doc(ks18_set.bases))
ok(r.get("ok") and r["report"]["judge"]["disposition"] == "REFUTED IF STABLE" and not any(i.get("code") == "E_TOOBIG" for i in r["issues"]),
   "the kernel itself takes 18 repeated atoms (since ZTL 59b9bee): REFUTED IF STABLE")
q = qz(ks_doc(ks18_set.bases))
ok(q["kernel"] == "REFUTED IF STABLE" and q["stable"]["verdict"] == "WITHDRAWN" and q["lattice"]["verdict"] == "true"
   and not q.get("kernel_reading"),
   f"the 18 vectors of Cabello et al.: no classical colouring, true in the lattice: {q['kernel']}, {q['lattice']['verdict']}")
q = qz(ks_doc(ks18_set.bases[:8]))
ok(q["kernel"] == "OPEN" and q["lattice"]["verdict"] == "true", "eight of the nine bases can be coloured: the kernel's completions disagree (OPEN)")
r = J.run({"rows": [srow(KN[v], " ".join(map(str, v))) for v in ks18_set.vecs] + [row("deg", "ZI", degree="0.5")],
           "claim": " & ".join(one_of(b) for b in ks18_set.bases)})
ok(r.get("ok") and r["report"]["judge"]["disposition"] == "REFUTED IF STABLE", "a document that is not plain (a degree) is judged too, not refused")
# the route's reading against the kernel's own, on documents UNDER the cap (the route is forced on them)
def plain_doc(rnd):
    names = [f"a{i}" for i in range(rnd.randint(2, 7))]
    rs = [{"name": a, "means": a, "status": rnd.choice(["verified", "refuted", "unverified", "unverified", "unverified"])} for a in names]
    for r_ in rs:
        if r_["status"] != "unverified": r_["ground"] = "g"
    def f(d):
        if d == 0 or rnd.random() < 0.25:
            a = rnd.choice(names); return a if rnd.random() < 0.7 else "~" + a
        return "(" + f(d - 1) + " " + rnd.choice(["&", "|", "->", "^", "="]) + " " + f(d - 1) + ")"
    return {"rows": rs, "claim": f(rnd.choice([2, 3, 3]))}
def cap_census(k):
    rnd = random.Random(20261128); same = diff = 0; kinds = {}
    for _ in range(k):
        d = plain_doc(rnd); r_ = J.zfl.run(d)
        if not r_.get("ok"): continue
        kd = r_["report"]["judge"]["disposition"]
        s_ = J.stable_only(d, {"issues": [{"level": "error", "code": "E_TOOBIG", "hint": "forced: atoms occur more than once"}]})
        want = "EARNED IF STABLE" if kd.startswith("EARNED") else "REFUTED IF STABLE" if kd.startswith("REFUTED") else "UNSETTLED"
        got = s_["report"]["judge"]["disposition"]; same += got == want; diff += got != want; kinds[kd] = kinds.get(kd, 0) + 1
    return same, diff, kinds
same, diff, kinds = cap_census(1500)
ok(diff == 0 and same >= 1000 and len(kinds) >= 5, f"the stable-only reading against the kernel's verdict under the cap: {same} same, {diff} different, {kinds}")
J.MUTANT_STABLE = True
try: msame, mdiff, _ = cap_census(1500)
finally: J.MUTANT_STABLE = False
ok(mdiff > 0, "the census does not see a wrong truth table")
print(f"  over the cap: the stable-only reading equals the kernel's on {same} random plain documents under the cap ({kinds}); sabotaged: {mdiff} differ")

# 22. AN INEQUALITY BETWEEN AVERAGES (2026-11-28, queue item M; functional.py): the classical range and the quantum value, both exact
import functional, itertools
E0, E1 = (1, 0), (0, 1)
side = {"a": sub(ket(Ap, E0), ket(Ap, E1)), "a2": sub(ket(A2p, E0), ket(A2p, E1)),      # Alice's two questions, Bob's two
        "b": sub(ket(E0, Bp), ket(E1, Bp)), "b2": sub(ket(E0, B2p), ket(E1, B2p))}
CH = "a*b + a*b2 + a2*b - a2*b2"
def fn(doc): return qz(doc)["functional"]
f_ = fn({"rows": [PHI] + [srow(k, v) for k, v in side.items()], "claim": "a | ~a", "functional": CH})
ok(f_["classical"]["max"] == "2" and f_["classical"]["min"] == "-2" and f_["classical"]["assignments"] == 16, f"CHSH, classical: {f_['classical']}")
ok(f_["quantum"]["value"] == "2r2" and f_["quantum"]["within"] == ["2.828427124", "2.828427125"]
   and f_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE" and "state_independent" not in f_,
   f"CHSH in the state (|00> + |11>)/sqrt 2: 2*sqrt(2) exactly, above 2: {f_['quantum']}, {f_['verdict']}")
ok(f_["standing"].startswith("on credit"), "the functional rests on declarations: on credit without witnesses")
f_ = fn({"rows": [srow(k, v) for k, v in side.items()], "claim": "a | ~a", "functional": CH})
ok(f_["above_classical_max"] == "some" and f_["below_classical_min"] == "some" and f_["state_independent"] is False
   and f_["quantum"]["max_within"] == ["2.828427124", "2.828427125"] and f_["quantum"]["min_within"] == ["-2.828427125", "-2.828427124"],
   f"CHSH with no state settled: some states above 2, some below -2, Tsirelson's bound enclosed: {f_['quantum']}")
f_ = fn({"rows": [srow("s", "1 0 0 0", "verified")] + [srow(k, v) for k, v in side.items()], "claim": "a | ~a", "functional": CH})
ok(f_["verdict"] == "WITHIN THE CLASSICAL RANGE IN EVERY STATE" and f_["quantum"]["value"] == "r2", f"CHSH in a product state: {f_['quantum']}")
f_ = fn({"rows": [PHI] + [srow(k, v, "verified" if k == "a" else "unverified") for k, v in side.items()], "claim": "a", "functional": CH})
ok(f_["verdict"] == "REFUSED" and "cannot hold together" in f_["note"], "a settled answer the state does not give: refused")
# Yu and Oh's 13 rays: 8 for every assignment of definite values, 25/3 in EVERY quantum state (PRL 108, 030402)
YV = [(1,0,0),(0,1,0),(0,0,1),(0,1,-1),(0,1,1),(1,0,-1),(1,0,1),(1,-1,0),(1,1,0),(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1)]
YP = [(i, j) for i, j in itertools.combinations(range(13), 2) if sum(x * y for x, y in zip(YV[i], YV[j])) == 0]   # 24 orthogonal pairs
YO = [srow(f"v{i}", " ".join(map(str, v))) for i, v in enumerate(YV)]
def yo_fn(keep): return (" ".join(f"- v{i}" for i in keep) + " " +
                         " ".join(f"- 1/2 v{i}*v{j}" for i, j in YP if i in keep and j in keep))
f_ = fn({"rows": YO, "claim": "v0 | ~v0", "functional": yo_fn(range(13))})   # the paper's A = 1 - 2P is minus this layer's observable
ok(f_["classical"]["max"] == "8" and f_["classical"]["assignments"] == 8192 and f_["quantum"] == {"value": "25/3", "in": "every state of the knowledge"}
   and f_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE" and f_["state_independent"] is True,
   f"Yu-Oh: classical 8, quantum 25/3 in every state: {f_['classical']}, {f_['quantum']}")
f_ = fn({"rows": YO[:12], "claim": "v0 | ~v0", "functional": yo_fn(range(12))})
ok("value" not in f_["quantum"] and f_["state_independent"] is False and f_["above_classical_max"] == "some",
   f"one ray dropped: the value depends on the state, the state-independence is gone: {f_['quantum']}, {f_['verdict']}")
f_ = fn({"rows": YO[1:], "claim": "v1 | ~v1", "functional": yo_fn(range(1, 13))})   # an axis ray dropped: still one number, no violation
ok(f_["quantum"] == {"value": "22/3", "in": "every state of the knowledge"} and f_["classical"]["max"] == "8"
   and f_["verdict"] == "WITHIN THE CLASSICAL RANGE IN EVERY STATE", f"an axis ray dropped: 22/3 in every state, below 8: {f_['quantum']}")
# refused by form; the classical side keeps a settled answer; A*A = 1
RZX = [row("z", "Z"), row("x", "X"), {"name": "p", "means": "p", "status": "unverified"}]
for text, why in (("z*x", "cannot be asked together"), ("z + p", "no question"), ("z + q", "no row"), ("z + + x", "not a term"),
                  ("z x", None), ("2 * ", "no question after"), ("z * 2", "no question after"), ("1/0 z", "not a number")):
    f_ = fn({"rows": RZX, "claim": "z | ~z", "functional": text})
    if why is None: ok(f_["verdict"] == "REFUSED", f"'{text}' reads as the product z*x: refused as one")
    else: ok(f_["verdict"] == "REFUSED" and why in f_["note"], f"'{text}': {f_.get('note')}")
f_ = fn({"rows": [row("z", "Z", "verified"), row("x", "X")], "claim": "z", "functional": "3 z*z*z + x - 1/2"})
ok(f_["classical"] == dict(f_["classical"], min="3/2", max="7/2", assignments=2, kept={"z": 1}) and f_["quantum"]["value"] == "5/2",
   f"a settled answer is kept on the classical side; z*z*z = z; a constant term: {f_['classical']}, {f_['quantum']}")
ok(fn({"rows": [row(f"q{i}", "ZIII"[:4]) for i in range(25)], "claim": "q0 | ~q0", "functional": " + ".join(f"q{i}" for i in range(25))})["verdict"] == "REFUSED",
   "more questions than the layer counts: refused, not sampled")
# against an independent computation: numpy eigenvalues and brute-force enumeration, random Pauli functionals on two qubits
import numpy as np
PM = {"I": np.eye(2), "X": np.array([[0, 1], [1, 0]]), "Y": np.array([[0, -1j], [1j, 0]]), "Z": np.diag([1.0, -1.0])}
def pmat(sg): return (-1 if sg.startswith("-") else 1) * np.kron(PM[sg.lstrip("-")[0]], PM[sg.lstrip("-")[1]])
def fn_census(k):
    rnd = random.Random(2026112822); seen = bad = refused = 0; kinds = {}
    for _ in range(k):
        terms = []; st = {}
        if rnd.random() < 0.5:                                # any strings, any products: many are refused
            names = [f"q{i}" for i in range(rnd.randint(2, 5))]
            strs = {a: ("-" if rnd.random() < 0.2 else "") + "".join(rnd.choice("IXYZ") for _ in range(2)) for a in names}
            for _ in range(rnd.randint(2, 6)):
                terms.append((Fr(rnd.randint(-4, 4), rnd.randint(1, 3)), rnd.sample(names, rnd.randint(1, min(3, len(names))))))
            if rnd.random() < 0.4: st = {names[0]: rnd.choice(["verified", "refuted"])}
        else:                                                 # two parties: one side's questions times the other's (CHSH's shape)
            al = [f"a{i}" for i in range(rnd.randint(2, 3))]; bo = [f"b{i}" for i in range(rnd.randint(2, 3))]
            strs = {a: ("-" if rnd.random() < 0.2 else "") + rnd.choice("XYZ") + "I" for a in al}
            strs.update({b: ("-" if rnd.random() < 0.2 else "") + "I" + rnd.choice("XYZ") for b in bo})
            for a in al:
                for b in bo:
                    if rnd.random() < 0.85: terms.append((Fr(rnd.choice([-1, 1]) * rnd.randint(1, 2)), [a, b]))
            if rnd.random() < 0.3: terms.append((Fr(rnd.randint(-2, 2), 2), [rnd.choice(al + bo)]))
            names = al + bo
            if rnd.random() < 0.5:                            # a Bell state settled by its two stabilizers
                strs.update({"sx": rnd.choice(["XX", "-XX"]), "sz": rnd.choice(["ZZ", "-ZZ"])}); names = names + ["sx", "sz"]
                st = {"sx": "verified", "sz": "verified"}
        if not terms: terms = [(Fr(1), [names[0]])]
        text = " ".join(("+ " if c >= 0 else "- ") + str(abs(c)) + " " + "*".join(ns) for c, ns in terms)
        f_ = J.run({"rows": [row(a, strs[a], st.get(a, "unverified")) for a in names], "claim": f"{names[0]} | ~{names[0]}", "functional": text})["report"]["qz"]["functional"]
        mats = {a: pmat(strs[a]) for a in names}
        commuting = all(np.allclose(mats[a] @ mats[b], mats[b] @ mats[a]) for c, ns in terms for a in ns for b in ns)
        if f_["verdict"] == "REFUSED":
            refused += 1; bad += commuting and "cannot hold together" not in f_["note"]; continue
        bad += not commuting; seen += 1
        used_ = sorted({a for _, ns in terms for a in ns})
        fix = {a: (1 if v == "verified" else -1) for a, v in st.items()}; free = [a for a in used_ if a not in fix]
        vals = []
        for bits in itertools.product((1, -1), repeat=len(free)):
            v = dict(zip(free, bits), **fix); vals.append(sum(c * (1 if not ns else int(np.prod([v[a] for a in ns]))) for c, ns in terms))
        bad += (f_["classical"]["max"] != str(max(vals))) + (f_["classical"]["min"] != str(min(vals)))
        O = sum(float(c) * (np.linalg.multi_dot([mats[a] for a in ns]) if len(ns) > 1 else mats[ns[0]]) for c, ns in terms)
        Pk = np.eye(4)
        for a, v in fix.items(): Pk = Pk @ ((np.eye(4) + v * mats[a]) / 2)
        w, U = np.linalg.eigh(Pk); Bk = U[:, w > 0.5]; ev = np.linalg.eigvalsh(Bk.conj().T @ O @ Bk)
        qv = f_["quantum"]
        lo_, hi_ = ((float(Fr(qv["value"])),) * 2 if "value" in qv else (float(qv["min_within"][0]), float(qv["max_within"][1])))
        bad += abs(ev.min() - lo_) > 1e-6 or abs(ev.max() - hi_) > 1e-6
        cmx, cmn = float(max(vals)), float(min(vals))
        if all(abs(e - cmx) > 1e-6 and abs(e - cmn) > 1e-6 for e in ev):
            up = "every" if ev.min() > cmx else "some" if ev.max() > cmx else "none"
            dn = "every" if ev.max() < cmn else "some" if ev.min() < cmn else "none"
            bad += (f_["above_classical_max"] != up) + (f_["below_classical_min"] != dn)
        kinds[f_["verdict"][:28]] = kinds.get(f_["verdict"][:28], 0) + 1
    return seen, bad, refused, kinds
seen, bad_, refused, kinds = fn_census(400)
ok(bad_ == 0 and seen >= 100 and len(kinds) >= 2, f"functionals against numpy and enumeration: {seen} compared, {bad_} wrong, {refused} refused, {kinds}")
for m_ in ("classical", "sign"):
    functional.MUTANT[m_] = True
    try: _, mb, _, _ = fn_census(400)
    finally: functional.MUTANT.clear()
    ok(mb > 0, f"the census does not see the sabotage {m_!r}")
print(f"  functionals: {seen} random Pauli functionals equal to numpy and to enumeration ({kinds}), {refused} refused (a product of questions that cannot be asked together)")

# 23. A CONSTRAINT ON THE CLASSICAL SIDE (2026-11-28): "... given <formula>" - only the assignments that satisfy it are counted
YT = [t_ for t_ in itertools.combinations(range(13), 3) if all((a_, b_) in YP for a_, b_ in itertools.combinations(t_, 2))]
EXCL = " & ".join(f"~(v{i} & v{j})" for i, j in YP); ONE = " & ".join("(" + " | ".join(f"v{k_}" for k_ in t_) + ")" for t_ in YT)
HH = "2 + 1/2 v9 + 1/2 v10 + 1/2 v11 + 1/2 v12"            # P9 + P10 + P11 + P12: how many of the four (1,1,1)-rays hold
f_ = fn({"rows": YO, "claim": "v0 | ~v0", "functional": HH})
ok(f_["classical"]["max"] == "4" and f_["quantum"]["value"] == "4/3" and f_["verdict"].startswith("WITHIN"), f"four rays, nothing assumed: {f_['classical']}")
f_ = fn({"rows": YO, "claim": "v0 | ~v0", "functional": HH + " given " + EXCL + " & " + ONE})
ok(f_["classical"]["max"] == "1" and f_["classical"]["allowed"] == 24 and f_["classical"]["given_in_the_lattice"] == "true"
   and f_["quantum"]["value"] == "4/3" and f_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE" and "warning" not in f_["classical"],
   f"Yu and Oh's own argument: under the 24 colourings at most one of the four rays, in every state 4/3: {f_['classical']}")
functional.MUTANT["given"] = True
try: f_ = fn({"rows": YO, "claim": "v0 | ~v0", "functional": HH + " given " + EXCL + " & " + ONE})
finally: functional.MUTANT.clear()
ok(f_["classical"]["max"] == "4", "the constraint forgotten (the sabotage) is seen: the bound is 4 again")
f_ = fn({"rows": [row("z", "Z"), row("x", "X")], "claim": "z | ~z", "functional": "z + x given z & x"})
ok(f_["classical"] == dict(f_["classical"], max="2", min="2", allowed=1, given_in_the_lattice="false") and "does not satisfy" in f_["classical"]["warning"],
   f"a constraint the lattice refutes is said: {f_['classical']}")
f_ = fn({"rows": [row("z", "Z"), row("x", "X")], "claim": "z | ~z", "functional": "z + x given z & ~z"})
ok(f_["verdict"] == "NO CLASSICAL ASSIGNMENT" and f_["classical"]["allowed"] == 0, "a constraint nothing satisfies: no classical value")
for text, why in (("z + x given z &", "not a formula"), ("z + x given z | p", "no question"), ("z + x given q", "no row")):
    f_ = fn({"rows": RZX, "claim": "z | ~z", "functional": text}); ok(f_["verdict"] == "REFUSED" and why in f_["note"], f"'{text}': {f_.get('note')}")
t0 = time.time()                                             # Kochen-Specker as an inequality: no classical side at all
f_ = fn({"rows": ks_doc(ks18_set.bases)["rows"], "claim": "v0 | ~v0",
         "functional": " + ".join(f"v{i}" for i in range(18)) + " given " + " & ".join(one_of(b) for b in ks18_set.bases)})
ok(f_["verdict"] == "NO CLASSICAL ASSIGNMENT" and f_["classical"]["assignments"] == 2 ** 18,
   f"the 18 vectors: of 2^18 assignments none has exactly one true ray in every basis: {f_['classical']}")
print(f"  constraint: Yu-Oh's own argument (24 colourings: at most 1, quantum 4/3); KS-18: none of 2^18 assignments ({time.time() - t0:.1f} s)")

# 24. FUNCTIONALS ON MANY QUBITS (2026-11-28): Pauli questions on the stabilizer formalism; Mermin's inequality on GHZ
def mermin(n, state=True):
    """Mermin's operator: the sum over the strings of X and Y with an even number of Y, sign (-1)^(#Y/2); questions x_k, y_k"""
    rs = [row(f"x{k}", "I" * k + "X" + "I" * (n - k - 1)) for k in range(n)] + [row(f"y{k}", "I" * k + "Y" + "I" * (n - k - 1)) for k in range(n)]
    if state: rs += ghz(n)
    ts = [("- " if (sum(T_) // 2) % 2 else "+ ") + "*".join((f"y{k}" if t_ else f"x{k}") for k, t_ in enumerate(T_))
          for T_ in itertools.product((0, 1), repeat=n) if sum(T_) % 2 == 0]
    return {"rows": rs, "claim": "x0 | ~x0", "functional": " ".join(ts)}
def two_ways(d):
    a_ = fn(d); functional.FORCE_STABILIZER = True
    try: b_ = fn(d)
    finally: functional.FORCE_STABILIZER = False
    return a_, b_
cut_ = lambda f__: {k: v for k, v in f__.items() if k not in ("method", "text")}
for n_, cl_, qu_ in ((3, "2", "4"), (4, "4", "8")):
    a_, b_ = two_ways(mermin(n_))
    ok(a_["classical"]["max"] == cl_ and a_["quantum"]["value"] == qu_ and a_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE"
       and cut_(a_) == cut_(b_) and "stabilizer" in b_["method"], f"Mermin on {n_} qubits: {cl_} against {qu_}, the two paths equal: {a_['quantum']}, {b_['quantum']}")
    a_, b_ = two_ways(mermin(n_, state=False))
    ok(a_["above_classical_max"] == "some" and b_["verdict"] == "NOT SETTLED BY THE BOUND" and "not tight" in b_["quantum"]["bound"]
       and float(b_["quantum"]["max_within"][1]) >= float(a_["quantum"]["max_within"][0]),
       f"no state settled: the dense path says 'some states', the many-qubit path only bounds it: {b_['quantum']}")
t0 = time.time(); f_ = fn(mermin(10)); t10 = time.time() - t0
ok(f_["classical"]["max"] == "32" and f_["classical"]["assignments"] == 2 ** 20 and f_["quantum"]["value"] == "512"
   and f_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE" and f_["knowledge_dimension"] == 1,
   f"Mermin on 10 qubits: 2^5 over 2^20 assignments against 2^9: {f_['classical']['max']}, {f_['quantum']}")
t0 = time.time(); f_ = fn(mermin(12)); t12 = time.time() - t0
ok(f_["classical"]["max"] == "64" and f_["classical"]["assignments"] == 2 ** 24 and f_["quantum"]["value"] == "2048", f"Mermin on 12 qubits: {f_['classical']['max']}, {f_['quantum']}")
f_ = fn(mermin(13))
ok(f_["verdict"] == "REFUSED" and "at most 24" in f_["note"], "26 open questions: refused, not sampled")
f_ = fn({"rows": ghz(6) + [row("z0", "ZIIIII"), row("x0", "XIIIII")], "claim": "xall", "functional": "z0*x0"})
ok(f_["verdict"] == "REFUSED" and "cannot be asked together" in f_["note"], "a product of anticommuting strings on six qubits: refused")
f_ = fn({"rows": ghz(6) + [row("zzz", "ZZIIII"), row("z0", "ZIIIII")], "claim": "xall", "functional": "zzz + 3 z0 given zzz"})
ok(f_["quantum"]["value"] == "1" and f_["classical"]["given_in_the_lattice"] == "true" and f_["classical"]["max"] == "4",
   f"six qubits: a string of the settled group is 1, one that anticommutes averages to 0; the constraint read on the strings: {f_['quantum']}, {f_['classical']}")
def wide_census(k):
    rnd = random.Random(20261128 + 7); same = diff = loose = 0
    for _ in range(k):
        n_ = rnd.choice([2, 3]); names_ = [f"q{i}" for i in range(rnd.randint(2, 4))]
        strs_ = {a: ("-" if rnd.random() < 0.2 else "") + "".join(rnd.choice("IXYZ") for _ in range(n_)) for a in names_}
        st_ = {a: rnd.choice(["verified", "refuted", "unverified", "unverified"]) for a in names_}
        text_ = " ".join(rnd.choice(["+ ", "- "]) + str(rnd.randint(1, 3)) + " " + "*".join(rnd.sample(names_, rnd.randint(1, 2))) for _ in range(rnd.randint(1, 4)))
        a_, b_ = two_ways({"rows": [row(a, strs_[a], st_[a]) for a in names_], "claim": f"{names_[0]} | ~{names_[0]}", "functional": text_})
        if a_["verdict"] == "REFUSED" or b_["verdict"] == "REFUSED":
            diff += a_["verdict"] != b_["verdict"]; continue
        if "value" in b_["quantum"]: same += cut_(a_) == cut_(b_); diff += cut_(a_) != cut_(b_)
        else:                                                        # only a bound: it must hold the dense path's enclosure
            lo_ = float(a_["quantum"]["min_within"][0]) if "value" not in a_["quantum"] else float(Fr(a_["quantum"]["value"]))
            hi_ = float(a_["quantum"]["max_within"][1]) if "value" not in a_["quantum"] else lo_
            fine = float(b_["quantum"]["min_within"][0]) <= lo_ + 1e-6 and hi_ - 1e-6 <= float(b_["quantum"]["max_within"][1])
            fine = fine and "value" not in a_["quantum"] and a_["classical"] == b_["classical"]
            loose += fine; diff += not fine
    return same, diff, loose
ws, wd, wl = wide_census(500)
ok(wd == 0 and ws >= 100 and wl >= 20, f"many-qubit functionals against the dense path: {ws} equal, {wl} bounded truly, {wd} different")
functional.MUTANT["wide_keep"] = True
try: _, md_, _ = wide_census(500)
finally: functional.MUTANT.clear()
ok(md_ > 0, "the census does not see a many-qubit path that keeps the strings averaging to zero")
print(f"  many qubits: Mermin on 10 qubits {t10:.1f} s (2^20 assignments), on 12 qubits {t12:.1f} s (2^24); against the dense path "
      f"{ws} equal, {wl} bounded truly, 0 different; sabotaged {md_} differ")

# 25. TIME (2026-11-29, queue items J1, J2): questions asked one after another - rows with `at`
import histories
def trow(name, obs_, at, status="unverified"): return dict(row(name, obs_, status), at=at)
def tsrow(name, sub_, at, status="unverified"): return dict(srow(name, sub_, status), at=at)
# J1, Leggett-Garg: sigma_z under H = w*sigma_x at three moments, the Bloch angle pi/3 per step (half-angles 0, pi/6, pi/3)
LGQ = [tsrow("q1", "1 0", 1), tsrow("q2", "1/2r3 0:1/2", 2), tsrow("q3", "1/2 0:1/2r3", 3)]; K3 = "q1*q2 + q2*q3 - q1*q3"
f_ = fn({"rows": LGQ, "claim": "q1 | ~q1", "functional": K3})
ok(f_["classical"]["max"] == "1" and f_["quantum"] == {"value": "3/2", "in": "every state of the knowledge"}
   and f_["verdict"] == "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE" and f_["sequential"]["terms"] == ["q1*q2", "q2*q3", "q1*q3"]
   and "TWO assumptions" in f_["sequential"]["reading"], f"Leggett-Garg at steps of pi/3: classically at most 1, 3/2 in every state: {f_['quantum']}")
f_ = fn({"rows": [LGQ[2], LGQ[0], LGQ[1]], "claim": "q1 | ~q1", "functional": "q2*q1 + q3*q2 - q3*q1"})
ok(f_["quantum"]["value"] == "3/2", "the rows and the factors written out of order: the moment decides, not the writing")
f_ = fn({"rows": [{k_: v_ for k_, v_ in r_.items() if k_ != "at"} for r_ in LGQ], "claim": "q1 | ~q1", "functional": K3})
ok(f_["verdict"] == "REFUSED" and "WHEN each is asked" in f_["note"], "without moments the product of such questions is refused, as before")
f_ = fn({"rows": [tsrow("q1", "1 0", 1), tsrow("q2", "2 0:1", 2), tsrow("q3", "3 0:4", 3)], "claim": "q1 | ~q1", "functional": K3})
ok(f_["quantum"]["value"] == "37/25", f"a rational Leggett-Garg (cos = 3/5 per step): 3/5 + 3/5 + 7/25 = 37/25 > 1: {f_['quantum']}")
f_ = fn({"rows": [tsrow("q1", "1 0", 1), tsrow("q2", "1/2r3 0:1/2", 1)], "claim": "q1 | ~q1", "functional": "q1*q2"})
ok(f_["verdict"] == "REFUSED" and "at the moment 1" in f_["note"], "two such questions at ONE moment: refused")
f_ = fn({"rows": [trow("q1", "Z", "soon")], "claim": "q1 | ~q1", "functional": "q1"})
ok(f_["verdict"] == "REFUSED" and "not a moment" in f_["note"], "a moment that is not a number: refused")
# three moments against Lueders' rule done by hand (numpy): E[abc] = sum of a*b*c*|P_c P_b P_a psi|^2; and the order sabotaged
def seq_census(k):
    rnd = random.Random(20261129); wrong = seen = 0
    for _ in range(k):
        vs = [(rnd.randint(-3, 3), rnd.randint(-3, 3), rnd.randint(-3, 3), rnd.randint(-3, 3)) for _ in range(3)]
        if any(v == (0, 0, 0, 0) for v in vs): continue
        ps = (rnd.randint(-3, 3), rnd.randint(-3, 3), rnd.randint(-3, 3), rnd.randint(-3, 3))
        if ps == (0, 0, 0, 0): continue
        ts_ = rnd.sample([1, 2, 3], 3); spec = lambda v: f"{v[0]}:{v[1]} {v[2]}:{v[3]}"
        rs = [srow("psi", spec(ps), "verified")] + [tsrow(f"q{i}", spec(vs[i]), ts_[i]) for i in range(3)]
        f__ = J.run({"rows": rs, "claim": "q0 | ~q0", "functional": "q0*q1*q2 + 2 q1*q0"})["report"]["qz"]["functional"]
        cv = [np.array([complex(v[0], v[1]), complex(v[2], v[3])]) for v in vs]; psi_ = np.array([complex(ps[0], ps[1]), complex(ps[2], ps[3])])
        psi_ = psi_ / np.linalg.norm(psi_); Pp = [np.outer(c, c.conj()) / np.vdot(c, c).real for c in cv]
        Pm = lambda i, sgn_: Pp[i] if sgn_ == 1 else np.eye(2) - Pp[i]
        od = sorted(range(3), key=lambda i: ts_[i]); e3 = 0.0
        for sg3 in itertools.product((1, -1), repeat=3):
            v_ = psi_
            for j_, i_ in enumerate(od): v_ = Pm(i_, sg3[j_]) @ v_
            e3 += sg3[0] * sg3[1] * sg3[2] * np.vdot(v_, v_).real
        o2 = sorted((0, 1), key=lambda i: ts_[i]); e2 = 0.0
        for sg2 in itertools.product((1, -1), repeat=2):
            v_ = Pm(o2[1], sg2[1]) @ (Pm(o2[0], sg2[0]) @ psi_); e2 += sg2[0] * sg2[1] * np.vdot(v_, v_).real
        got = f__["quantum"]; val_ = float(Fr(got["value"])) if "value" in got and "r" not in got["value"] else None
        seen += 1; wrong += val_ is None or abs(val_ - (e3 + 2 * e2)) > 1e-9
    return seen, wrong
sq_seen, sq_wrong = seq_census(150)
ok(sq_wrong == 0 and sq_seen >= 100, f"sequential products against Lueders' rule by hand: {sq_seen} compared, {sq_wrong} wrong")
functional.MUTANT["order"] = True
try: _, mw_ = seq_census(150)
finally: functional.MUTANT.clear()
ok(mw_ > 0, "the census does not see a product nested against time")
# J2, the record of outcomes: z, then x, then z
ZXZ = [trow("z1", "Z", 1), trow("x2", "X", 2), trow("z3", "Z", 3)]
q = qz({"rows": ZXZ, "claim": "z3 = z1"})
ok(q["verdict"] == "OPEN (probability 1/2)" and q["history"]["verdict"] == "undetermined" and q["history"]["records_possible"] == 8
   and q["lattice"] is None and "record of outcomes" in q["note"], f"z, x, z: the second z repeats the first with probability 1/2, in every state: {q['probability']}")
q = qz({"rows": [trow("z1", "Z", 1), trow("z2", "Z", 2)], "claim": "z2 = z1"})
ok(q["verdict"] == "TRUE IN EVERY RECORD" and q["probability"]["exact"] == "1", "z, then z at once: it repeats")
q = qz({"rows": [trow("z1", "Z", 1, "verified"), trow("x2", "X", 2)], "claim": "x2"})
ok(q["probability"]["exact"] == "1/2" and q["history"]["recorded"] == {"z1": True}, f"z recorded +, then x: 1/2 whatever the state was: {q['probability']}")
q = qz({"rows": [srow("psi", "3 4", "verified"), trow("z1", "Z", 1), trow("x2", "X", 2, "verified")], "claim": "z1"})
ok(q["probability"]["exact"] == "9/25", f"a later recorded outcome conditions an earlier open one (here it changes nothing: x after z is 1/2 either way): {q['probability']}")
q = qz({"rows": [srow("psi", "1 0", "verified"), trow("w1", "X", 1), tsrow("d2", "3 4", 2, "verified")], "claim": "w1"})
ok(q["probability"]["exact"] == "49/50", f"pre- and post-selection (Aharonov-Bergmann-Lebowitz): |<f|+><+|i>|^2 over the two ways = 49/50: {q['probability']}")
r = J.run({"rows": [trow("z1", "Z", 1, "verified"), trow("z2", "Z", 2, "refuted")], "claim": "z1"})
ok(r["report"]["qz"]["verdict"] == "INCONSISTENT", "z recorded +, then z recorded -: a record that cannot happen")
q = qz({"rows": [trow("z1", "Z", 1), trow("x2", "X", 2)], "claim": "(z1 & (x2 | ~x2)) = ((z1 & x2) | (z1 & ~x2))"})
ok(q["kernel"] == "EARNED IF STABLE" and q["verdict"] == "TRUE IN EVERY RECORD", "a record gives each question one value: the kernel's stable reading is the record's")
for d_, why in (({"rows": [srow("up", "1 0"), trow("z1", "Z", 1)], "claim": "up & z1"}, "have none"),
                ({"rows": [trow("z1", "Z", 1), trow("x1", "X", 1)], "claim": "z1"}, "same moment"),
                ({"rows": [trow(f"m{i}", "ZX"[i % 2], i) for i in range(13)], "claim": "m0"}, "at most 12")):
    r = J.run(d_); ok(r["report"]["qz"]["verdict"] == "REFUSED" and why in r["report"]["qz"]["note"], f"refused: {why}: {r['report']['qz'].get('note')}")
q = qz({"rows": [trow("z1", "Z", 1), trow("x2", "X", 2), {"name": "paid", "means": "paid", "status": "unverified"}], "claim": "x2 & paid"})
ok(q["probability"]["exact_range"] == ["0", "1/2"], f"an ordinary statement left open beside a record: {q['probability']}")
# the record layer against Lueders' rule by hand (numpy), random sequences on one qubit; and sabotaged
def rec_census(k):
    rnd = random.Random(2026112903); seen = wrong = incons = 0; kinds = {}
    for _ in range(k):
        m_ = rnd.randint(2, 4); vs = [(rnd.randint(-2, 2), rnd.randint(-2, 2), rnd.randint(-2, 2), rnd.randint(-2, 2)) for _ in range(m_)]
        if any(v == (0, 0, 0, 0) for v in vs): continue
        st_ = [rnd.choice(["verified", "refuted", "unverified", "unverified", "unverified"]) for _ in range(m_)]
        if all(x != "unverified" for x in st_): st_[rnd.randrange(m_)] = "unverified"
        ps = (rnd.randint(-2, 2), rnd.randint(-2, 2), rnd.randint(-2, 2), rnd.randint(-2, 2)); prep = rnd.random() < 0.6 and ps != (0, 0, 0, 0)
        spec = lambda v: f"{v[0]}:{v[1]} {v[2]}:{v[3]}"; ts_ = rnd.sample(range(1, 9), m_)
        names_ = [f"m{i}" for i in range(m_)]; free_ = [a for a, x in zip(names_, st_) if x == "unverified"]
        a1 = rnd.choice(free_); a2 = rnd.choice(names_); claim_ = rnd.choice([a1, f"~{a1}", f"{a1} = {a2}", f"{a1} | ~{a2}", f"{a1} & {a2}"])
        rs = ([srow("psi", spec(ps), "verified")] if prep else []) + [tsrow(names_[i], spec(vs[i]), ts_[i], st_[i]) for i in range(m_)]
        r_ = J.run({"rows": rs, "claim": claim_}); q_ = r_["report"]["qz"]
        if "CONTRADICTION" in q_: wrong += 1; continue
        cv = [np.array([complex(v[0], v[1]), complex(v[2], v[3])]) for v in vs]; Pp = [np.outer(c, c.conj()) / np.vdot(c, c).real for c in cv]
        od = sorted(range(m_), key=lambda i: ts_[i]); phi_ = J.formalize(claim_)
        if prep: rho = np.outer(np.array([complex(ps[0], ps[1]), complex(ps[2], ps[3])]), np.array([complex(ps[0], ps[1]), complex(ps[2], ps[3])]).conj()); rho = rho / np.trace(rho).real
        else: rho = np.eye(2) / 2
        num = den = 0.0; Enum = np.zeros((2, 2), complex); Eden = np.zeros((2, 2), complex)
        for bits in itertools.product((True, False), repeat=m_):
            if any((st_[i] == "verified" and not bits[i]) or (st_[i] == "refuted" and bits[i]) for i in range(m_)): continue
            C_ = np.eye(2, dtype=complex)
            for i_ in od: C_ = (Pp[i_] if bits[i_] else np.eye(2) - Pp[i_]) @ C_
            E_ = C_.conj().T @ C_; Eden += E_
            if functional.truth_of(phi_, lambda a: bits[names_.index(a)]): Enum += E_
        den = np.trace(Eden @ rho).real; num = np.trace(Enum @ rho).real
        if q_["verdict"] == "INCONSISTENT":
            incons += 1; wrong += np.linalg.norm(Eden if not prep else Eden @ rho) > 1e-9; continue
        seen += 1; pr = q_.get("probability") or {}
        if "exact" in pr: wrong += den < 1e-12 or abs(float(Fr(pr["exact"])) - num / den) > 1e-9
        elif not prep:                                               # it depends on the state: the two weights are not proportional
            wrong += np.linalg.norm(Enum * np.trace(Eden) - Eden * np.trace(Enum)) < 1e-9
        else: wrong += 1
        kinds[q_["verdict"][:12]] = kinds.get(q_["verdict"][:12], 0) + 1
    return seen, wrong, incons, kinds
rc_seen, rc_wrong, rc_inc, rc_kinds = rec_census(400)
ok(rc_wrong == 0 and rc_seen >= 200 and len(rc_kinds) >= 3, f"records against Lueders' rule by hand: {rc_seen} compared, {rc_wrong} wrong, {rc_inc} impossible records, {rc_kinds}")
histories.MUTANT["order"] = True
try: _, mo_, _, _ = rec_census(400)
finally: histories.MUTANT.clear()
ok(mo_ > 0, "the census does not see the measurements walked against time")
print(f"  time: Leggett-Garg 1 against 3/2; {sq_seen} sequential products and {rc_seen} records equal to Lueders' rule by hand ({rc_kinds}), "
      f"{rc_inc} impossible records; sabotaged: {mw_} and {mo_} differ")

# 26. WHAT IS MISSING (2026-11-29): which one open question, once answered, settles the claim; open by chance or for lack of knowledge
def one_of_(nx, a): return next(e for e in nx["one"] if e["row"] == a)
GH3 = [row("a", "ZZI", "verified"), row("b", "IZZ", "verified"), row("xxx", "XXX"), row("xyy", "XYY"), row("zii", "ZII")]
nx = J.next_checks({"rows": GH3, "claim": "~xyy"})
ok(nx["verdict"] == "OPEN" and nx["missing"] == ["xxx", "xyy"] and one_of_(nx, "xxx")["if_it_holds"] == "TRUE IN THE LATTICE"
   and one_of_(nx, "xxx")["if_it_fails"] == "FALSE IN THE LATTICE" and one_of_(nx, "zii")["settles"] == "no"
   and nx["why_open"].startswith("for lack of knowledge") and nx["plan"]["cost"] == "1",
   f"GHZ with X...X not yet asked: that one answer decides XYY: {nx['missing']}, {one_of_(nx, 'xxx')}")
nx = J.next_checks({"rows": [row("up", "Z", "verified"), row("x", "X"), row("z2", "Z")], "claim": "x"})
ok(nx["missing"] == [] and nx["why_open"].startswith("by chance") and "1/2" in nx["why_open"]
   and one_of_(nx, "x")["settles"] == "cannot be learned" and one_of_(nx, "x")["chance_it_holds"] == "1/2" and "disturbs" in one_of_(nx, "x")
   and one_of_(nx, "z2")["already_certain"] == "it holds" and one_of_(nx, "z2")["if_it_fails"] == "cannot happen",
   f"a known state and a question across it: nothing is missing, the claim is open by chance, 1/2: {nx['why_open']}")
nx = J.next_checks({"rows": [trow("z1", "Z", 1), trow("x2", "X", 2), trow("z3", "Z", 3)], "claim": "z3 = z1"})
ok(nx["missing"] == [] and nx["plan"]["cost"] == "2" and nx["plan"]["order"]["ask"] in ("z1", "z3") and one_of_(nx, "x2")["chance_it_holds"] == "1/2",
   f"a record with three open outcomes: no single one settles 'z3 = z1', two do: {nx['plan']}")
CST = [dict(row("a", "ZI"), check_cost="5"), dict(row("b", "IZ"), check_cost="1"), dict(row("c", "ZZ"), check_cost="1")]
nx = J.next_checks({"rows": CST, "claim": "a & b"})
def asked_(t_): return set() if not isinstance(t_, dict) or "ask" not in t_ else {t_["ask"]} | asked_(t_["if_it_holds"]) | asked_(t_["if_it_fails"])
ok(nx["plan"]["cost"] == "2" and asked_(nx["plan"]["order"]) == {"b", "c"},
   f"costs: the dear question is never asked - the cheap one and the parity settle it for 2, not 6: {nx['plan']}")
ok(J.next_checks({"rows": [row("up", "Z", "verified"), row("x", "X")], "claim": "up"})["note"].startswith("the claim is settled"), "a settled claim: nothing is missing")
ok("no row is open" in J.next_checks({"rows": [row("up", "Z", "verified"), srow("d", "3 4", "verified")], "claim": "up & d"}).get("note", "x")
   or J.next_checks({"rows": [row("up", "Z", "verified"), srow("d", "3 4", "verified")], "claim": "up & d"})["verdict"] == "INCONSISTENT", "nothing open, or an impossible document: no plan")
# every "settles whatever the answer" is checked by settling the row for real, both ways; and the sabotage is seen
def next_census(k):
    rnd = random.Random(2026112926); told = wrong = 0
    for _ in range(k):
        d_ = pauli_doc(rnd)
        if any(r_.get("degree") for r_ in d_["rows"]): continue
        nx_ = J.next_checks(d_)
        for e in nx_.get("one") or []:
            if e["settles"] != "whatever the answer": continue
            told += 1
            for yes_, said in ((True, e["if_it_holds"]), (False, e["if_it_fails"])):
                rs_ = [dict(r_, status="verified" if yes_ else "refuted", ground="g") if r_["name"] == e["row"] else r_ for r_ in d_["rows"]]
                v_ = J.run(dict(d_, rows=rs_))["report"]["qz"]["verdict"]
                wrong += (v_ != said) if said != "cannot happen" else (v_ != "INCONSISTENT")
                wrong += said != "cannot happen" and v_ not in J.SETTLED
    return told, wrong
nt, nw = next_census(250)
ok(nw == 0 and nt >= 20, f"'settles whatever the answer', settled for real both ways: {nt} told, {nw} wrong")
J.MUTANT_NEXT = True
try: _, mnw = next_census(250)
finally: J.MUTANT_NEXT = False
ok(mnw > 0, "the census does not see an impossible answer counted as a settling one")
print(f"  what is missing: {nt} single questions told to settle a claim whatever the answer - each settled for real both ways, 0 wrong; sabotaged {mnw} wrong")

# 27. SEVERAL RUNS IN ONE DOCUMENT (2026-11-29, queue item J3): pre- and post-selection; a claim that joins runs has no record
def rrow(name, sub_, at, run_, status="unverified"): return dict(tsrow(name, sub_, at, status), run=run_)
BOX = [srow("pre", "1 1 1", "verified"), rrow("b1", "1 0 0", 1, "A"), rrow("b2", "0 1 0", 1, "B"), rrow("b3", "0 0 1", 1, "C"),
       tsrow("post", "1 1 -1", 2, "verified")]                       # Aharonov and Vaidman's three boxes
for a_, v_, p_, run_ in (("b1", "TRUE IN EVERY RECORD", "1", "A"), ("b2", "TRUE IN EVERY RECORD", "1", "B"), ("b3", "OPEN (probability 1/5)", "1/5", "C")):
    q = qz({"rows": BOX, "claim": a_})
    ok(q["verdict"] == v_ and q["probability"]["exact"] == p_ and q["history"]["run"] == run_, f"three boxes, the run that opens {a_}: {q['verdict']}")
q = qz({"rows": BOX, "claim": "b1 & b2"})
ok(q["verdict"] == "NO ONE RECORD: THE CLAIM JOINS RUNS" and q["probability"] is None
   and q["history"]["alone"] == {"b1": {"run": "A", "verdict": "true", "probability": "1"}, "b2": {"run": "B", "verdict": "true", "probability": "1"}}
   and q["history"]["together"]["verdict"] == "false" and q["history"]["together"]["probability"] == "0" and "is certain in its own run" in q["note"],
   f"surely in box 1 and surely in box 2, each in its own run; opened together, never in both: {q['history']['together']}")
q = qz({"rows": BOX, "claim": "b1 | b3"})
ok(q["history"]["alone"]["b3"]["probability"] == "1/5" and q["history"]["together"]["probability"] == "2/3" and "not every one" in q["note"], "a claim joining a certain and an uncertain run")
r = J.run({"rows": BOX, "claim": "post"})
ok(r["report"]["qz"]["verdict"] == "REFUSED" and "names no measurement that belongs to one" in r["report"]["qz"]["note"], "a claim that names no run: refused - its record differs from run to run")
q = qz({"rows": [srow("pre", "1 1 1", "verified"), tsrow("b1", "1 0 0", 1), tsrow("b2", "0 1 0", 1), tsrow("post", "1 1 -1", 2, "verified")], "claim": "b1"})
ok(q["probability"]["exact"] == "1/3", f"no runs named: both boxes are opened in the one experiment, and box 1 holds the particle a third of the time: {q['probability']}")
# the quantum pigeonhole (Aharonov et al. 2016): three particles, two boxes, pre |+++>, post |+i +i +i>; "pair ij in the same box"
def same_(i, j): return "; ".join(" ".join("1" if m == k_ else "0" for m in range(8)) for k_ in range(8) if ((k_ >> (2 - i)) & 1) == ((k_ >> (2 - j)) & 1))
PI_ = " ".join(("1:0", "0:1", "-1:0", "0:-1")[bin(k_).count("1") % 4] for k_ in range(8))
PGN = [srow("pre", "1 1 1 1 1 1 1 1", "verified"), rrow("s12", same_(0, 1), 1, "A"), rrow("s13", same_(0, 2), 1, "B"), rrow("s23", same_(1, 2), 1, "C"),
       tsrow("post", PI_, 2, "verified")]
q = qz({"rows": PGN, "claim": "s12"}); ok(q["verdict"] == "FALSE IN EVERY RECORD", "pigeonhole, one pair asked: never in the same box")
q = qz({"rows": PGN, "claim": "~s12 & ~s13 & ~s23"})
ok(q["verdict"] == "NO ONE RECORD: THE CLAIM JOINS RUNS" and all(x_["verdict"] == "false" for x_ in q["history"]["alone"].values())
   and q["history"]["together"]["verdict"] == "false",
   f"'no two pigeons share a box': certain pair by pair, each in its own run; asked together it is false in every record: {q['history']['together']}")
q = qz({"rows": [r_ if "run" not in r_ else {k_: v_ for k_, v_ in r_.items() if k_ != "run"} for r_ in PGN], "claim": "s12 | s13 | s23"})
ok(q["verdict"] == "TRUE IN EVERY RECORD", "all three pairs asked in one experiment: some pair shares a box, in every record")

# 28. COUNTS (2026-11-29, queue item S): the second mode - no exact value from counts, an interval at a stated confidence
import stats
for y_ in (1, Fr(3, 2), 2, 200, 2000, Fr(7, 3)):
    u_ = stats.ln_upper(y_); ok(0 <= float(u_) - math.log(float(y_)) < 1e-9, f"ln_upper({y_}) is above ln and within 1e-9: {float(u_)}")
ok(abs(float(stats.half_width(20000, Fr(1, 100))) - 0.0115090) < 1e-6 and stats.half_width(20000, Fr(1, 100)) ** 2 * 40000 >= stats.ln_upper(200) - Fr(1, 10 ** 9),
   "Hoeffding at 99% on 20000 runs: +-0.011509, rounded outward")
def stat_census(k):                                                  # the interval against the EXACT binomial tail: it must hold with the stated confidence
    rnd = random.Random(2026112928); worst = 0.0
    for _ in range(k):
        n_ = rnd.choice([20, 50, 200]); p_ = rnd.random(); dl = rnd.choice([Fr(1, 10), Fr(1, 20), Fr(1, 100)])
        e_ = float(stats.half_width(n_, dl)); out_ = 0.0
        for j in range(n_ + 1):
            if abs(j / n_ - p_) >= e_: out_ += math.comb(n_, j) * p_ ** j * (1 - p_) ** (n_ - j)
        worst = max(worst, out_ / float(dl))
    return worst
worst_ = stat_census(300)
ok(worst_ <= 1.0, f"the chance of falling outside the interval never exceeds the stated one (exact binomial tails): worst ratio {worst_:.3f}")
WIN = {"name": "win", "means": "the CHSH game is won", "status": "verified", "ground": "job-dc5ggtts", "counts": "16812/20000"}
def sq(doc): return qz(doc)
q = sq({"rows": [WIN], "claim": "win", "need": "0.75"})
ok(q["verdict"] == "EARNED AT 0.99" and q["statistics"]["rows"]["win"]["interval"] == ["0.829090962", "0.852109038"]
   and "no exact value" in q["statistics"]["exact"], f"the win rate is above 3/4 at 99%: {q['verdict']}, {q['statistics']['rows']}")
q = sq({"rows": [WIN], "claim": "win", "need": "0.8536"}); ok(q["verdict"] == "REFUTED AT 0.99", "the ideal 0.8536 is not reached by this device, at 99%")
q = sq({"rows": [dict(WIN, counts="19900/20000")], "claim": "win", "need": "1"}); ok(q["verdict"] == "OPEN AT 0.99", "certainty is never earned from counts")
q = sq({"rows": [dict(WIN, status="unverified", ground="")], "claim": "win", "need": "0.75"})
ok(q["verdict"] == "ON CREDIT AT 0.99" and "told" in q["statistics"]["on_credit"], "counts with no ground: on credit")
q = sq({"rows": [WIN], "claim": "win", "need": "0.83", "confidence": "95%"}); ok(q["verdict"] == "EARNED AT 95%", f"a lower confidence, a narrower interval: {q['verdict']}")
q = sq({"rows": [WIN, dict(WIN, name="win2", counts="16500/20000")], "claim": "win & win2", "need": "0.6"})
ok(q["verdict"] == "EARNED AT 0.99" and Fr(q["statistics"]["range"][0]) < Fr(q["statistics"]["rows"]["win2"]["interval"][0]),
   f"two counted rows: the kernel's degree of the conjunction, both intervals holding together: {q['statistics']['range']}")
for bad_, why in ((dict(WIN, counts="5/3"), "not 'k/n'"), (dict(WIN, counts="many"), "not 'k/n'"), (dict(WIN, degree="0.8"), "two sources")):
    r = J.run({"rows": [bad_], "claim": "win", "need": "0.75"}); ok(not r.get("ok") and why in r["issues"][0]["hint"], f"refused: {why}")
r = J.run({"rows": [WIN], "claim": "win", "need": "0.75", "confidence": "2"}); ok(not r.get("ok"), "a confidence outside (0, 1): refused")
q = sq({"rows": [dict(row("z0", "Z", "verified"), counts="19900/20000"), row("x", "X")], "claim": "x"})
ok(q["verdict"] == "OPEN" and q["probability"] is None or "exact" not in (q["probability"] or {}), "a counted row is not a settled answer: the lattice does not take it as certain")
q = sq({"rows": [row("z0", "Z", "verified"), row("x", "X")], "claim": "x"}); ok(q["probability"]["exact"] == "1/2", "... while a settled one is, as before")
# an inequality from counted experiments: Mermin on three qubits, synthetic counts and the device's shape
MR = [row("x1", "XII"), row("x2", "IXI"), row("x3", "IIX"), row("y1", "YII"), row("y2", "IYI"), row("y3", "IIY")] + ghz(3)
MF = "x1*x2*x3 - x1*y2*y3 - y1*x2*y3 - y1*y2*x3"
def counts_(even, odd_): return {"000": even, "011": even, "101": even, "110": even, "001": odd_, "010": odd_, "100": odd_, "111": odd_}
def mdata(e1, o1, e2, o2, proc=None, ground="job-1"):
    d_ = [{"measures": ["x1", "x2", "x3"], "counts": counts_(e1, o1)}, {"measures": ["x1", "y2", "y3"], "counts": counts_(o2, e2)},
          {"measures": ["y1", "x2", "y3"], "counts": counts_(o2, e2)}, {"measures": ["y1", "y2", "x3"], "counts": counts_(o2, e2)}]
    for e_ in d_:
        if ground: e_["ground"] = ground
        if proc: e_["procedure"] = proc
    return d_
f_ = fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": mdata(4850, 150, 4850, 150), "confidence": "0.99"})
dd = f_["data"]
ok(f_["quantum"]["value"] == "4" and dd["estimate"] == "3.760000000" and dd["verdict"] == "ABOVE THE CLASSICAL MAXIMUM AT 0.99"
   and Fr(dd["interval"][0]) > 2 and dd["against_exact"]["inside"] is False and dd["standing"] == "documented",
   f"Mermin from counts: 3.76, above 2 at 99%, and the exact 4 lies outside the interval - the device is not ideal: {dd['interval']}")
f_ = fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": mdata(40, 10, 40, 10), "confidence": "0.99"})
ok(f_["data"]["verdict"].startswith("NOT SHOWN AT 0.99"), f"too few runs: the same frequencies show nothing: {f_['data']['interval']}")
f_ = fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": mdata(5000, 0, 5000, 0, ground=None)})
ok(f_["data"]["against_exact"]["inside"] is True and f_["data"]["standing"].startswith("on credit") and f_["data"]["confidence"] == "0.99",
   "ideal counts agree with the exact value; no ground on the experiments: on credit; no confidence written: 0.99, said")
f_ = fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": mdata(4850, 150, 4850, 150)[:3]})
ok(f_["verdict"] == "REFUSED" and "y1*y2*x3" in f_["note"], "a term no experiment measures: refused")
f_ = fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": [{"measures": ["x1", "x2", "x3"], "counts": {"00": 5}}]})
ok(f_["verdict"] == "REFUSED" and "characters 0/1" in f_["note"], "a counted string of the wrong length: refused")
# the Peres-Mermin trap (MEASURED on ibm_fez 28.11): a product that is +-1 by algebra, read off one joint measurement, tests nothing
PMR = [row(f"m{r_}{c_}", [["XI", "IX", "XX"], ["IY", "YI", "YY"], ["XY", "YX", "ZZ"]][r_][c_]) for r_ in range(3) for c_ in range(3)]
PMF = " + ".join(f"m{r_}0*m{r_}1*m{r_}2" for r_ in range(3)) + " + m00*m10*m20 + m01*m11*m21 - m02*m12*m22"
def pm_data(proc):
    ctx = [[f"m{r_}{c_}" for c_ in range(3)] for r_ in range(3)] + [[f"m{r_}{c_}" for r_ in range(3)] for c_ in range(3)]
    return [dict({"measures": m_, "counts": ({"000": 250, "011": 250, "101": 250, "110": 250} if i_ < 5 else {"001": 250, "010": 250, "100": 250, "111": 250}),
                  "ground": "job-pm"}, **({"procedure": proc} if proc else {})) for i_, m_ in enumerate(ctx)]
f_ = fn({"rows": PMR, "claim": "m00 | ~m00", "functional": PMF, "data": pm_data(None)})
ok(f_["data"]["estimate"] == "6.000000000" and f_["data"]["verdict"].startswith("NOT SHOWN") and len(f_["data"]["tautology"]["terms"]) == 6,
   f"Peres-Mermin read off joint measurements: 6 by algebra, and the judge says it tests nothing: {f_['data']['verdict'][:60]}")
f_ = fn({"rows": PMR, "claim": "m00 | ~m00", "functional": PMF, "data": pm_data("sequential")})
ok(f_["data"]["verdict"] == "ABOVE THE CLASSICAL MAXIMUM AT 0.99" and "tautology" not in f_["data"], "the same counts from context-independent measurements do count")
print(f"  counts: Hoeffding's interval holds against exact binomial tails (worst ratio {worst_:.2f} of the stated chance); win rate, Mermin and the Peres-Mermin trap judged")

# 28e. THE SAME FUNCTIONAL FROM PUBLISHED ESTIMATES (2026-12-17; Logik2's entry of 12-09: value ± sigma, a covariance)
ET = ["x1*x2*x3", "x1*y2*y3", "y1*x2*y3", "y1*y2*x3"]
def edata(sig, rule="gaussian", cov=None, ground="record-1", v=("0.94", "-0.94", "-0.94", "-0.94")):
    d_ = {"estimates": [dict({"term": t_, "value": v_}, **({"sigma": sig} if sig else {}), **({"ground": ground} if ground else {}))
                        for t_, v_ in zip(ET, v)]}
    if rule: d_["rule"] = rule
    if cov: d_["covariance"] = cov
    return d_
def efn(d_, conf="0.99"): return fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": d_, "confidence": conf})
dd = efn(edata("0.02"))["data"]
ok(dd["estimate"] == "3.760000000" and dd["sigma"] == "0.080000000" and dd["verdict"] == "ABOVE THE CLASSICAL MAXIMUM AT 0.99"
   and dd["standing"] == "documented" and Fr(dd["interval"][0]) > Fr("3.51") and Fr(dd["sigmas"]) > Fr("3.03"),
   f"Mermin from estimates, no covariance: 3.76, sigma the worst case 4*0.02, {dd['sigmas']} sigmas at 99%: {dd['interval']}")
ok("JOINTLY normal" in dd["assumes"] and "normal" not in efn(edata("0.02", "chebyshev"))["data"]["assumes"],
   "the gaussian premise is said whole - jointly normal (Logik2, 2026-12-17) - and chebyshev says none")
ok(Fr(dd["sigmas"]) >= Fr("2.5759"), "the multiple is not below the normal table's 2.5758 for 99% (a bound on the quantile, never narrower)")
g_, c_ = efn(edata("0.05"))["data"], efn(edata("0.05", "chebyshev"))["data"]
ok(g_["verdict"].startswith("ABOVE") and c_["verdict"].startswith("NOT SHOWN AT 0.99") and Fr(c_["sigmas"]) >= 10,
   f"the rule is a premise that decides: the same numbers are above 2 as normal errors and show nothing without that premise: {c_['interval']}")
ind = [[("0.0004" if i_ == j_ else "0") for j_ in range(4)] for i_ in range(4)]
full = [[("0.0004" if (i_ == 0) == (j_ == 0) else "-0.0004") for j_ in range(4)] for i_ in range(4)]      # errors that all push F one way
di, df = efn(edata(None, cov=ind))["data"], efn(edata(None, cov=full))["data"]
near = lambda t_, x_: Fr(x_) <= Fr(t_) <= Fr(x_) + Fr(1, 10 ** 8)       # a root is rounded UP, so a hair above, never below
ok(near(di["sigma"], "0.04") and near(df["sigma"], "0.08"),
   f"a covariance is used: independent errors give 0.04, errors that push the sum one way give the worst case 0.08 ({di['sigma']}, {df['sigma']})")
anti = [[("0.0004" if (i_ == 0) == (j_ == 0) else "0.0004") for j_ in range(4)] for i_ in range(4)]
da = efn(edata(None, cov=anti))["data"]
ok(near(da["sigma"], "0.04"), f"... and errors that partly cancel in the sum give less: {da['sigma']}")
for bad_, why in ((edata("0.02", rule=None), "must say how an error is read"), (edata("0.02", cov=ind), "ONE authority"), (edata(None), "ONE authority"),
                  (edata("0"), "above 0"), (edata(0.02), "written as text"), (edata("0.02", v=("0.94", "-0.94", "-0.94", "x")), "not a number"),
                  (edata(None, cov=[r_[:] for r_ in ind[:3]]), "4 by 4"),
                  (edata(None, cov=[["0.0004", "0.0001", "0", "0"]] + ind[1:]), "not symmetric"),
                  (edata(None, cov=[["0.0004", "0.0005", "0", "0"], ["0.0005", "0.0004", "0", "0"]] + ind[2:]), "negative variance")):
    f_ = efn(bad_); ok(f_["verdict"] == "REFUSED" and why in f_["note"], f"estimates refused: {why}")
d3 = edata("0.02"); d3["estimates"] = d3["estimates"][:3]; f_ = efn(d3)
ok(f_["verdict"] == "REFUSED" and "y1*y2*x3" in f_["note"], "a term with no estimate: refused")
d2 = edata("0.02"); d2["estimates"].append(dict(d2["estimates"][0], term="x3*x2*x1")); f_ = efn(d2)
ok(f_["verdict"] == "REFUSED" and "estimated twice" in f_["note"], "one product estimated twice, in another order: refused")
ok(efn(edata("0.02", ground=None))["data"]["standing"].startswith("on credit"), "estimates that name no ground: on credit")
ok(efn(edata("0.2"))["data"]["verdict"].startswith("NOT SHOWN"), "wide errors: nothing is shown")
def pm_est(proc):
    ctx = [[f"m{r_}{c_}" for c_ in range(3)] for r_ in range(3)] + [[f"m{r_}{c_}" for r_ in range(3)] for c_ in range(3)]
    return {"rule": "gaussian", "ground": "record-pm",
            "estimates": [dict({"term": "*".join(m_), "value": "1" if i_ < 5 else "-1", "sigma": "0.01"}, **({"procedure": proc} if proc else {}))
                          for i_, m_ in enumerate(ctx)]}
f_ = fn({"rows": PMR, "claim": "m00 | ~m00", "functional": PMF, "data": pm_est(None)})
ok(f_["data"]["verdict"].startswith("NOT SHOWN") and len(f_["data"]["tautology"]["terms"]) == 6, "the Peres-Mermin trap holds for estimates too: an average of a tautology tests nothing")
f_ = fn({"rows": PMR, "claim": "m00 | ~m00", "functional": PMF, "data": pm_est("sequential")})
ok(f_["data"]["verdict"] == "ABOVE THE CLASSICAL MAXIMUM AT 0.99" and "tautology" not in f_["data"] and f_["data"]["standing"] == "documented",
   "... and from context-independent measurements they count; one ground for the whole data is read")
ok(fn({"rows": MR, "claim": "x1 | ~x1", "functional": MF, "data": mdata(4850, 150, 4850, 150)})["data"]["rule"].startswith("Hoeffding"), "counts are read as before")
functional.MUTANT_ESTIMATES_INDEPENDENT = True
try: got_ = efn(edata("0.02"))["data"]["sigma"]
finally: functional.MUTANT_ESTIMATES_INDEPENDENT = False
ok(near(got_, "0.04"), f"sabotage (independence taken in silence): the sigma halves to {got_} - the first check of this section would fail")
print("  estimates: value ± sigma under a declared rule (gaussian, chebyshev), with a covariance or the worst case without one; refusals and the tautology trap")

# 28f. RECONSTRUCTED, NOT MEASURED; AND ENTANGLEMENT FROM PUBLISHED COEFFICIENTS (2026-12-17; Logik2's entry of 12-09)
d_ = edata("0.02"); d_["obtained"] = "reconstructed"; d_["through"] = "decay angles measure the spin"
dd = efn(d_)["data"]
ok(dd["verdict"].startswith("ABOVE") and "CONDITIONAL" in dd["standing"] and dd["reconstructed_through"] == ["decay angles measure the spin"],
   "a reconstructed outcome: the number is judged as before, and the standing says the verdict is conditional on the premise")
ok("CONDITIONAL" not in efn(edata("0.02"))["data"]["standing"], "... and a measured one carries no such condition")
d_ = edata("0.02"); d_["obtained"] = "reconstructed"; f_ = efn(d_)
ok(f_["verdict"] == "REFUSED" and "through" in f_["note"], "reconstructed with no premise named: refused")
d_ = edata("0.02"); d_["obtained"] = "guessed"; ok(efn(d_)["verdict"] == "REFUSED", "`obtained` is measured or reconstructed, nothing else")
import entangle
def ent(vals, sig="0.001", **kw):
    e_ = {"estimates": [{"term": t_, "value": v_, "sigma": sig, "ground": "rec"} for t_, v_ in vals.items()], "rule": "gaussian"}; e_.update(kw)
    return qz({"rows": [row("z1", "ZI"), row("z2", "IZ")], "claim": "z1 | ~z1", "entanglement": e_})["entanglement"]
wern = lambda p_: {"XX": str(-Fr(p_)), "YY": str(-Fr(p_)), "ZZ": str(-Fr(p_))}                 # the Werner state: entangled exactly above 1/3
PHI, SING = [1, 0, 0, 1], [0, 1, -1, 0]            # the vectors named BEFORE the data: for the singlet family, for (|00> + |11>)
ok(ent(wern("0.34"), witness=PHI)["verdict"] == "ENTANGLED AT 0.99" and ent(wern("0.33"), witness=PHI)["verdict"].startswith("NOT SHOWN"),
   "the Werner state, the vector named beforehand: entangled at p = 0.34, not shown at 0.33 - the known threshold 1/3, from three coefficients")
# THE LEVEL IS EARNED ONLY BY A NAMED VECTOR (2026-12-20): the same state with no `witness` - the search finds the vector from the same estimates
e_ = ent(wern("0.34"))
ok(e_["verdict"].startswith("NOT SHOWN AT 0.99") and "earns no level" in e_["verdict"] and e_["found_from_data"]["vector"] == ["1", "0", "0", "1"]
   and Fr(e_["interval"][1]) < 0 and not e_["verdict"].startswith("ENTANGLED"),
   f"no vector named: what the search found is shown with its interval, and NO level is given for it: {e_['verdict'][:70]}")
ok("found_from_data" not in ent(wern("0.34"), witness=PHI) and "found_from_data" not in ent(wern("0.33")),
   "a named vector, or nothing found below 0: no such note")
import random as _rn
_r = _rn.Random(20261220); _T = {"ZI": 1.0, "IZ": 1.0, "ZZ": 1.0}; _L = [a_ + b_ for a_ in "IXYZ" for b_ in "IXYZ" if a_ + b_ != "II"]
_cov = [[("0.0025" if i_ == j_ else "0") for j_ in range(15)] for i_ in range(15)]; _false = _found = 0
for _ in range(60):
    _e = {"estimates": [{"term": p_, "value": "%.5f" % (_T.get(p_, 0.0) + _r.gauss(0, 0.05)), "ground": "sim"} for p_ in _L], "rule": "gaussian", "covariance": _cov}
    _v = entangle.layer(_e, "0.99"); _false += _v["verdict"].startswith("ENTANGLED"); _found += "found_from_data" in _v
ok(_false == 0 and _found >= 1,
   f"PLANTED a separable state (|00><00|) with noise 0.05, sixty draws, no vector named: never ENTANGLED AT 0.99; the search went below 0 in {_found} of them and each is said to hold no level")
e_ = ent(wern("0.9"), sig="0.03", witness=PHI)
ok(e_["estimate"] == "-0.850000000" and Fr(e_["interval"][1]) < 0 and e_["witness"]["weights"] == {"II": "1/2", "XX": "1/2", "YY": "1/2", "ZZ": "1/2"},
   f"the witness is linear with exact weights: F = (1 + XX + YY + ZZ)/2 = -0.85: {e_['interval']}")
ok(ent(wern("0.4"), sig="0.05")["verdict"].startswith("NOT SHOWN") and "not a verdict of separability" in ent(wern("0.4"), sig="0.05")["verdict"],
   "the same state with wide errors: not shown, and that is said not to mean separable")
ok(ent({"XX": "0.9", "YY": "-0.9", "ZZ": "0.9"}, sig="0.03", witness=SING)["verdict"].startswith("ENTANGLED")
   and ent({"XX": "0.9", "YY": "-0.9", "ZZ": "0.9"}, sig="0.03")["found_from_data"]["by"].startswith("singlet"), "another Bell state is shown by another vector (and the search finds that one)")
ALL15 = {a_ + b_: "0" for a_ in "IXYZ" for b_ in "IXYZ" if a_ + b_ != "II"}
ok(ent(dict(ALL15, ZI="1", IZ="1", ZZ="1"))["verdict"].startswith("NOT SHOWN"), "a product state |00>, all fifteen coefficients: not shown")
# a state no Bell vector shows: the singlet turned on the first qubit by a rational rotation about z (cos, sin = 3/5, 4/5)
rot = dict(ALL15, ZZ="-1", XX="-3/5", XY="-4/5", YX="4/5", YY="-3/5")
e_ = ent({k_: str(Fr(v_) * Fr(1, 2)) for k_, v_ in rot.items()}, sig="0.005")
ok(e_["verdict"].startswith("NOT SHOWN") and e_["found_from_data"]["by"].startswith("the lowest eigenvector"),
   f"a rotated singlet at half weight (entangled; four Bell vectors give at best 0.1): found by the searched vector, with no level: {e_['interval']}")
_named = ent({k_: str(Fr(v_) * Fr(1, 2)) for k_, v_ in rot.items()}, sig="0.005", witness=e_["found_from_data"]["witness"])
ok(_named["verdict"] == "ENTANGLED AT 0.99" and _named["interval"] == e_["interval"],
   "the found vector, NAMED in a document: the same interval, and now the level (it is the document that answers for when it was chosen)")
ok("not_said" in e_ and "Bell" in e_["not_said"], "what is not said travels with the verdict")
# the search is not trusted, the inequality is: on separable states F >= 0 for EVERY vector - random rational product states and mixtures
rnd_ = random.Random(1712); worst_f = None
def bloch():
    while True:
        n_ = [Fr(rnd_.randint(-9, 9), 10) for _ in range(3)]
        if sum(x_ * x_ for x_ in n_) <= 1: return n_
for _ in range(300):
    parts = [(bloch(), bloch()) for _ in range(rnd_.randint(1, 3))]; wt = Fr(1, len(parts))
    c_ = {"II": Fr(1)}
    for i_, a_ in enumerate("XYZ"):
        c_[a_ + "I"] = sum(wt * p_[0][i_] for p_ in parts); c_["I" + a_] = sum(wt * p_[1][i_] for p_ in parts)
        for j_, b_ in enumerate("XYZ"): c_[a_ + b_] = sum(wt * p_[0][i_] * p_[1][j_] for p_ in parts)
    v_ = [(Fr(rnd_.randint(-5, 5)), Fr(rnd_.randint(-5, 5))) for _ in range(4)]
    if all(x_ == (0, 0) for x_ in v_): continue
    w_ = entangle.weights(v_); f_val = sum(w_[p_] * c_[p_] for p_ in entangle.LABELS)
    worst_f = f_val if worst_f is None else min(worst_f, f_val)
ok(worst_f >= 0, f"300 random separable states against random vectors: the witness is never below 0, exactly (lowest {float(worst_f):.4f})")
for bad_, why in (({"estimates": [{"term": "XQ", "value": "0", "sigma": "0.1"}], "rule": "gaussian"}, "Pauli product"),
                  ({"estimates": [{"term": "XX", "value": "0", "sigma": "0.1"}], "rule": "gaussian"}, "needs"),
                  ({"estimates": [{"term": t_, "value": "-0.9", "sigma": "0.01"} for t_ in ("XX", "YY", "ZZ")]}, "must say how an error is read"),
                  ({"estimates": [{"term": t_, "value": "-0.9", "sigma": "0.01"} for t_ in ("XX", "YY", "ZZ")], "rule": "gaussian", "witness": [0, 0, 0, 0]}, "zero vector")):
    r_ = qz({"rows": [row("z1", "ZI")], "claim": "z1 | ~z1", "entanglement": bad_})["entanglement"]
    ok(r_["verdict"] == "REFUSED" and why in r_["note"], f"entanglement refused: {why}")
e_ = ent(wern("0.9"), sig="0.03", witness=[0, 1, 1, 0])
ok(e_["verdict"].startswith("NOT SHOWN") and e_["witness"]["found"] == "the document's vector", "a vector named by the document is used as it is - a poor one shows nothing, and proves nothing false")
e_ = ent(wern("0.9"), sig="0.03", obtained="reconstructed", through="decay angles measure the spin", witness=PHI)
ok(e_["verdict"].startswith("ENTANGLED") and "CONDITIONAL" in e_["standing"], "entanglement from reconstructed outcomes: conditional on the premise, said in the standing")
entangle.MUTANT_NO_TRANSPOSE = True
try: got_ = ent(wern("0.9"), sig="0.03", witness=PHI)["verdict"]
finally: entangle.MUTANT_NO_TRANSPOSE = False
ok(got_.startswith("NOT SHOWN") and "earns no level" not in got_ and ent(wern("0.9"), sig="0.03", witness=PHI)["verdict"].startswith("ENTANGLED"), "sabotage (the partial transpose forgotten): no state is ever shown entangled - the Werner check would fail")
print("  entanglement: a linear witness from the partial transpose, exact weights, the estimates' interval; Werner threshold, a searched vector, 300 separable states")

# 28g. COUNTS ON CLAIMS ABOUT A RECORD (2026-12-17; Logik2's entry of 12-02: survey order effects)
def hrow(name, sub, at=None, status="unverified"):
    r_ = {"name": name, "means": name, "subspace": sub, "status": status}
    if at is not None: r_["at"] = at
    if status == "verified": r_["ground"] = "prepared"
    return r_
HAB = [hrow("st", "1 2 0", status="verified"), hrow("a", "1 0 0", 1), hrow("b", "1 1 0", 2)]          # a asked first: P(a & ~b) = 1/10
HBA = [hrow("st", "1 2 0", status="verified"), hrow("b", "1 1 0", 1), hrow("a", "1 0 0", 2)]          # b asked first: P(a & ~b) = 1/20
def hq(rows_, hc, **kw): return qz(dict({"rows": rows_, "claim": "a", "history_counts": hc}, **kw))
def hc_(claim_, counts_, ground="survey-1"): return dict({"claim": claim_, "counts": counts_}, **({"ground": ground} if ground else {}))
q = hq(HAB, [hc_("a & ~b", "100/1000"), hc_("a & b", "105/1000")]); h_ = q["history_counts"]
ok(h_["verdict"] == "AGREES AT 0.99" and [c_["exact"] for c_ in h_["claims"]] == ["1/10", "1/10"] and h_["standing"] == "documented"
   and q["verdict"] == "OPEN (probability 1/5)",
   f"two counted record claims agree with their sequential probabilities; the document's own verdict is untouched: {h_['claims'][0]['interval']}")
h_ = hq(HAB, [hc_("a & ~b", "300/1000")])["history_counts"]
ok(h_["verdict"] == "CONFLICT AT 0.99" and h_["claims"][0]["inside"] is False and "order of the measurements" in h_["note"],
   "counts that exclude the sequential probability: CONFLICT AT 0.99, and the judge does not say which part is wrong")
ab, ba = hq(HAB, [hc_("a & ~b", "2000/20000")])["history_counts"], hq(HBA, [hc_("a & ~b", "2000/20000")])["history_counts"]
ok(ab["verdict"].startswith("AGREES") and ba["verdict"].startswith("CONFLICT") and ba["claims"][0]["exact"] == "1/20",
   "THE ORDER IS PART OF THE CLAIM: the same counts agree with 'a, then b' (1/10) and contradict 'b, then a' (1/20)")
HW = [hrow("st", "1 2 0; 0 0 1", status="verified"), hrow("a", "1 0 0", 1), hrow("b", "1 1 1", 2)]   # a wider knowledge: a range, not a number
w1, w2 = hq(HW, [hc_("a & ~b", "100/1000")])["history_counts"], hq(HW, [hc_("a & ~b", "500/1000")])["history_counts"]
ok(w1["verdict"] == "NOT CONTRADICTED AT 0.99" and w1["claims"][0]["inside"] is None and "within" in w1["claims"][0],
   f"on a wider knowledge the probability is a range: counts that meet it contradict nothing and confirm nothing: {w1['claims'][0]['within']}")
ok(w2["verdict"] == "CONFLICT AT 0.99", "... and counts that no state of the knowledge can give are a conflict")
two = [hc_("a & ~b", "153/1000"), hc_("a & b", "100/1000")]
ok(hq(HAB, two)["history_counts"]["verdict"].startswith("AGREES"), "two claims share the confidence (union bound): 153/1000 against 1/10 is inside the wider interval")
J.MUTANT_HISTORY_NO_UNION = True
try: got_ = hq(HAB, two)["history_counts"]["verdict"]
finally: J.MUTANT_HISTORY_NO_UNION = False
ok(got_.startswith("CONFLICT"), "sabotage (no union bound): the same counts become a false conflict - the check above would fail")
ok(hq(HAB, [hc_("a & ~b", "100/1000", ground=None)])["history_counts"]["standing"].startswith("on credit"), "a counted claim with no ground: on credit")
ok(hq(HAB, [hc_("a & ~b", "100/1000")], confidence="0.5")["history_counts"]["confidence"] == "0.5", "the document's confidence is used")
for bad_, why in (([hc_("a & ~b", "5/3")], "not 'k/n'"), ([hc_("a & ~b", "many")], "not 'k/n'"), ([hc_("st", "3/10")], "not a claim about a record"),
                  ([], "1 to 32"), ([{"counts": "1/2"}], "a counted claim is"), ([hc_("a & (", "1/2")], "refused by the judge")):
    h_ = hq(HAB, bad_)["history_counts"]; ok(h_["verdict"] == "REFUSED" and why in h_["note"], f"history counts refused: {why}")
ok("history_counts" not in qz({"rows": HAB, "claim": "a"}), "no counted claims: no layer")
print("  history counts: counted record claims against sequential probabilities; the order decides; ranges, union bound, refusals")
print("  evolution: later questions pulled back through the steps (last step first), against numpy; the boundary, the order, refusals; the older writers refuse (the certificate is qz_ecert)")
print("  mixture: an ensemble judged per component; the support decides the lattice verdict, the weights the probability; three decompositions, numpy, refusals")

# 29. AGENTS (2026-11-29, queue item A): Frauchiger and Renner's protocol as four runs of one document
# the two labs after the preparation: coin (heads 0, tails 1) and spin (down 0, up 1), (|h,down> + |t,down> + |t,up>)/sqrt 3
def mrow(name, obs_, at, runs_): return dict(trow(name, obs_, at), run=runs_)
FR = [srow("psi", "1 0 1 1", "verified"), mrow("tails", "-ZI", 1, "B C"), mrow("up", "-IZ", 2, "A B"),
      mrow("okb", "-XI", 3, "A D"), mrow("ok", "-IX", 4, "C D")]
for claim_, run_ in (("okb -> up", "A"), ("up -> tails", "B"), ("tails -> ~ok", "C")):
    q = qz({"rows": FR, "claim": claim_})
    ok(q["verdict"] == "TRUE IN EVERY RECORD" and q["history"]["run"] == run_, f"Frauchiger-Renner, '{claim_}': certain in run {run_}: {q['verdict']}")
q = qz({"rows": FR, "claim": "okb & ok"})
ok(q["probability"]["exact"] == "1/12" and q["history"]["run"] == "D", f"... and yet both outer agents see 'ok' one time in twelve: {q['probability']}")
q = qz({"rows": FR, "claim": "((okb -> up) & (up -> tails) & (tails -> ~ok)) -> (okb -> ~ok)"})
ok(q["kernel"] == "EARNED IF STABLE" and q["verdict"] == "NO ONE RECORD: THE CLAIM JOINS RUNS"
   and [(p_["run"], p_["verdict"], p_.get("probability")) for p_ in q["history"]["parts"]] ==
       [("A", "true", "1"), ("B", "true", "1"), ("C", "true", "1"), ("D", "undetermined", "11/12")]
   and q["history"]["together"]["verdict"] == "true",
   f"the chain: a classical tautology, each premise certain in its own run, the conclusion 11/12 in its run: {q['history']['parts']}")
r = J.run({"rows": FR[:3] + [mrow("okb", "-XI", 3, "A B")], "claim": "up -> okb"})
ok(r["report"]["qz"]["verdict"] == "REFUSED" and "say which run" in r["report"]["qz"]["note"], "measurements made in two runs alike: the claim must say which run")

# 28h. EVOLUTION BETWEEN MOMENTS (2026-12-17; the shape agreed with Logic2): the judge pulls the later questions back itself
EH = "1/2r2 1/2r2; 1/2r2 -1/2r2"; ES = "1 0; 0 0:1"                 # Hadamard; the phase gate diag(1, i): they do not commute
def estep(after, u, ground="the optical table"): return dict({"after": after, "unitary": u}, **({"ground": ground} if ground else {}))
def edoc(ev, rows_, claim): return dict({"rows": rows_, "claim": claim}, **({"evolution": ev} if ev is not None else {}))
E0 = [hrow("st", "1 0", status="verified"), hrow("a", "1 0", 1), hrow("b", "1 0", 2)]
q = qz(edoc([estep(1, EH)], E0, "b"))
ok(q["verdict"] == "OPEN (probability 1/2)" and q["history"]["evolution"]["pulled_back"] == {"b": ["1"]} and q["standing"].startswith("on credit: the observables"),
   f"a splitter after moment 1: the later question is read pulled back, 1/2: {q['verdict']} {q['history'].get('evolution')}")
ok(qz(edoc(None, E0, "b"))["verdict"] == "TRUE IN EVERY RECORD", "the same rows with no evolution: certain")
ok(qz(edoc([estep(1, EH)], E0, "b"))["probability"] == qz(edoc(None, E0[:2] + [hrow("b", "1 1", 2)], "b"))["probability"],
   "the judge's pull-back equals the one written by hand (H†|0> = (1,1)/sqrt2)")
# the boundary: a question asked AT the moment `after` is asked BEFORE the step
q = qz(edoc([estep(2, EH)], E0, "b"))
ok(q["verdict"] == "TRUE IN EVERY RECORD" and q["history"]["evolution"]["pulled_back"] == {}, f"a question at the moment `after` is not pulled back: {q['verdict']}")
q = qz(edoc([estep("3/2", EH)], E0, "b"))
ok(q["verdict"] == "OPEN (probability 1/2)", "a step at a moment written 3/2, between the questions, is read")
ok(qz(edoc([estep(1, EH), estep("3/2", EH)], E0, "b"))["verdict"] == "TRUE IN EVERY RECORD", "two splitters in a row are no splitter (H·H = 1)")
# THE ORDER OF THE STEPS (Logic2's catch): U1 = H after 1, U2 = S after 2; the question X+ = (1,1) at 3 is read as
# H†S†(1,1) = (1, i) up to a factor: from |0> the probability is 1/2. Undone in the wrong order it is S†H†(1,1) = |0>: certain.
EO = [hrow("st", "1 0", status="verified"), hrow("a", "1 0", 1), hrow("c", "1 1", 3)]
q = qz(edoc([estep(1, EH), estep(2, ES)], EO, "c"))
ok(q["verdict"] == "OPEN (probability 1/2)" and q["history"]["evolution"]["pulled_back"] == {"c": ["1", "2"]}, f"two steps: undone last step first: {q['verdict']}")
ok(q["probability"] == qz(edoc(None, EO[:2] + [hrow("c", "1 0:1", 3)], "c"))["probability"], "and equal to the hand-written (1, i)")
ok(qz(edoc([estep(2, ES), estep(1, EH)], EO, "c"))["verdict"] == "OPEN (probability 1/2)", "the order in the LIST does not matter: the moments decide")
ok(qz(edoc([estep(1, ES), estep(2, EH)], EO, "c"))["verdict"] == "TRUE IN EVERY RECORD", "the steps exchanged in TIME: another experiment, another answer")
J.MUTANT_EVOLUTION_ORDER = True
try: ok(qz(edoc([estep(1, EH), estep(2, ES)], EO, "c"))["verdict"] == "TRUE IN EVERY RECORD", "SABOTAGE (steps undone first step first): caught by the order test")
finally: J.MUTANT_EVOLUTION_ORDER = False
# WHICH SIDE (Logic2's catch, 2026-12-17): H, the phase gate and a permutation are symmetric or diagonal - on them U† and
# conj(U) pull back alike. A rotation with cosine 3/5 and sine 4/5 is not symmetric: the matrix "3/5 4/5; -4/5 3/5" takes
# |0> to its first COLUMN (3, -4)/5. Asked after it: "is it (3, -4)?" - certain; "is it (3, 4)?" - 49/625; "is it |0>?" - 9/25.
ER = "3/5 4/5; -4/5 3/5"
ERW = [("3 -4", "TRUE IN EVERY RECORD"), ("3 4", "OPEN (probability 49/625)"), ("1 0", "OPEN (probability 9/25)"), ("4 3", "FALSE IN EVERY RECORD")]
for sub_, want_ in ERW:
    q = qz(edoc([estep(1, ER)], [hrow("st", "1 0", status="verified"), hrow("c", sub_, 2)], "c"))
    ok(q["verdict"] == want_, f"a rotation that is not symmetric, the question {sub_!r} after it: {q['verdict']} (expected {want_})")
J.MUTANT_EVOLUTION_TRANSPOSE = True
try:
    got_ = [qz(edoc([estep(1, ER)], [hrow("st", "1 0", status="verified"), hrow("c", sub_, 2)], "c"))["verdict"] for sub_, _ in ERW]
    ok(got_[0] != ERW[0][1] and got_[1] == "TRUE IN EVERY RECORD" and got_[2] == ERW[2][1],
       f"SABOTAGE (conj(U) in place of U†): caught by the rotation, and NOT by the question |0> (the symmetric part): {got_}")
    ok(qz(edoc([estep(1, EH)], E0, "b"))["verdict"] == "OPEN (probability 1/2)" and qz(edoc([estep(1, EH), estep(2, ES)], EO, "c"))["verdict"] == "OPEN (probability 1/2)",
       "the same sabotage is INVISIBLE on the splitter and the phase gate - which is why the rotation is in the suite")
finally: J.MUTANT_EVOLUTION_TRANSPOSE = False
# Pauli questions are pulled back too: z, a splitter, then x - the x repeats the z (H†XH = Z)
q = qz({"rows": [trow("z1", "Z", 1), trow("x2", "X", 2)], "claim": "x2 = z1", "evolution": [estep(1, EH)]})
ok(q["verdict"] == "TRUE IN EVERY RECORD", f"z, H, x: the second answer repeats the first: {q['verdict']}")
ok(qz({"rows": [trow("z1", "Z", 1), trow("x2", "X", 2)], "claim": "x2 = z1"})["verdict"] == "OPEN (probability 1/2)", "without the step it is a coin")
# the ground of a step: without it the verdict is on credit, and says so
E1 = [dict(r_, observable_ground="the-setup") for r_ in E0]
ok(qz(edoc([estep(1, EH)], E1, "b"))["standing"] == "grounded", "every declaration grounded, the step too: grounded")
q = qz(edoc([estep(1, EH, None)], E1, "b"))
ok(q["standing"] == "on credit: the evolution after the moment(s) ['1'] is declared, not grounded" and q["history"]["evolution"]["not_grounded"] == ["1"],
   f"a step with no ground is on credit: {q['standing']}")
# refusals by form - none raises
for ev_, word in (([estep(1, "1 1; 0 1")], "not unitary"), ([estep(1, "1 0 0; 0 1 0; 0 0 1")], "size 3 in a space of dimension 2"),
                  ([estep(1, "1 0")], "not square"), ([estep(1, EH), estep(1, ES)], "same moment"), ([estep("soon", EH)], "not a moment"),
                  ([{"after": 1}], "no `unitary`"), ([], "a list of 1 to 8"), ("H", "a list of 1 to 8"), ([estep(1, "1 x; 0 1")], "not a number"),
                  ([estep(1, "2 0; 0 2")], "not unitary"), ([estep(1, "1/2r2 1/2r2; 1/2r2 1/2r2")], "not unitary")):
    q = qz(edoc(ev_, E0, "b"))
    ok(q["verdict"] == "REFUSED" and word in q["note"], f"evolution refused ({word}): {q.get('note')}")
q = qz(edoc([estep(1, EH)], [hrow("st", "1 0", status="verified"), hrow("b", "1 0")], "b"))
ok(q["verdict"] == "REFUSED" and "no row has a moment" in q["note"], f"evolution with no moments is refused: {q.get('note')}")
# INDEPENDENT RECOMPUTATION (numpy, the Schroedinger picture: the STATE goes through the steps, the questions stay as
# written): P(a yes at 1, b yes at 3) with a step before a, one between and - for the boundary - one after b
import numpy as _np, random as _rnd
_rnd.seed(1217)
EU = {"H": (EH, _np.array([[1, 1], [1, -1]]) / _np.sqrt(2)), "S": (ES, _np.array([[1, 0], [0, 1j]])), "X": ("0 1; 1 0", _np.array([[0, 1], [1, 0]])),
      "R": ("3/5 4/5; -4/5 3/5", _np.array([[.6, .8], [-.8, .6]])), "Y": ("0 0:-1; 0:1 0", _np.array([[0, -1j], [1j, 0]])),
      "T": ("1/2r3 0:-1/2; 0:-1/2 1/2r3", _np.array([[_np.sqrt(3) / 2, -.5j], [-.5j, _np.sqrt(3) / 2]]))}
EV = {"1 0": [1, 0], "0 1": [0, 1], "1 1": [1, 1], "1 0:1": [1, 1j], "3 4": [3, 4], "1 -1": [1, -1], "2 0:1": [2, 1j]}
def _proj(v): v = _np.array(v, dtype=complex); v = v / _np.linalg.norm(v); return _np.outer(v, v.conj())
worst = 0.0; seen = set()
for _ in range(120):
    k0, k1, k2 = (_rnd.choice(sorted(EU)) for _ in range(3)); s0, sa, sb = (_rnd.choice(sorted(EV)) for _ in range(3))
    q = qz(edoc([estep("1/2", EU[k0][0]), estep(2, EU[k1][0]), estep(3, EU[k2][0])],
                [hrow("st", s0, status="verified"), hrow("a", sa, 1), hrow("b", sb, 3)], "a & b"))
    psi = _np.array(EV[s0], dtype=complex); psi = psi / _np.linalg.norm(psi)
    want = float(_np.linalg.norm(_proj(EV[sb]) @ EU[k1][1] @ _proj(EV[sa]) @ EU[k0][1] @ psi) ** 2)
    ex = q["probability"]["exact"] if q["probability"] else {"TRUE IN EVERY RECORD": "1", "FALSE IN EVERY RECORD": "0"}[q["verdict"]]
    x_ = J.number(ex); got = float(x_) if isinstance(x_, Fr) else float(sum(x_.approx(12)) / 2)
    worst = max(worst, abs(got - want)); seen.add((k0, k1))
    ok(abs(got - want) < 1e-9, f"evolution against numpy: {k0} {k1} {k2} | {s0} | {sa} | {sb}: judge {ex} ({got}), numpy {want}")
ok(len(seen) >= 25, f"the random documents covered {len(seen)} pairs of steps")
# the functional layer reads the same steps: Leggett-Garg written naturally (the SAME question three times, a rotation
# by the Bloch angle pi/3 between) is the hand-pulled-back calibration J1: K3 = 3/2 against the macrorealist 1
ET = EU["T"][0]
LGN = [hrow("q1", "1 0", 1), hrow("q2", "1 0", 2), hrow("q3", "1 0", 3)]
f_ = qz({"rows": LGN, "claim": "q1 | ~q1", "functional": "q1*q2 + q2*q3 - q1*q3", "evolution": [estep(1, ET), estep(2, ET)]})["functional"]
ok((f_["classical"]["max"], f_["quantum"].get("value"), f_["verdict"]) == ("1", "3/2", "ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE")
   and f_["evolution"]["pulled_back"] == {"q2": ["1"], "q3": ["1", "2"]}, f"Leggett-Garg with the evolution in the document: {f_['quantum']} {f_['verdict']}")
f_ = qz({"rows": LGN, "claim": "q1 | ~q1", "functional": "q1*q2 + q2*q3 - q1*q3"})["functional"]
ok(f_["quantum"].get("value") != "3/2", f"the same rows with no evolution give no violation: {f_['quantum']} {f_['verdict']}")
f_ = qz({"rows": LGN, "claim": "q1 | ~q1", "functional": "q1*q2 + q2*q3 - q1*q3", "evolution": [estep(1, "1 1; 0 1")]})["functional"]
ok(f_["verdict"] == "REFUSED" and "not unitary" in f_["note"], "a functional over a non-unitary step is refused")
# an absorber is one more level and a unitary on it (the bomb tester, calib/bomb_ev.py): basis (u, l, absorbed), the
# live bomb exchanges u and absorbed after moment 1; the dark port and "it exploded" are written as they are AT the detectors
EB = [estep(1, "0 0 1; 0 1 0; 1 0 0", "a-live-bomb")]
BP = hrow("pre", "1 1 0", status="verified")
ok(qz(edoc(EB, [BP, hrow("D", "1 -1 0", 2)], "D"))["verdict"] == "OPEN (probability 1/4)", "the bomb: the dark port clicks in 1/4")
ok(qz(edoc(EB, [BP, hrow("boom", "0 0 1", 2)], "boom"))["verdict"] == "OPEN (probability 1/2)", "the bomb: it explodes in 1/2")
ok(qz(edoc(EB, [BP, hrow("low", "0 1 0", 1), hrow("D", "1 -1 0", 2, "verified")], "low"))["verdict"] == "TRUE IN EVERY RECORD", "the bomb: D clicked, so the other arm - certain")
ok(qz(edoc(None, [BP, hrow("D", "1 -1 0", 2)], "D"))["verdict"] == "FALSE IN EVERY RECORD", "no bomb: the dark port never clicks")
# counts on claims about a record see the steps too
q = qz(dict(edoc([estep(1, EH)], E0, "b"), history_counts=[{"claim": "a & b", "counts": "5010/10000", "ground": "log"}], confidence="0.99"))
ok(q["history_counts"]["verdict"] == "AGREES AT 0.99" and q["history_counts"]["claims"][0]["exact"] == "1/2", f"history counts with a step: {q['history_counts']}")
# the other certificate writers refuse such a document aloud (its certificate is qz_ecert: rational steps, not beside a mixture)
import qz_cert as _C, qz_fcert as _F, qz_hcert as _Hc, qz_scert as _Sc
for name_, fn in (("qz_cert.read", _C.read), ("qz_fcert.build", _F.build), ("qz_hcert.build", _Hc.build), ("qz_scert.build", _Sc.build)):
    try: fn(edoc([estep(1, EH)], E0, "b")); got_ = "no refusal"
    except Exception as e: got_ = f"{type(e).__name__}: {e}"
    ok(got_.startswith("Refused") and "evolution" in got_, f"{name_} refuses a document with evolution: {got_[:90]}")

# 28i. A MIXED STATE AS AN ENSEMBLE (2026-12-17; the shape agreed with Logic2): judged once per component, put together
def mdoc(rows_, claim, mix, ground="the-source", **kw):
    return dict({"rows": rows_, "claim": claim, "state": dict({"mixture": [{"weight": w_, "vector": v_} for w_, v_ in mix]}, **({"ground": ground} if ground else {}))}, **kw)
MZ = [("1/2", "1 0"), ("1/2", "0 1")]; MX = [("1/2", "1 1"), ("1/2", "1 -1")]; MY = [("1/2", "1 0:1"), ("1/2", "1 0:-1")]
GZ = dict(hrow("z", "1 0"), observable_ground="the-setup")
q = qz(mdoc([GZ], "z", MZ))
ok(q["verdict"] == "OPEN (probability 1/2)" and q["lattice"]["verdict"] == "undetermined" and q["lattice"]["knowledge_dimension"] == 2
   and q["standing"] == "grounded" and [c_["verdict"] for c_ in q["mixture"]["components"]] == ["true", "false"],
   f"the maximally mixed qubit: z is open, 1/2: {q['verdict']} {q['mixture']['components']}")
# ONE state, three ways of writing it: the verdict and the probability are the state's, not the decomposition's
for cl in ("z", "~z", "z | ~z", "z & ~z"):
    a_, b_, c_ = (qz(mdoc([GZ], cl, m_)) for m_ in (MZ, MX, MY))
    ok((a_["verdict"], a_["probability"], a_["lattice"]["verdict"]) == (b_["verdict"], b_["probability"], b_["lattice"]["verdict"])
       == (c_["verdict"], c_["probability"], c_["lattice"]["verdict"]), f"the same state written three ways gives one answer for {cl!r}: {a_['verdict']} / {b_['verdict']} / {c_['verdict']}")
# the weights move the probability and nothing else
q = qz(mdoc([GZ], "z", [("1/3", "1 0"), ("2/3", "1 1")]))
ok(q["verdict"] == "OPEN (probability 2/3)", f"1/3 of |0> and 2/3 of |+>: z with 1/3 + 2/3 * 1/2 = 2/3: {q['verdict']}")
q2 = qz(mdoc([GZ], "z", [("9/10", "1 0"), ("1/10", "1 1")]))
ok(q2["verdict"] == "OPEN (probability 19/20)" and q2["lattice"] == q["lattice"], "other weights: another probability, the same lattice verdict (the support is the same)")
q = qz(mdoc([GZ], "z", [("1/2", "1 0"), ("1/2", "1/2r2 1/2r2")]))
ok(q["verdict"] == "OPEN (probability 3/4)", f"a component written with r2: {q['verdict']}")
q = qz(mdoc([dict(hrow("d", "1 1"), observable_ground="the-setup")], "d", [("1/2", "1 0"), ("1/2", "1/2r3 1/2")]))
ok(q["verdict"] == "OPEN (probability 1/2+1/8r3)"   # 1/2 * 1/2 + 1/2 * (1/2 + 1/4 r3)
   and True, f"an irrational probability is summed exactly: {q['verdict']}")
# the support decides the lattice verdict: a mixture inside the claim's subspace is TRUE whatever the weights
S3 = dict(hrow("s", "1 0 0; 0 1 0"), observable_ground="the-setup")
q = qz(mdoc([S3], "s", [("1/4", "1 0 0"), ("3/4", "1 1 0")]))
ok(q["verdict"].startswith("TRUE IN THE LATTICE") and q["probability"]["exact"] == "1" and q["lattice"]["knowledge_dimension"] == 2 and q["lattice"]["space_dimension"] == 3,
   f"a mixture inside the subspace: true: {q['verdict']} {q['lattice']}")
ok(qz(mdoc([S3], "~s", [("1/4", "1 0 0"), ("3/4", "1 1 0")]))["verdict"].startswith("FALSE IN THE LATTICE"), "and its negation false")
q = qz(mdoc([S3], "s", [("1/4", "1 0 0"), ("3/4", "0 1 1")]))
ok(q["verdict"] == "OPEN (probability 5/8)", f"one component leaning out: open, 1/4 + 3/4 * 1/2: {q['verdict']}")
# a mixture of ONE component is a pure state: the same as the row that prepares it
q = qz(mdoc([GZ], "z", [("1", "3 4")])); q0 = qz({"rows": [GZ, hrow("p", "3 4", status="verified")], "claim": "z"})
ok(q["verdict"] == q0["verdict"] == "OPEN (probability 9/25)", f"one component of weight 1 = a prepared vector: {q['verdict']} {q0['verdict']}")
# the kernel's own verdict needs no state
MC = {"name": "calibrated", "means": "the detector was calibrated", "status": "verified", "ground": "log"}
q = qz(mdoc([GZ, MC], "calibrated | z", MZ))
ok(q["verdict"] == "EARNED" and "not used" in q["mixture"]["note"], f"a claim the kernel earns: the mixture is not used: {q['verdict']}")
q = qz(mdoc([GZ], "z -> z", MZ))            # NOT a kernel theorem (z is dirty): earned in the context of the state, on its support
ok(q["verdict"] == "EARNED IN CONTEXT" and q["probability"]["exact"] == "1", f"z -> z on a mixture: in context, certain: {q['verdict']}")
# the ground: the weights and vectors are data about the preparation
q = qz(mdoc([GZ], "z", MZ, ground=None))
ok(q["standing"] == "on credit: the mixture (its vectors and weights) is declared, not grounded", f"a mixture with no ground is on credit: {q['standing']}")
ok(qz(mdoc([hrow("z", "1 0")], "z", MZ))["standing"] == "on credit: the observables of ['z'] are declared, not grounded", "the judge's own component rows are not named among the declarations")
# records: questions one after another on a mixture - linear too; and with a step between
q = qz(mdoc([hrow("a", "1 0", 1), hrow("b", "1 1", 2)], "a & b", MZ))
ok(q["verdict"] == "OPEN (probability 1/4)" and q["history"]["verdict"] == "undetermined", f"a record on the mixed qubit: {q['verdict']}")
q = qz(mdoc([hrow("b", "1 0", 2)], "b", [("1/4", "1 0"), ("3/4", "1 1")], evolution=[estep(1, EH)]))
ok(q["verdict"] == "OPEN (probability 7/8)", f"a mixture through a splitter: 1/4 * 1/2 + 3/4 * 1: {q['verdict']}")
J.MUTANT_MIXTURE_WEIGHTS = True
try: ok(qz(mdoc([GZ], "z", [("1/3", "1 0"), ("2/3", "1 1")]))["verdict"] == "OPEN (probability 3/4)", "SABOTAGE (every component the same weight): caught by the 2/3 test")
finally: J.MUTANT_MIXTURE_WEIGHTS = False
# INDEPENDENT RECOMPUTATION (numpy): rho = sum w |v><v|, P = Tr(rho * projector) for one question; for a record of two
# questions sum w |P_b P_a v|^2
MV = {"1 0 0": [1, 0, 0], "0 1 0": [0, 1, 0], "1 1 0": [1, 1, 0], "0 1 1": [0, 1, 1], "1 0:1 0": [1, 1j, 0], "1 2 2": [1, 2, 2], "3 0 4": [3, 0, 4], "1 -1 1": [1, -1, 1]}
MW = [("1/2", "1/2"), ("1/3", "2/3"), ("1/5", "4/5"), ("3/8", "5/8")]; MW3 = [("1/2", "1/3", "1/6"), ("1/4", "1/4", "1/2")]
for _ in range(100):
    k_ = _rnd.choice((2, 3)); wts = _rnd.choice(MW if k_ == 2 else MW3); vs = [_rnd.choice(sorted(MV)) for _ in range(k_)]
    sa, sb = (_rnd.choice(sorted(MV)) for _ in range(2)); two = _rnd.random() < .5
    rows_ = [hrow("a", sa, 1), hrow("b", sb, 2)] if two else [hrow("a", sa)]
    q = qz(mdoc(rows_, "a & b" if two else "a", list(zip(wts, vs))))
    want = 0.0
    for w_, v_ in zip(wts, vs):
        x_ = _np.array(MV[v_], dtype=complex); x_ = x_ / _np.linalg.norm(x_)
        x_ = _proj(MV[sa]) @ x_
        if two: x_ = _proj(MV[sb]) @ x_
        want += float(Fr(w_)) * float(_np.linalg.norm(x_) ** 2)
    ex = (q["probability"] or {}).get("exact"); n_ = J.number(ex); got = float(n_) if isinstance(n_, Fr) else float(sum(n_.approx(12)) / 2)
    ok(abs(got - want) < 1e-9, f"mixture against numpy: {wts} {vs} | {sa} | {sb} | two={two}: judge {ex}, numpy {want}")
    ok((q["lattice"]["verdict"] == "true") == (abs(want - 1) < 1e-9) and (q["lattice"]["verdict"] == "false") == (abs(want) < 1e-9),
       f"mixture: the lattice verdict is true exactly at probability 1 and false exactly at 0: {q['lattice']['verdict']} {want}")
# refusals by form - none raises
for mix_, word in (([("0", "1 0"), ("1", "0 1")], "not positive"), ([("-1/2", "1 0"), ("3/2", "0 1")], "not positive"), ([("1/2", "1 0")], "sum to 1/2"),
                   ([("1/2", "1 0"), ("2/3", "0 1")], "sum to 7/6"), ([("half", "1 0"), ("1/2", "0 1")], "not a rational"), ([("1", "1 0; 0 1")], "ONE vector"),
                   ([("1", "")], "ONE vector"), ([], "1 to 8"), ([("1/2", "1 0"), ("1/2", "0 1 0")], "different dimensions"), ([("1", "0 0")], "{0}"),
                   ([("1", "1 x")], "not a number")):
    q = qz(mdoc([GZ], "z", mix_))
    ok(q["verdict"] == "REFUSED" and word in q["note"] and q["probability"] is None, f"mixture refused ({word}): {q.get('note')}")
r = J.run({"rows": [GZ], "claim": "z", "state": "mixed"}); ok(r["report"]["qz"]["verdict"] == "REFUSED" and "`state`" in r["report"]["qz"]["note"], "a state that is not an object is refused")
for extra, rows_, word in (({}, [GZ, hrow("k", "1 1", status="verified")], "settled questions ['k']"),
                           ({}, [dict(GZ, degree="0.5")], "degree, counts or runs"), ({"confidence": "0.99"}, [dict(GZ, counts="50/100")], "degree, counts or runs"),
                           ({"functional": "z"}, [GZ], "`functional`"), ({"history_counts": [{"claim": "z", "counts": "1/2"}]}, [dict(GZ, at=1)], "`history_counts`")):
    q = J.run(mdoc(rows_, "z", MZ, **extra))["report"]["qz"]
    ok(q["verdict"] == "REFUSED" and word in q["note"], f"mixture beside what it is not read with ({word}): {q.get('note')}")
# an ORDINARY verified row beside a mixture is no knowledge about the state: read
q = qz(mdoc([GZ, {"name": "calibrated", "means": "the detector was calibrated", "status": "verified", "ground": "log"}], "z & calibrated", MZ))
ok(q["verdict"] == "OPEN (probability 1/2)", f"an ordinary settled row beside a mixture: {q['verdict']}")
for name_, fn in (("qz_cert.read", _C.read), ("qz_fcert.build", _F.build), ("qz_hcert.build", _Hc.build), ("qz_scert.build", _Sc.build)):
    try: fn(mdoc([GZ], "z", MZ)); got_ = "no refusal"
    except Exception as e: got_ = f"{type(e).__name__}: {e}"
    ok(got_.startswith("Refused") and "mixture" in got_, f"{name_} refuses a document with a mixture: {got_[:90]}")

# 30. ERASED RECORDS (2026-11-29, queue item A2): a record kept only inside the measured system lasts until a later measurement erases it
def irow(name, obs_, at, status="unverified", inside=True): return dict(trow(name, obs_, at, status), **({"record": "inside"} if inside else {}))
FR1 = [srow("psi", "1 0 1 1", "verified"), irow("tails", "-ZI", 1), irow("up", "-IZ", 2), trow("okb", "-XI", 3, "verified"), trow("ok", "-IX", 4, "verified")]
q = qz({"rows": FR1, "claim": "okb & (okb -> up) & (up -> tails) & (tails -> ~ok) & ~ok"})
w_ = q["history"]["witness"]
ok(q["verdict"] == "REFUTED" and w_["at_the_end"]["erased"] == {"tails": {"by": "okb", "at": "3", "stamp": "Z_PERMANENT"}, "up": {"by": "ok", "at": "4", "stamp": "Z_PERMANENT"}}
   and w_["at_the_end"]["held"] == ["okb", "ok"] and w_["kernel"] == "REFUTED" and w_["weak_links"] == ["tails", "up"] and w_["ceiling_frozen"] is True,
   f"the contested run: the chain is refuted, and its weak links are the two erased records, stamped by the kernel: {w_['at_the_end']['erased']}")
q = qz({"rows": FR1, "claim": "ok"}); ok(q["verdict"] == "EARNED" and q["history"]["witness"]["ceiling_frozen"] is False, "'W saw ok' is earned: nothing erased stands under it")
q = qz({"rows": [r_ if "record" not in r_ else {k_: v_ for k_, v_ in r_.items() if k_ != "record"} for r_ in FR1], "claim": "up & (up -> tails)"})
ok("erased" not in q["history"] and "witness" not in q["history"], "outcomes written down outside the system: nothing is erased")
q = qz({"rows": [srow("psi", "1 0 1 1", "verified"), irow("tails", "-ZI", 1), irow("up", "-IZ", 2)], "claim": "up -> tails"})
ok("erased" not in q["history"] and q["verdict"] == "TRUE IN EVERY RECORD", "no later measurement across them: the friends' records stand, and 'up -> tails' is true")
q = qz({"rows": [srow("psi", "1 0 1 1", "verified"), irow("tails", "-ZI", 1, "verified"), trow("okb", "-XI", 3)], "claim": "okb"})
ok(q["history"]["witness"]["kept_though_erased"] == ["tails"], "a document that still holds an outcome whose only record was erased: said")

# 21. THE ROUGH EDGES Logic2's probe found (2026-11-29, QZ/handoff/qz_judge_rough_edges_20261129.md)
# (1) THE DATA AGAINST THE STATE. MEASURED before the fix: each of the first two documents answered "OPEN (probability 1/2)".
def drow(name, obs, **kw):
    r_ = row(name, obs); r_.update(kw); return r_
q = qz({"rows": [row("z", "Z", "verified"), drow("x", "X", degree="0.9")], "claim": "x"})
ok(q["verdict"] == "INCONSISTENT" and q["conflict"] == [{"row": "x", "kind": "degree", "data": ["9/10", "9/10"], "born": "1/2", "settled_rows": ["z"]}]
   and "'x'" in q["note"] and "'z'" in q["note"], f"a degree the settled state excludes: {q['verdict']}, {q.get('conflict')}")
q = qz({"rows": [row("z", "Z", "verified"), drow("x", "X", counts="100/100")], "claim": "x"})
ok(q["verdict"] == "CONFLICT AT 0.99" and q["conflict"][0]["kind"] == "counts" and q["conflict"][0]["born"] == "1/2" and q["conflict"][0]["counts"] == "100/100"
   and "cannot say which" in q["note"], f"counts the settled state excludes: {q['verdict']}, {q.get('conflict')}")
q = qz({"rows": [row("z", "Z", "verified"), drow("x", "X", counts="52/100")], "claim": "x"})
ok(q["verdict"] == "OPEN (probability 1/2)" and "conflict" not in q, f"counts that agree with the state are no conflict: {q['verdict']}")
q = qz({"rows": [row("z", "Z", "verified"), drow("x", "X", degree="[0.4,0.6]")], "claim": "x"})
ok("conflict" not in q, f"a degree that holds the exact value is no conflict: {q['verdict']}")
q = qz({"rows": [row("z", "Z", "verified"), drow("x", "X", counts="100/100"), row("y", "Y")], "claim": "y"})
ok(q["verdict"] == "CONFLICT AT 0.99" and q["conflict"][0]["row"] == "x", "the data row need not be in the claim: the document's data disagree with its state")
q = qz({"rows": [drow("x", "X", counts="100/100")], "claim": "x"})
ok("conflict" not in q, "nothing settled: no exact value to compare the data with")
# a knowledge WIDER than one state: the probability may still be one number in every state of it (XI where ZI is settled), or not (IX)
for path_ in (False, True):
    J.FORCE_STABILIZER = path_
    q1 = qz({"rows": [row("z", "ZI", "verified"), drow("x", "XI", counts="100/100")], "claim": "x"})
    q2 = qz({"rows": [row("z", "ZI", "verified"), drow("x", "IX", counts="100/100")], "claim": "x"})
    q3 = qz({"rows": [row("z", "ZI", "verified"), drow("z2", "ZI", counts="3/100")], "claim": "z2"})
    ok(q1["verdict"] == "CONFLICT AT 0.99" and q1["conflict"][0]["born"] == "1/2" and "conflict" not in q2
       and q3["verdict"] == "CONFLICT AT 0.99" and q3["conflict"][0]["born"] == "1",
       f"a wider knowledge ({'stabilizer' if path_ else 'dense'} path): XI against ZI is 1/2 in every state ({q1['verdict']}), IX depends on the state "
       f"({q2['verdict']}), the settled question itself is 1 ({q3['verdict']})")
J.FORCE_STABILIZER = False
q1 = qz({"rows": [row("z", "ZIIIII", "verified"), drow("x", "XIIIII", counts="100/100")], "claim": "x"})
q2 = qz({"rows": [row("z", "ZIIIII", "verified"), drow("x", "IZIIII", counts="100/100")], "claim": "x"})
ok(q1["verdict"] == "CONFLICT AT 0.99" and q1["conflict"][0]["born"] == "1/2" and "conflict" not in q2, f"six qubits: {q1['verdict']} / {q2['verdict']}")
q1 = qz({"rows": [srow("z", "1 0", "verified"), dict(srow("t", "1 -1+r2"), degree="0.5")], "claim": "t"})
q2 = qz({"rows": [srow("z", "1 0", "verified"), dict(srow("t", "1 -1+r2"), degree="[0.85,0.86]")], "claim": "t"})
ok(q1["verdict"] == "INCONSISTENT" and q1["conflict"][0]["born"] == "1/2+1/4r2" and "conflict" not in q2,
   f"an exact value with a root is compared by exact enclosures: {q1['verdict']} / {q2['verdict']}")
# (2) capitals only: "iZ" was read as the two-qubit IZ
for bad_ in ("iZ", "zz", "zIIIII", "--Z"):
    q = qz({"rows": [row("a", bad_, "verified")], "claim": "a"})
    ok(q["verdict"] == "REFUSED" and "not a Pauli string" in q["note"], f"{bad_!r} is refused by form: {q['verdict']}, {str(q.get('note'))[:60]}")
ok("capitals" in qz({"rows": [row("a", "iZ", "verified")], "claim": "a"})["note"], "the refusal of small letters says what the letters are")
ok(qz({"rows": [row("a", "-Z", "verified"), row("b", "Z")], "claim": "b"})["verdict"] == "FALSE IN THE LATTICE", "one sign in front is still read")
# (3) a field that is not text; (4) a ground with a space
r = J.run({"rows": [{"name": "a", "means": "a", "observable": 3, "status": "unverified"}], "claim": "a"})   # raised AttributeError until 2026-11-29
ok(r.get("ok") and r["report"]["qz"]["verdict"] == "REFUSED" and "not a Pauli string: '3'" in r["report"]["qz"]["note"],
   f"a number as an observable is read as the text '3' (the kernel's rule for a cell) and refused as no Pauli string: {r.get('issues') or r['report']['qz'].get('note')}")
r = J.run({"rows": [{"name": "a", "means": "a", "observable": ["Z"], "status": "unverified"}], "claim": "a"})
ok(not r.get("ok") and r["issues"][0]["code"] == "E_QZ_FORM" and "list" in r["issues"][0]["hint"], f"a list as an observable is refused by form: {r.get('issues')}")
r = J.run({"rows": [dict(row("a", "Z", "verified"), observable_ground="cal 7")], "claim": "a"})
ok(not r.get("ok") and r["issues"][0]["code"] == "E_QZ_FORM" and "one word" in r["issues"][0]["hint"], f"a ground with a space is refused as the kernel refuses it: {r.get('issues')}")
ok(J.run({"rows": [dict(row("a", "Z", "verified"), observable_ground="cal-7")], "claim": "a"}).get("ok"), "a ground of one word passes")
# (6) questions that cannot be asked together, joined with no moments: said beside the verdict
q = qz({"rows": [row("z", "Z", "verified"), row("x", "X")], "claim": "z <-> x"})
ok(q["verdict"].startswith("FALSE IN THE LATTICE") and q["probability"]["exact"] == "0" and "one after another" in q["lattice"]["contexts"],
   f"z <-> x: the note about contexts stands beside probability 0: {q['lattice'].get('contexts', '')[:60]}")
q = qz({"rows": [row("z", "ZI", "verified"), row("w", "IZ")], "claim": "z <-> w"})
ok("contexts" not in q["lattice"], "compatible questions get no such note")
# (7) the kernel's warning about quantum fields: one line, after the error
r = J.run({"rows": [row("z", "Z", "verified"), row("x", "X")], "claim": "z & nosuch"})
ok([(i_["level"], i_["code"]) for i_ in r["issues"]] == [("error", "E_UNKNOWN_NAME"), ("warn", "W_QZ_FIELD")] and "2 row(s)" in r["issues"][1]["hint"],
   f"the refusal comes first, the quantum-field warning is one line: {[(i_['level'], i_['code']) for i_ in r['issues']]}")
# (8) an unsupported root; (10) the zero subspace; (9) an empty field; (11) a refused functional
q = qz({"rows": [srow("a", "1 r5", "verified")], "claim": "a"})
ok(q["verdict"] == "REFUSED" and "r2, r3, r6" in q["note"] and "Fraction" not in q["note"], f"an unsupported root is refused in the judge's words: {q['note'][:70]}")
q = qz({"rows": [srow("s", "0 0", "verified"), srow("t", "1 0")], "claim": "t"})
ok(q["verdict"] == "REFUSED" and "its subspace is {0}" in q["note"] and "'s'" in q["note"], f"the zero subspace is named: {q['note'][:70]}")
q = qz({"rows": [row("z", "Z", "verified"), {"name": "e", "means": "e", "observable": "", "status": "unverified"}], "claim": "z | e"})
ok(len(q.get("warnings") or []) == 1 and "'e'" in q["warnings"][0] and "ordinary statement" in q["warnings"][0], f"an empty observable is warned about: {q.get('warnings')}")
ok("warnings" not in qz({"rows": [row("z", "Z", "verified"), row("x", "X")], "claim": "z | x"}), "no warning where no field is empty")
q = J.run({"rows": [row("a", "Z"), row("b", "X")], "claim": "a | ~a", "functional": "a + c"})["report"]["qz"]
ok(q["functional"]["verdict"] == "REFUSED" and "THE FUNCTIONAL WAS REFUSED" in q["note"], f"a refused functional is said in the top note: {q.get('note')}")

# 22. JUNK INPUT IS REFUSED, NOT CRASHED ON (Logic2's second probe, 2026-11-29: fuzzing found two exceptions out of this judge -
# confidence "1/0" and a row's name given as a list - and wrong TYPES that raise inside the kernel)
def refused(doc, code, word):
    try: r_ = J.run(doc)
    except Exception as e_:
        return f"raised {type(e_).__name__}: {e_}"
    errs_ = [i_ for i_ in r_.get("issues") or [] if i_.get("level") == "error"]
    return True if (not r_.get("ok") and errs_ and errs_[0].get("code") == code and word in str(errs_[0].get("hint"))) else f"not refused so: {r_.get('issues')}"
_cr = [row("z", "Z", "verified"), drow("x", "X", counts="52/100")]
for conf_ in ("1/0", "abc", "0", "1", "150%"):
    got_ = refused({"rows": _cr, "claim": "x", "confidence": conf_}, "E_QZ_COUNTS", "confidence")
    ok(got_ is True, f"confidence {conf_!r} is refused with the reason: {got_}")
ok(J.run({"rows": _cr, "claim": "x", "confidence": "99%"}).get("ok"), "a confidence written 99% is read")
# the rule is the kernel's own door: a number is text written without quotes; true, a list, an object are not text
for field_, bad_ in (("observable", True), ("observable", ["Z"]), ("subspace", [1, 0]), ("observable_ground", {"a": 1}), ("counts", True),
                     ("record", ["inside"])):
    got_ = refused({"rows": [row("z", "Z", "verified"), dict(row("x", "X"), **{field_: bad_})], "claim": "z"}, "E_QZ_FORM", f"`{field_}`")
    ok(got_ is True, f"this judge's own cell {field_} = {bad_!r} is refused by form: {got_}")
for field_ in ("name", "means", "status", "ground", "degree"):
    got_ = refused({"rows": [row("z", "Z", "verified"), dict(row("x", "X"), **{field_: True})], "claim": "z"}, "E_FORM_TYPE", "truth value")
    ok(got_ is True, f"true in the kernel's cell {field_} is the kernel's refusal E_FORM_TYPE, said by this judge: {got_}")
def never_raises(doc):
    try: J.run(doc); return True
    except Exception as e_: return f"raised {type(e_).__name__}: {e_}"
for field_, odd_ in (("name", ["z"]), ("means", 7), ("ground", ["g"]), ("counts", 52), ("observable", 3), ("record", 1), ("status", 3)):
    got_ = never_raises({"rows": [row("z", "Z", "verified"), dict(row("x", "X"), **{field_: odd_})], "claim": "z"})
    ok(got_ is True, f"an odd {field_} = {odd_!r} gets an answer or a refusal, never an exception: {got_}")
q = qz({"rows": [row("z", "Z", "verified"), dict(row("x", "X"), degree=0.5)], "claim": "x"})        # a number without quotes
ok(q["verdict"] == "OPEN (probability 1/2)" and q["probability"]["range"] == ["1/2", "1/2"], f"a degree written as a JSON number is read as text: {q['verdict']}, {q['probability']}")
q = qz({"rows": [row("z", "Z", "verified"), dict(row("x", "X"), degree=[0.4, 0.6])], "claim": "x"})  # an interval as a JSON array
ok(q["probability"]["range"] == ["2/5", "3/5"], f"a degree written as a JSON array of two numbers is the interval: {q['probability']}")
q = qz({"rows": [dict(row("z", "Z", "verified")), dict(row("x", "X"), at=1), dict(row("w", "Z"), at=2)], "claim": "w"})
ok(q["verdict"].startswith("OPEN"), f"moments written as JSON numbers are read: {q['verdict']}")
got_ = refused({"rows": 1.5, "claim": "z"}, "E_QZ_FORM", "`rows`")
ok(got_ is True, f"rows that are not a list are refused by form: {got_}")
ok(J.run({"rows": [dict(row("z", "Z", "verified"), at=1)], "claim": "z"}).get("ok"), "a moment written as a number is still read (only text fields are held to text)")
# A ROUNDED MEASURED POINT: the verdict stays INCONSISTENT, and the note says how a measured value is written
_pr = lambda d_: qz({"rows": [srow("p", "1 1", "verified"), dict(srow("t", "1 r2"), degree=d_)], "claim": "t"})
q = _pr("0.971")
ok(q["verdict"] == "INCONSISTENT" and q["conflict"][0]["born"] == "1/2+1/3r2" and "[0.9705,0.9715]" in q["note"] and "MEASURED" in q["note"],
   f"a point rounded to three decimals near the exact value: refused, with the interval of its own rounding ({q['note'][-110:]})")
ok("NOTE:" not in _pr("0.5")["note"], "a point far from the exact value gets no such hint")
ok(_pr("[0.9705,0.9715]")["verdict"] == "OPEN (probability 1/2+1/3r2)", "the interval the hint names holds the exact value: no conflict")

# 11. the census: the judge's lattice verdict against the independent subspaces of two_qubit_probe, a fixed sample
F = t.formulas(2); random.seed(20261127); runs = list(t.runs()); full = t.rref(t.E); same = 0; total = 0
OBS = dict([Z1, X1, Z2, X2])
for asked in runs:
    S = full
    for a, s in asked.items(): S = t.meet(S, t.ATOM[a] if s == "T" else t.comp(t.ATOM[a]))
    for f in random.sample(F, 25):
        x = t.q(f); want = "true" if t.leq(S, x) else "false" if t.leq(S, t.comp(x)) else "undetermined"
        rows = [row(a, OBS[a], {"T": "verified", "F": "refuted"}.get(asked.get(a), "unverified")) for a in OBS]
        q = qz({"rows": rows, "claim": m.text(f)}); total += 1; same += q["lattice"]["verdict"] == want
ok(same == total, f"census: {same} of {total}")
print(f"QZ JUDGE: all {N[0]} checks hold; census {total} documents, the lattice verdict equal in {same}; no layer contradicts another")
