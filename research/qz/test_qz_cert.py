# -*- coding: utf-8 -*-
"""test_qz_cert — the QZ judge's lattice verdicts re-checked by the Lean kernel (2026-11-28, written with AI).
(2026-11-29: also the verdicts on a RECORD of measurements made one after another - qz_hcert.py, QZ24.lean.)

Every document here: the judge runs, qz_cert writes the certificate, the kernel checks it with zero axioms. Then the
other side: five sabotages of a certificate (a wrong projection of the claim, a wrong projection of a question, a
wrong witness, another verdict, a claim that is not the one the steps computed) - the kernel must refuse each one.
The kernel's time per certificate is printed (MEASURED lines at the end).

    python3 research/qz/test_qz_cert.py           (needs the built kernel: ZTL/lean, `lake build`)
"""
import sys, os, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qz_cert as C

n_ok = [0]; bad = []
def ok(c, why):
    n_ok[0] += 1
    if not c: bad.append(why); print("  FAIL:", why)

def row(name, obs, status="unverified"):
    r = {"name": name, "means": name, "observable": obs, "status": status}
    if status != "unverified": r["ground"] = "run-1"
    return r
def srow(name, sub, status="unverified"):
    r = {"name": name, "means": name, "subspace": sub, "status": status}
    if status != "unverified": r["ground"] = "run-1"
    return r

DOCS = [   # (label, document, the lattice verdict expected)
    ("one qubit, true",          {"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "up | x1"}, "true"),
    ("one qubit, undetermined",  {"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "x1"}, "undetermined"),
    ("one qubit, false",         {"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "~up & x1"}, "false"),
    ("no distributivity",        {"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "up & (x1 | ~x1)"}, "true"),
    ("the same, distributed",    {"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "(up & x1) | (up & ~x1)"}, "false"),
    ("xor, imp, xnor",           {"rows": [row("up", "Z", "refuted"), row("x1", "X")], "claim": "(up ^ x1) -> (x1 = x1)"}, "true"),
    ("Y as a ray (1, i)",        {"rows": [row("y", "Y", "verified"), srow("s", "1 0:1")], "claim": "s"}, "true"),
    ("a qutrit",                 {"rows": [srow("e1", "1 0 0", "verified"), srow("e2", "0 1 0"), srow("d", "1 1 1")],
                                  "claim": "e2 | d"}, "undetermined"),
    ("a qutrit, orthogonal ray", {"rows": [srow("e1", "1 0 0", "verified"), srow("e2", "0 1 0")], "claim": "e2"}, "false"),
    ("two qubits: Bell, YY = -1", {"rows": [row("zz", "ZZ", "verified"), row("xx", "XX", "verified"), row("yy", "YY")],
                                   "claim": "~yy"}, "true"),
    ("two qubits, tilted",       {"rows": [row("z1", "ZI", "verified"), row("z2", "IZ", "verified"),
                                           srow("w1", "3 0 4 0; 0 3 0 4")], "claim": "w1"}, "undetermined"),
    ("two qubits, two contexts", {"rows": [row("z1", "ZI", "verified"), row("x1", "XI"), row("z2", "IZ")],
                                  "claim": "(z1 & z2) | (x1 & ~z2)"}, "undetermined"),
    # s is neither inside the plane t nor orthogonal to it (s·t1 = 15/65): t is undetermined; t ∨ ¬s is the whole space
    ("two qubits, fractions",    {"rows": [srow("s", "3/5 4/5 0 0", "verified"), srow("t", "5/13 0 12/13 0; 0 1/7 0 2/7")],
                                  "claim": "t"}, "undetermined"),
    ("the same, a join that fills", {"rows": [srow("s", "3/5 4/5 0 0", "verified"), srow("t", "5/13 0 12/13 0; 0 1/7 0 2/7")],
                                     "claim": "t | ~s"}, "true"),
    ("three qubits: GHZ, XYY = -1", {"rows": [row("a", "ZZI", "verified"), row("b", "IZZ", "verified"),
                                              row("c", "XXX", "verified"), row("xyy", "XYY")], "claim": "~xyy"}, "true"),
]
MUTANTS = ["matrix", "atom", "witness", "verdict", "wire"]

tmp = tempfile.mkdtemp(prefix="qzcert_")
times = {}
for i, (label, doc, want) in enumerate(DOCS):
    c = C.build(doc); path = os.path.join(tmp, f"c{i}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(C.lean(c))
    k = C.kernel_check(path)
    ok(c["verdict"] == want, f"{label}: the judge says {c['verdict']}, expected {want}")
    ok(k["ok"], f"{label}: the kernel does not check the certificate: {k['output'][:400]}")
    times.setdefault(c["n"], []).append(k["seconds"])
    print(f"  {label:28s} n={c['n']}  {len(c['nodes']):2d} matrices  {c['verdict']:12s} kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")

print("sabotage (the kernel must refuse):")
for label, doc, _ in (DOCS[2], DOCS[9], DOCS[10]):
    for m in MUTANTS:
        C.MUTANT.clear(); C.MUTANT[m] = True
        try:
            c = C.build(doc)
        finally:
            C.MUTANT.clear()
        path = os.path.join(tmp, f"mut_{m}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(C.lean(c))
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {m!r} on '{label}' passed the kernel")
        print(f"  {m:8s} on '{label}': {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")

# what is refused by form, said aloud
for doc, why in (({"rows": [row("up", "Z", "verified"), {"name": "p", "means": "p", "status": "unverified"}], "claim": "up | p"}, "ordinary"),
                 ({"rows": [srow("a", "1 r2"), srow("b", "1 0", "verified")], "claim": "a"}, "r2"),
                 ({"rows": [row("a", "ZIII", "verified"), row("b", "XIII")], "claim": "a | b"}, "dimension"),
                 ({"rows": [row("a", "ZIIIII", "verified"), row("b", "IZIIII")], "claim": "a | b"}, "stabilizer path")):
    try: C.build(doc); ok(False, f"not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"refused for another reason: {e}")

# AN INEQUALITY BETWEEN AVERAGES, CERTIFIED (qz_fcert.py, ZTL/lean/QZ20.lean): the kernel sweeps every assignment itself
import qz_fcert as FC
SQ = [["XI", "IX", "XX"], ["IY", "YI", "YY"], ["XY", "YX", "ZZ"]]              # the Peres-Mermin square
PMD = {"rows": [row(f"m{r_}{c_}", SQ[r_][c_]) for r_ in range(3) for c_ in range(3)], "claim": "m00 | ~m00",
       "functional": " + ".join(f"m{r_}0*m{r_}1*m{r_}2" for r_ in range(3)) + " + m00*m10*m20 + m01*m11*m21 - m02*m12*m22"}
FDOCS = [("one qubit: z*z + x*x - 1", {"rows": [row("z", "Z"), row("x", "X")], "claim": "z | ~z", "functional": "z*z + x*x - 1"}, ("1", "1")),
         ("a qutrit: three orthogonal rays", {"rows": [srow("e1", "1 0 0"), srow("e2", "0 1 0"), srow("e3", "0 0 1")], "claim": "e1 | ~e1",
                                             "functional": "3/2 + 1/2 e1 + 1/2 e2 + 1/2 e3"}, ("3", "1")),
         ("the Peres-Mermin square", PMD, ("4", "6"))]
print("functionals (the classical maximum over every assignment, the quantum value in every state):")
for i, (label, doc, (cmax, qv)) in enumerate(FDOCS):
    c = FC.build(doc); path = os.path.join(tmp, f"f{i}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(c["classical"]["max"] == cmax and c["value"] == qv, f"{label}: the judge says {c['classical']['max']} and {c['value']}, expected {cmax} and {qv}")
    ok(k["ok"], f"{label}: the kernel does not check the certificate: {k['output'][:400]}")
    print(f"  {label:34s} {len(c['names']):2d} questions  classical max {c['classical']['max']:3s} quantum {c['value']:4s} kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
# with a STATE (the knowledge is one verified row) and with the square root of 2 (ZTL/lean/QZ21, QZ21R2: data are pairs of integers)
from subspace import R2
t8_ = R2.parse("-1+r2")                                                # tan(pi/8)
def ket_(u, v): return [u[0] * v[0], u[0] * v[1], u[1] * v[0], u[1] * v[1]]
def sub_(*vs): return "; ".join(" ".join(str(R2.of(x)) for x in v) for v in vs)
SIDE = {"a": sub_(ket_((1, 0), (1, 0)), ket_((1, 0), (0, 1))), "a2": sub_(ket_((1, 1), (1, 0)), ket_((1, 1), (0, 1))),
        "b": sub_(ket_((1, 0), (1, t8_)), ket_((0, 1), (1, t8_))), "b2": sub_(ket_((1, 0), (1, -t8_)), ket_((0, 1), (1, -t8_)))}
CHSH = {"rows": [srow("phi", "1 0 0 1", "verified")] + [srow(k_, v_) for k_, v_ in SIDE.items()], "claim": "a | ~a",
        "functional": "a*b + a*b2 + a2*b - a2*b2"}
MERMIN = {"rows": [srow("ghz", "1 0 0 0 0 0 0 1", "verified")] + [row(n_, o_) for n_, o_ in (("x1", "XII"), ("x2", "IXI"), ("x3", "IIX"), ("y1", "YII"), ("y2", "IYI"), ("y3", "IIY"))],
          "claim": "x1 | ~x1", "functional": "x1*x2*x3 - x1*y2*y3 - y1*x2*y3 - y1*y2*x3"}
for label, doc, (cmax, qv, field) in (("Mermin in the GHZ state", MERMIN, ("2", "4", "q")), ("CHSH in the Bell state, over Q(sqrt 2)", CHSH, ("2", "2r2", "r2"))):
    c = FC.build(doc); path = os.path.join(tmp, f"fs_{field}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(c["classical"]["max"] == cmax and c["value"] == qv and c["field"] == field and c["state"] is not None, f"{label}: {c['classical']['max']}, {c['value']}, {c['field']}")
    ok(k["ok"], f"{label}: the kernel does not check the certificate: {k['output'][:400]}")
    print(f"  {label:40s} classical max {c['classical']['max']:2s} quantum {c['value']:4s} kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
for m in ("bound", "value", "state", "product"):
    FC.MUTANT.clear(); FC.MUTANT[m] = True
    try: c = FC.build(CHSH)
    finally: FC.MUTANT.clear()
    path = os.path.join(tmp, f"fr2mut_{m}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(not k["ok"], f"sabotage {m!r} of the CHSH certificate passed the kernel")
    print(f"  sabotage {m:8s} (CHSH, sqrt 2): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
# "IN SOME STATES" (ZTL/lean/QZ23): the value depends on the state; ONE witness state above the maximum is exhibited and checked
# THE SAME FUNCTIONAL WITH EVERY COEFFICIENT MULTIPLIED (2026-11-29, MEASURED before ZTL/lean/QZ25: the comparison
# 6·sqrt 2 against 6 - CHSH tripled - was stopped at 240 s in the kernel's rationals; decided on integers it takes no time)
for k_ in (3, 1000):
    doc_ = dict(CHSH, functional=" + ".join(f"{k_}*{t_}" for t_ in ("a*b", "a*b2", "a2*b")) + f" - {k_}*a2*b2")
    c = FC.build(doc_); path = os.path.join(tmp, f"fr2big_{k_}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path, timeout=200)
    ok(c["classical"]["max"] == str(2 * k_) and c["value"] == f"{2 * k_}r2", f"CHSH times {k_}: the judge says {c['classical']['max']} and {c['value']}")
    ok(k["ok"], f"CHSH times {k_}: the kernel does not check the certificate: {k['output'][-300:]}")
    print(f"  CHSH times {k_:4d}, over Q(sqrt 2): classical max {c['classical']['max']}, quantum {c['value']}, kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
NOSTATE = [("Mermin, no state settled", dict(MERMIN, rows=MERMIN["rows"][1:]), "q"), ("CHSH, no state settled, over Q(sqrt 2)", dict(CHSH, rows=CHSH["rows"][1:]), "r2")]
for label, doc, field in NOSTATE:
    c = FC.build(doc); path = os.path.join(tmp, f"fw_{field}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(c["psi"] is not None and c["value"] is None and c["field"] == field and "IN SOME STATES" in c["verdict"], f"{label}: a witness, no single value: {c['verdict']}")
    ok(k["ok"], f"{label}: the kernel does not check the witness: {k['output'][:400]}")
    print(f"  {label:40s} witness {[str(x) for x in c['psi']]}  kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
for m, (label, doc, field) in (("witness", NOSTATE[1]), ("weak", NOSTATE[1]), ("witness", NOSTATE[0]), ("weak", NOSTATE[0])):
    FC.MUTANT.clear(); FC.MUTANT[m] = True                           # (the mutant must stay on while the file is written)
    try:
        c = FC.build(doc); path = os.path.join(tmp, f"fwmut_{m}_{field}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    finally: FC.MUTANT.clear()
    k = C.kernel_check(path)
    ok(not k["ok"], f"sabotage {m!r} of the witness certificate ({label}) passed the kernel")
    print(f"  sabotage {m:8s} (witness, {field}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
# a CONSTRAINT on the classical side (ZTL/lean/QZ22): the kernel sweeps only the assignments that satisfy it
import itertools
YV = [(1,0,0),(0,1,0),(0,0,1),(0,1,-1),(0,1,1),(1,0,-1),(1,0,1),(1,-1,0),(1,1,0),(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1)]
YP = [(i_, j_) for i_, j_ in itertools.combinations(range(13), 2) if sum(x * y for x, y in zip(YV[i_], YV[j_])) == 0]
YT = [t_ for t_ in itertools.combinations(range(13), 3) if all((a_, b_) in YP for a_, b_ in itertools.combinations(t_, 2))]
YOG = {"rows": [srow(f"v{i_}", " ".join(map(str, v_))) for i_, v_ in enumerate(YV)], "claim": "v0 | ~v0",
       "functional": "2 + 1/2 v9 + 1/2 v10 + 1/2 v11 + 1/2 v12 given " + " & ".join(f"~(v{i_} & v{j_})" for i_, j_ in YP)
                     + " & " + " & ".join("(" + " | ".join(f"v{k_}" for k_ in t_) + ")" for t_ in YT)}
par_ = lambda ns, odd: ("" if odd else "~") + "(~" + " ^ ~".join(ns) + ")"       # the product of the three is -1 (odd) / +1
PMG = dict(PMD, functional="m00 given " + " & ".join([par_([f"m{r_}{c_}" for c_ in range(3)], False) for r_ in range(3)]
                                                      + [par_([f"m{r_}{c_}" for r_ in range(3)], c_ == 2) for c_ in range(3)]))
c = FC.build(YOG); path = os.path.join(tmp, "fg_yo.lean")
with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
k = C.kernel_check(path, timeout=1500)
ok(c["classical"]["max"] == "1" and c["value"] == "4/3" and k["ok"], f"Yu-Oh's own argument under the constraint: {c['classical']['max']}, {c['value']}, kernel {k['ok']}: {k['output'][:300]}")
print(f"  Yu and Oh's own argument (13 questions under 24 colourings): classical max {c['classical']['max']} quantum {c['value']} kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
c = FC.build(PMG); path = os.path.join(tmp, "fg_pm.lean")
with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
k = C.kernel_check(path)
ok(c.get("empty") and c["verdict"] == "NO CLASSICAL ASSIGNMENT" and k["ok"], f"Peres-Mermin, no classical assignment: kernel {k['ok']}: {k['output'][:300]}")
print(f"  the Peres-Mermin square's six products as a constraint: NO CLASSICAL ASSIGNMENT  kernel {'OK' if k['ok'] else 'NO'}  {k['seconds']} s")
for m, doc in (("empty", PMG), ("bound", dict(PMD, functional=PMD["functional"] + " given m00 | ~m00"))):
    FC.MUTANT.clear(); FC.MUTANT[m] = True
    try: c = FC.build(doc)
    finally: FC.MUTANT.clear()
    path = os.path.join(tmp, f"fgmut_{m}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(not k["ok"], f"sabotage {m!r} of a constrained certificate passed the kernel")
    print(f"  sabotage {m:8s} (constraint): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
for m in ("bound", "value", "term", "product"):
    FC.MUTANT.clear(); FC.MUTANT[m] = True
    try: c = FC.build(PMD)
    finally: FC.MUTANT.clear()
    path = os.path.join(tmp, f"fmut_{m}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(FC.lean(c))
    k = C.kernel_check(path)
    ok(not k["ok"], f"sabotage {m!r} of the Peres-Mermin certificate passed the kernel")
    print(f"  sabotage {m:8s}: {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
for doc, why in (({"rows": [row(f"q{i_}", "ZIII") for i_ in range(15)], "claim": "q0 | ~q0", "functional": " + ".join(f"q{i_}*q{i_}" for i_ in range(15))}, "up to 14"),
                 ({"rows": [row("z", "Z", "verified"), row("x", "X")], "claim": "z", "functional": "z + x"}, "outside the functional"),
                 ({"rows": [row("z", "ZI"), row("x", "IX")], "claim": "z | ~z", "functional": "z*x"}, "not one number"),
                 ({"rows": [row("z", "Z"), row("x", "X")], "claim": "z | ~z", "functional": "z + x"}, "not one number"),
                 ({"rows": [row("z", "Z")], "claim": "z | ~z"}, "no functional")):
    try: FC.build(doc); ok(False, f"not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"refused for another reason: {e}")

# ---- THE RECORD OF MEASUREMENTS MADE ONE AFTER ANOTHER (qz_hcert.py; the kernel side is ZTL/lean/QZ24.lean) ----
# Every document: the judge's layer of histories gives the verdict, qz_hcert writes the certificate, the kernel checks it
# with zero axioms. Then four sabotages, each of which must reach the kernel and be refused there.
import qz_hcert as HC
def trow(name, spec, at=None, status="unverified", run_=None, sub=False):
    r = {"name": name, "means": name, ("subspace" if sub else "observable"): spec, "status": status}
    if at is not None: r["at"] = at
    if run_: r["run"] = run_
    if status != "unverified": r["ground"] = "recorded"
    return r
def at_(rows_, times_): return [dict(r, at=times_[r["name"]]) if r["name"] in times_ else r for r in rows_]
BOX = [trow("pre", "1 1 1", status="verified", sub=True), trow("b1", "1 0 0", 1, run_="A", sub=True), trow("b2", "0 1 0", 1, run_="B", sub=True),
       trow("b3", "0 0 1", 1, run_="C", sub=True), trow("post", "1 1 -1", 2, status="verified", sub=True)]
UND = [trow("z0", "Z", status="verified"), trow("x1", "X", 1), trow("z2", "Z", 2)]
SEQ3 = [trow("z0", "Z", status="verified"), trow("z1", "Z", 1), trow("x2", "X", 2), trow("z3", "Z", 3)]
COMM = [trow("z0", "ZI", status="verified"), trow("a", "IZ", 1), trow("b", "ZI", 2), trow("x", "XI", 3), trow("zz", "ZI", 4)]
HDOCS = [   # (label, rows, claim, the verdict of the record expected)
    ("three boxes: in box 1 (the run that opens it)", BOX, "b1", "true"),
    ("three boxes: in box 2 (the run that opens it)", BOX, "b2", "true"),
    ("three boxes: not in box 1", BOX, "~b1", "false"),
    ("three boxes: in box 3 (probability 1/5)", BOX, "b3", "undetermined"),
    ("z prepared, x then z: z", UND, "z2", "undetermined"),
    ("z prepared, x then z: x or not x", UND, "x1 | ~x1", "true"),
    ("z prepared, z x z: the first z", SEQ3, "z1", "true"),
    ("z prepared, z x z: z3 -> z1", SEQ3, "z3 -> z1", "true"),
    ("z prepared, z x z: z1 & ~z1", SEQ3, "z1 & ~z1", "false"),
    ("two qubits, four measurements: b", COMM, "b", "true"),
    ("the same, the commuting pair swapped in time", at_(COMM, {"a": 2, "b": 1}), "b", "true"),
    ("x and z swapped in time: z is asked first", at_(UND, {"x1": 2, "z2": 1}), "z2", "true"),
]
print("the record of measurements made one after another (qz_hcert, QZ24):")
for label, rows_, claim_, want in HDOCS:
    try: c = HC.build({"rows": rows_, "claim": claim_})
    except C.Refused as e:
        ok(False, f"{label}: refused - {e}"); continue
    ok(c["verdict"] == want, f"{label}: the record's verdict is {c['verdict']!r}, expected {want!r}")
    path = os.path.join(tmp, f"h_{abs(hash((label, claim_))) % 10**8}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(HC.lean(c))
    k = C.kernel_check(path)
    ok(k["ok"], f"{label}: the kernel refuses the certificate\n{k['output'][-600:]}")
    times.setdefault(c["n"], []).append(k["seconds"])
    print(f"  {label}: {c['verdict']}, {len(c['timed'])} measurement(s), kernel {'ACCEPTED' if k['ok'] else 'REFUSED'} in {k['seconds']} s")
for label, rows_, claim_, muts in (("three boxes b1", BOX, "b1", ("chain", "verdict", "drop", "order")),
                                   ("z x z: the first z", SEQ3, "z1", ("chain", "verdict", "drop", "order")),
                                   ("undetermined z after x", UND, "z2", ("chain", "verdict", "order"))):
    for m in muts:
        HC.MUTANT.clear(); HC.MUTANT[m] = True
        try:
            c = HC.build({"rows": rows_, "claim": claim_}); text = HC.lean(c)
        except C.Refused as e:
            ok(False, f"sabotage {m!r} of {label}: stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: HC.MUTANT.clear()
        path = os.path.join(tmp, f"hmut_{m}_{abs(hash(label)) % 10**6}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {m!r} of the record certificate ({label}) passed the kernel")
        print(f"  sabotage {m:8s} ({label}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
HC.MUTANT["drop"] = True                                      # a sabotage that cannot be planted must say so, not pass silently
try: HC.build({"rows": UND, "claim": "z2"}); ok(False, "the sabotage 'drop' on a certificate with no tree was silent")
except C.Refused as e: ok("TEST" in str(e), f"refused for another reason: {e}")
finally: HC.MUTANT.clear()
# THE PROBABILITY given the recorded outcomes (ZTL/lean/QZ26: `Cert.probability`, one number in every state of the knowledge)
# and THE ERASED RECORD (only the non-commutation is the kernel's: `Cert.erased_*`). The certificates above carry them
# already; here the numbers are compared with what is expected, and their own sabotages are sent to the kernel.
INS = [trow("z0", "Z", status="verified"), dict(trow("x1", "X", 1), record="inside"), trow("z2", "Z", 2)]
for label, rows_, claim_, want in (("three boxes: box 3", BOX, "b3", (1, 5)), ("three boxes: box 1", BOX, "b1", (1, 1)),
                                   ("three boxes: not box 1", BOX, "~b1", (0, 1)), ("z after x", UND, "z2", (1, 2)),
                                   ("z x z: the last z", SEQ3, "z3", (1, 2)), ("z x z: x and the last z", SEQ3, "x2 & z3", (1, 4))):
    c = HC.build({"rows": rows_, "claim": claim_}); pr = c.get("prob") or {}
    ok((pr.get("p"), pr.get("q")) == want, f"{label}: the probability in the certificate is {pr.get('p')}/{pr.get('q')}, expected {want[0]}/{want[1]}")
    text = HC.lean(c)
    ok("theorem probability" in text and "theorem recs_are" in text and "theorem sats_are" in text, f"{label}: the certificate has no probability theorem")
    # what the two computed walks MEAN is proved in the file itself (QZ26 v1.2), and the kernel prints each as axiom-free
    ok(all(f"theorem {t_} " in text and f"#print axioms Cert.{t_}" in text for t_ in ("recs_all", "recs_only", "recs_once", "sats_exactly", "sats_once")),
       f"{label}: the certificate does not PROVE which records its two lists hold")
    path = os.path.join(tmp, f"hp_{abs(hash((label, claim_))) % 10**8}.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(text)
    k = C.kernel_check(path)
    ok(k["ok"], f"{label}: the kernel refuses the certificate with the probability\n{k['output'][-600:]}")
    print(f"  probability {want[0]}/{want[1]} ({label}): {len(pr.get('rec') or [])} record(s), {len(pr.get('sat') or [])} for the claim, kernel {'ACCEPTED' if k['ok'] else 'REFUSED'} in {k['seconds']} s")
c = HC.build({"rows": INS, "claim": "z2"}); text = HC.lean(c)
ok(c["erased"] == [("x1", "z2")] and "theorem erased_" in text, f"a record kept inside: the certificate names {c['erased']}")
path = os.path.join(tmp, "h_erased.lean")
with open(path, "w", encoding="utf-8") as fh: fh.write(text)
k = C.kernel_check(path)
ok(k["ok"], f"a record kept inside: the kernel refuses the certificate\n{k['output'][-600:]}")
print(f"  a record kept inside, erased by the next measurement: non-commutation {'ACCEPTED' if k['ok'] else 'REFUSED'} in {k['seconds']} s")
for label, rows_, claim_, muts in (("three boxes b3", BOX, "b3", ("prob", "sat", "pchain")), ("z after x", UND, "z2", ("prob", "sat", "pchain")),
                                   ("three boxes not b1", BOX, "~b1", ("sat",)), ("two qubits, a commuting pair", COMM, "b", ("erased",))):
    for m in muts:
        HC.MUTANT.clear(); HC.MUTANT[m] = True
        try:
            c = HC.build({"rows": rows_, "claim": claim_}); text = HC.lean(c)
        except C.Refused as e:
            ok(False, f"sabotage {m!r} of {label}: stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: HC.MUTANT.clear()
        path = os.path.join(tmp, f"hpmut_{m}_{abs(hash(label)) % 10**6}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {m!r} of the probability / erased certificate ({label}) passed the kernel")
        print(f"  sabotage {m:8s} ({label}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
HC.MUTANT["erased"] = True                                    # where no two measurements commute the sabotage must say so
try: HC.build({"rows": UND, "claim": "z2"}); ok(False, "the sabotage 'erased' with no commuting pair was silent")
except C.Refused as e: ok("TEST" in str(e), f"refused for another reason: {e}")
finally: HC.MUTANT.clear()
for doc, why in (({"rows": BOX, "claim": "b1 & b2"}, "not a verdict about one record"),
                 ({"rows": [row("up", "Z", "verified"), row("x1", "X")], "claim": "up | x1"}, "no record of measurements"),
                 ({"rows": [trow("z0", "Z", status="verified")] + [trow(f"m{i_}", "X" if i_ % 2 else "Z", i_ + 1) for i_ in range(9)], "claim": "m0"}, "certificates up to")):
    try: HC.build(doc); ok(False, f"not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"refused for another reason: {e}")

# A MIXTURE (2026-12-17, qz_mcert.py): the components' certificates in one file, the witnesses of `undetermined` named,
# the weighted sum on integers. Both sides: every certificate passes the kernel, every sabotage is refused.
import qz_mcert as MC
def mrow(name, sub, at=None):
    r = {"name": name, "means": name, "subspace": sub, "status": "unverified"}
    if at is not None: r["at"] = at
    return r
def mix(*ws): return {"mixture": [{"weight": w_, "vector": v_} for w_, v_ in ws], "ground": "the-source"}
MDOCS = [  # (label, document, verdict, what the file must hold)
    ("the mixed qubit, z: witnesses a false and a true component",
     {"rows": [mrow("z", "1 0")], "claim": "z", "state": mix(("1/2", "1 0"), ("1/2", "0 1"))}, "undetermined", ["C2.not_claim", "C1.not_neg"]),
    ("a mixture inside the claim's subspace: every component",
     {"rows": [mrow("s", "1 0 0; 0 1 0")], "claim": "s", "state": mix(("1/4", "1 0 0"), ("3/4", "1 1 0"))}, "true", ["C1.verdict", "C2.verdict"]),
    ("its negation: false in every component",
     {"rows": [mrow("s", "1 0 0; 0 1 0")], "claim": "~s", "state": mix(("1/4", "1 0 0"), ("3/4", "1 1 0"))}, "false", ["C1.verdict", "C2.verdict"]),
    ("one undetermined component is both witnesses",
     {"rows": [mrow("z", "1 0")], "claim": "z", "state": mix(("1/3", "1 0"), ("2/3", "1 1"))}, "undetermined", ["C2.verdict"]),
    ("three components, the first two true: the witnesses are C3 and C1",
     {"rows": [mrow("s", "1 0 0; 0 1 0")], "claim": "s", "state": mix(("1/2", "1 0 0"), ("1/4", "0 1 0"), ("1/4", "0 0 1"))}, "undetermined", ["C3.not_claim", "C1.not_neg"]),
    ("a record on a mixture, with its probability 1/6",
     {"rows": [mrow("a", "1 0", 1), mrow("b", "1 1", 2)], "claim": "a & b", "state": mix(("1/3", "1 0"), ("2/3", "0 1"))}, "undetermined",
     ["C1.happens_yes", "C1.happens_no", "C1.probability", "C2.probability", "weighted_sum"]),
    ("a record certain in every component",
     {"rows": [mrow("a", "1 0", 1), mrow("b", "1 0", 2)], "claim": "a = b", "state": mix(("1/2", "1 0"), ("1/2", "3 4"))}, "true", ["C1.verdict", "C2.verdict"]),
]
with tempfile.TemporaryDirectory() as tmp:
    for i_, (label, doc, want, holds) in enumerate(MDOCS):
        try: m_ = MC.build(doc)
        except C.Refused as e: ok(False, f"mixture, {label}: refused ({e})"); continue
        text = MC.lean(m_); path = os.path.join(tmp, f"mix{i_}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(m_["verdict"] == want and k["ok"], f"mixture, {label}: verdict {m_['verdict']} (expected {want}), kernel {'ok' if k['ok'] else k['output'][:400]}")
        ok(all(f"#print axioms Cert.{h_}" in text for h_ in holds), f"mixture, {label}: the file does not name {holds}")
        print(f"  mixture: {label}: {m_['verdict']}, kernel {'CHECKED' if k['ok'] else 'NOT CHECKED'}  {k['seconds']} s")
    ok("weighted_sum : (1 * 1 * 3 + 2 * 0 * 6) * 6 = 1 * 18" in MC.lean(MC.build(MDOCS[5][1])), "the weighted sum is written on integers: 1/3 * 1/2 + 2/3 * 0 = 1/6")
    # the other side: a sabotage that REACHES the kernel must be refused by it
    for mut, idx in (("sum", 5), ("witness", 0), ("witness", 4)):
        MC.MUTANT.clear(); MC.MUTANT[mut] = True
        try: text = MC.lean(MC.build(MDOCS[idx][1]))
        except C.Refused as e:
            ok(False, f"sabotage {mut!r} of the mixture ({MDOCS[idx][0]}): stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: MC.MUTANT.clear()
        path = os.path.join(tmp, f"mixmut_{mut}_{idx}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {mut!r} of the mixture certificate ({MDOCS[idx][0]}) passed the kernel")
        print(f"  sabotage {mut:8s} (mixture, {MDOCS[idx][0][:40]}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
MC.MUTANT["drop"] = True                         # a `true` with one component's certificate left out: the builder must not write it
try: MC.build(MDOCS[1][1]); ok(False, "a verdict true with a component left out was written")
except C.Refused as e: ok("EVERY component" in str(e), f"refused for another reason: {e}")
finally: MC.MUTANT.clear()
for doc, why in (({"rows": [mrow("z", "1 0")], "claim": "z"}, "no `state`"),
                 ({"rows": [mrow("z", "1 0")], "claim": "z", "state": mix(("1/2", "1 0"), ("1/2", "1/2r2 1/2r2"))}, "component 2"),
                 ({"rows": [mrow("z", "1 0")], "claim": "z", "state": mix(("1/2", "1 0"), ("2/3", "0 1"))}, "no verdict on a mixture"),
                 ({"rows": [mrow("a", "1 0", 1)], "claim": "a", "state": mix(("1", "1 0")), "evolution": [{"after": "1/2", "unitary": "0 1; 1 0"}]}, "evolution")):
    try: MC.build(doc); ok(False, f"mixture certificate not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"mixture certificate refused for another reason ({why}): {e}")

# EVOLUTION BETWEEN MOMENTS (2026-12-17, qz_ecert.py): the record's certificate on the questions pulled back, and on
# integers: every step unitary, every pulled question = Wᵀ·O·W. Both sides.
import qz_ecert as EC
def erow(name, sub=None, at=None, status="unverified", obs=None):
    r = {"name": name, "means": name, "status": status}; r["observable" if obs else "subspace"] = obs or sub
    if at is not None: r["at"] = at
    if status == "verified": r["ground"] = "run-1"
    return r
def est(after, u): return {"after": after, "unitary": u, "ground": "the-table"}
ER_, ES_, ESW = "3/5 4/5; -4/5 3/5", "1 0; 0 0:1", "0 0 1; 0 1 0; 1 0 0"      # a rotation that is NOT symmetric; the phase gate; the bomb's exchange
EDOCS = [  # (label, document, verdict)
    ("a rotation, the question (3,4) after it", {"rows": [erow("st", "1 0", status="verified"), erow("c", "3 4", 2)], "claim": "c", "evolution": [est(1, ER_)]}, "undetermined"),
    ("a rotation, the question (3,-4): certain", {"rows": [erow("st", "1 0", status="verified"), erow("c", "3 -4", 2)], "claim": "c", "evolution": [est(1, ER_)]}, "true"),
    ("a rotation, the question (4,3): never", {"rows": [erow("st", "1 0", status="verified"), erow("c", "4 3", 2)], "claim": "c", "evolution": [est(1, ER_)]}, "false"),
    ("the bomb tester: D clicked, so the other arm", {"rows": [erow("pre", "1 1 0", status="verified"), erow("low", "0 1 0", 1), erow("D", "1 -1 0", 2, "verified")],
                                                    "claim": "low", "evolution": [est(1, ESW)]}, "true"),
    ("two steps that do not commute", {"rows": [erow("st", "1 0", status="verified"), erow("a", "1 0", 1), erow("c", "1 1", 3)], "claim": "a & c",
                                       "evolution": [est(1, ER_), est(2, ES_)]}, "undetermined"),
    ("Pauli questions through a step", {"rows": [erow("z1", at=1, obs="Z"), erow("x2", at=2, obs="X")], "claim": "x2 = z1", "evolution": [est(1, "0 1; 1 0")]}, "undetermined"),
    ("a step before the first question and one between", {"rows": [erow("st", "1 0", status="verified"), erow("a", "1 0", 1), erow("b", "3 4", 2)], "claim": "a | b",
                                                          "evolution": [est("1/2", ER_), est("3/2", ER_)]}, "undetermined"),
]
with tempfile.TemporaryDirectory() as tmp:
    for i_, (label, doc, want) in enumerate(EDOCS):
        try: m_ = EC.build(doc)
        except C.Refused as e: ok(False, f"evolution, {label}: refused ({e})"); continue
        text = EC.lean(m_); path = os.path.join(tmp, f"evo{i_}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(m_["verdict"] == want and k["ok"], f"evolution, {label}: verdict {m_['verdict']} (expected {want}), kernel {'ok' if k['ok'] else k['output'][:400]}")
        ok(all(f"#print axioms Cert.unitary_{s_['i']}" in text and f"#print axioms Cert.counitary_{s_['i']}" in text and f"#print axioms Cert.step_{s_['i']}" in text for s_ in m_["steps"]) and all(f"#print axioms Cert.pulled_{p_['node']}" in text and f"#print axioms Cert.orig_{p_['node']}" in text for p_ in m_["pulls"])
           and len(m_["pulls"]) >= 1, f"evolution, {label}: the file does not name every step and every pull-back")
        print(f"  evolution: {label}: {m_['verdict']}, {len(m_['steps'])} step(s), {len(m_['pulls'])} pulled, kernel {'CHECKED' if k['ok'] else 'NOT CHECKED'}  {k['seconds']} s")
    ok("def W_" in (t_ := EC.lean(EC.build(EDOCS[4][1]))) and "(zmm l U_2 U_1)" in t_, "two steps: W is the later step times the earlier one")
    # the other side: each sabotage REACHES the kernel and is refused there
    for mut, idx in (("transpose", 0), ("transpose", 4), ("order", 4), ("orig", 0), ("unitary", 0)):
        EC.MUTANT.clear(); EC.MUTANT[mut] = True
        try: text = EC.lean(EC.build(EDOCS[idx][1]))
        except C.Refused as e:
            ok(False, f"sabotage {mut!r} of the evolution ({EDOCS[idx][0]}): stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: EC.MUTANT.clear()
        path = os.path.join(tmp, f"evomut_{mut}_{idx}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {mut!r} of the evolution certificate ({EDOCS[idx][0]}) passed the kernel")
        print(f"  sabotage {mut:9s} (evolution, {EDOCS[idx][0][:36]}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
    # the transposition is INVISIBLE on a symmetric step (Logic2): on the bomb's exchange the same sabotage passes - which is why the rotation is here
    EC.MUTANT["transpose"] = True
    try: text = EC.lean(EC.build(EDOCS[3][1]))
    finally: EC.MUTANT.clear()
    path = os.path.join(tmp, "evomut_sym.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(text)
    ok(C.kernel_check(path)["ok"], "the transposition on a SYMMETRIC step should be invisible (it is the same matrix)")
for doc, why in (({"rows": [erow("st", "1 0", status="verified"), erow("c", "1 0", 2)], "claim": "c"}, "no `evolution`"),
                 ({"rows": [erow("st", "1 0", status="verified"), erow("c", "1 0", 2)], "claim": "c", "evolution": [est(1, "1/2r2 1/2r2; 1/2r2 -1/2r2")]}, "square roots"),
                 ({"rows": [erow("st", "1 0", status="verified"), erow("c", "1 0", 2)], "claim": "c", "evolution": [est(1, "1 1; 0 1")]}, "no record with evolution"),
                 ({"rows": [erow("c", "1 0", 2)], "claim": "c", "evolution": [est(1, ER_)], "state": {"mixture": [{"weight": "1", "vector": "1 0"}]}}, "beside a mixture")):
    try: EC.build(doc); ok(False, f"evolution certificate not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"evolution certificate refused for another reason ({why}): {e}")
try: HC.build(EDOCS[0][1]); ok(False, "qz_hcert took a document with evolution")
except C.Refused as e: ok("qz_ecert.py" in str(e), f"qz_hcert does not point to qz_ecert: {e}")

# A FUNCTIONAL FROM DATA AGAINST THE CLASSICAL RANGE (2026-12-17, qz_icert.py): the arithmetic of the interval on integers,
# the multiple of sigma certified (Logic2's catch), Hoeffding's width through a partial sum of exp. Both sides.
import qz_icert as IC
def irow(name, obs): return {"name": name, "means": name, "observable": obs, "status": "unverified"}
IR = [irow("x1", "XII"), irow("x2", "IXI"), irow("x3", "IIX"), irow("y1", "YII"), irow("y2", "IYI"), irow("y3", "IIY"),
      {"name": "ghz", "means": "ghz", "subspace": "1 0 0 0 0 0 0 1", "status": "verified", "ground": "run-1"}]
IF_ = "x1*x2*x3 - x1*y2*y3 - y1*x2*y3 - y1*y2*x3"; IT = ["x1*x2*x3", "x1*y2*y3", "y1*x2*y3", "y1*y2*x3"]
def iest(sig, rule="gaussian", cov=None, v=("0.94", "-0.94", "-0.94", "-0.94")):
    d_ = {"estimates": [dict({"term": t_, "value": v_, "ground": "record-1"}, **({"sigma": sig} if sig else {})) for t_, v_ in zip(IT, v)], "rule": rule}
    if cov: d_["covariance"] = cov
    return d_
def icnt(e1, o1, e2, o2):
    c_ = lambda ev, od: {"000": ev, "011": ev, "101": ev, "110": ev, "001": od, "010": od, "100": od, "111": od}
    return [{"measures": m_, "counts": k_, "ground": "job-1"} for m_, k_ in ((["x1", "x2", "x3"], c_(e1, o1)), (["x1", "y2", "y3"], c_(o2, e2)),
                                                                             (["y1", "x2", "y3"], c_(o2, e2)), (["y1", "y2", "x3"], c_(o2, e2)))]
def idoc(data, conf="0.99", f=IF_): return {"rows": IR, "claim": "x1 | ~x1", "functional": f, "data": data, "confidence": conf}
ICOV = [[("0.0004" if i_ == j_ else "0.0001") for j_ in range(4)] for i_ in range(4)]
IDOCS = [  # (label, document, verdict)
    ("Mermin from estimates, gaussian, no covariance", idoc(iest("0.02")), "above"),
    ("the same numbers by chebyshev: nothing shown", idoc(iest("0.05", "chebyshev")), "not shown"),
    ("chebyshev with small errors, 95%", idoc(iest("0.01", "chebyshev"), "0.95"), "above"),
    ("estimates with a covariance", idoc(iest(None, "gaussian", ICOV)), "above"),
    ("estimates below the minimum", idoc(iest("0.02", v=("-0.94", "0.94", "0.94", "0.94"))), "below"),
    ("Mermin from counts", idoc(icnt(240, 10, 240, 10)), "above"),
    ("counts that show nothing", idoc(icnt(130, 120, 130, 120)), "not shown"),
    ("counts, coefficients with denominators, 90%", idoc(icnt(245, 5, 245, 5), "90%", "1/2 x1*x2*x3 - 1/2 x1*y2*y3 - 1/2 y1*x2*y3 - 1/2 y1*y2*x3 + 1/3"), "above"),
]
with tempfile.TemporaryDirectory() as tmp:
    for i_, (label, doc, want) in enumerate(IDOCS):
        try: m_ = IC.build(doc)
        except C.Refused as e: ok(False, f"data, {label}: refused ({e})"); continue
        text = IC.lean(m_); path = os.path.join(tmp, f"iv{i_}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(m_["verdict"] == want and k["ok"], f"data, {label}: verdict {m_['verdict']} (expected {want}), kernel {'ok' if k['ok'] else k['output'][:400]}")
        need = ["estimate", "interval", "data_verdict", "classical"] + (["sigma", "quantile"] if m_["kind"] == "estimates" else ["halfwidth"] + [f"hoeffding_{e_['k']}" for e_ in m_["exps"]])
        ok(all(f"#print axioms Cert.{x_}\n" in text for x_ in need), f"data, {label}: the file does not name every step ({need})")
        print(f"  data: {label}: {m_['verdict']} at {m_['conf']}, [{float(m_['lo']):.4f}, {float(m_['hi']):.4f}], kernel {'CHECKED' if k['ok'] else 'NOT CHECKED'}  {k['seconds']} s")
    # the other side: each sabotage REACHES the kernel and is refused there
    for mut, idx in (("quantile", 0), ("quantile", 2), ("sigma", 0), ("sigma", 3), ("estimate", 0), ("compare", 0), ("compare", 1), ("compare", 4),
                     ("union", 5), ("mean", 5), ("compare", 6)):
        IC.MUTANT.clear(); IC.MUTANT[mut] = True
        try: text = IC.lean(IC.build(IDOCS[idx][1]))
        except C.Refused as e:
            ok(False, f"sabotage {mut!r} of the data certificate ({IDOCS[idx][0]}): stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: IC.MUTANT.clear()
        path = os.path.join(tmp, f"ivmut_{mut}_{idx}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        bad = [x_.split("'")[1] for x_ in k["output"].splitlines() if "error" in x_ and "Cert." in x_] if not k["ok"] else []
        ok(not k["ok"], f"sabotage {mut!r} of the data certificate ({IDOCS[idx][0]}) passed the kernel")
        print(f"  sabotage {mut:9s} (data, {IDOCS[idx][0][:40]}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
    # THE TABLE'S QUANTILE (2.5759 sigmas at 99%) is not the bound's: the kernel must refuse exactly `quantile` and keep the rest
    IC.MUTANT["quantile"] = True
    try: text = IC.lean(IC.build(IDOCS[0][1]))
    finally: IC.MUTANT.clear()
    path = os.path.join(tmp, "ivq.lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(text)
    k = C.kernel_check(path); held = [x_.split("'")[1] for x_ in k["output"].splitlines() if x_.startswith("'Cert.") and x_.endswith("does not depend on any axioms")]
    ok(not k["ok"] and "Cert.quantile" not in held and "Cert.estimate" in held and "Cert.sigma" in held,
       f"the table's quantile: the kernel should refuse `quantile` alone: {k['output'][:300]}")
for doc, why in ((dict(idoc(None)), "no `data`"),
                 ({"rows": IR, "claim": "x1 | ~x1", "functional": "x1*x2*x3", "confidence": "0.99",
                   "data": [{"measures": ["x1", "x2", "x3"], "counts": {"000": 50, "011": 50}, "ground": "j"}]}, None)):
    if why is None:
        r_ = IC.J.run(doc)["report"]["qz"]["functional"].get("data") or {}
        if "tautology" not in r_: continue
        why = "tautologies"
    doc = {k_: v_ for k_, v_ in doc.items() if v_ is not None}
    try: IC.build(doc); ok(False, f"data certificate not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"data certificate refused for another reason ({why}): {e}")

# COUNTED CLAIMS ABOUT A RECORD (2026-12-17, qz_ncert.py): each claim's own record certificate (its probability), and on
# integers Hoeffding's width with the union bound, the interval of the counts, and where the probability lies. Both sides.
import qz_ncert as NC
def nrow(name, sub, at=None, status="unverified"):
    r_ = {"name": name, "means": name, "subspace": sub, "status": status}
    if at is not None: r_["at"] = at
    if status == "verified": r_["ground"] = "prepared"
    return r_
NAB = [nrow("st", "1 2 0", status="verified"), nrow("a", "1 0 0", 1), nrow("b", "1 1 0", 2)]          # a asked first: P(a & ~b) = 1/10
NBA = [nrow("st", "1 2 0", status="verified"), nrow("b", "1 1 0", 1), nrow("a", "1 0 0", 2)]          # b asked first: P(a & ~b) = 1/20
def ndoc(rows_, hc, **kw): return dict({"rows": rows_, "claim": "a", "history_counts": [{"claim": c_, "counts": k_, "ground": "survey-1"} for c_, k_ in hc]}, **kw)
NDOCS = [  # (label, document, verdict)
    ("two counted claims agree", ndoc(NAB, [("a & ~b", "100/1000"), ("a & b", "105/1000")]), "agrees"),
    ("counts far above the probability", ndoc(NAB, [("a & ~b", "300/1000")]), "conflict"),
    ("the order of the questions decides", ndoc(NBA, [("a & ~b", "2000/20000")]), "conflict"),
    ("the same counts in the other order agree", ndoc(NAB, [("a & ~b", "2000/20000")]), "agrees"),
    ("the interval cut at 0", ndoc(NAB, [("a & ~b", "1/2000")]), "conflict"),
    ("one claim inside, one apart, 95%", ndoc(NAB, [("a & ~b", "100/1000"), ("a & b", "400/1000")], confidence="0.95"), "conflict"),
]
with tempfile.TemporaryDirectory() as tmp:
    for i_, (label, doc, want) in enumerate(NDOCS):
        try: m_ = NC.build(doc)
        except C.Refused as e: ok(False, f"counted claims, {label}: refused ({e})"); continue
        text = NC.lean(m_); path = os.path.join(tmp, f"nc{i_}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(m_["verdict"] == want and k["ok"], f"counted claims, {label}: verdict {m_['verdict']} (expected {want}), kernel {'ok' if k['ok'] else k['output'][:400]}")
        ok(all(f"#print axioms Cert.hoeffding_{x_['i']}\n" in text and f"#print axioms Cert.interval_{x_['i']}\n" in text and f"#print axioms Cert.N{x_['i']}.probability" in text
               and f"#print axioms Cert.{'inside' if x_['inside'] else 'apart'}_{x_['i']}\n" in text for x_ in m_["claims"]), f"counted claims, {label}: the file does not name every step")
        print(f"  counted claims: {label}: {m_['verdict']} at {m_['conf']}, kernel {'CHECKED' if k['ok'] else 'NOT CHECKED'}  {k['seconds']} s")
    for mut, idx in (("union", 0), ("interval", 0), ("side", 0), ("side", 1), ("side", 4), ("interval", 2)):
        NC.MUTANT.clear(); NC.MUTANT[mut] = True
        try: text = NC.lean(NC.build(NDOCS[idx][1]))
        except C.Refused as e:
            ok(False, f"sabotage {mut!r} of the counted claims ({NDOCS[idx][0]}): stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: NC.MUTANT.clear()
        path = os.path.join(tmp, f"ncmut_{mut}_{idx}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {mut!r} of the counted-claims certificate ({NDOCS[idx][0]}) passed the kernel")
        print(f"  sabotage {mut:9s} (counted claims, {NDOCS[idx][0][:36]}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
for doc, why in (({"rows": NAB, "claim": "a"}, "no `history_counts`"),
                 (ndoc([nrow("a", "1 0 0", 1), nrow("b", "1 1 0", 2)], [("a & ~b", "100/1000")]), "not certified")):
    try: NC.build(doc); ok(False, f"counted-claims certificate not refused: {why}")
    except C.Refused as e: ok(why in str(e) or "no single exact probability" in str(e), f"counted-claims certificate refused for another reason ({why}): {e}")

# THE ARITHMETIC OF AN ENTANGLEMENT WITNESS (2026-12-17, qz_wcert.py): the witness is a linear functional of published
# estimates - the same lines as qz_icert's - and the high end of its interval against 0. Peres' criterion is NOT here.
import qz_wcert as WC
from fractions import Fraction as Fr
def wdoc(vals, sig="0.001", rule="gaussian", **kw):
    e_ = dict({"estimates": [{"term": t_, "value": v_, "sigma": sig, "ground": "rec"} for t_, v_ in vals.items()], "rule": rule}, **kw)
    return {"rows": [irow("z1", "ZI"), irow("z2", "IZ")], "claim": "z1 | ~z1", "entanglement": e_}
wern = lambda p_: {"XX": str(-Fr(p_)), "YY": str(-Fr(p_)), "ZZ": str(-Fr(p_))}
WDOCS = [  # (label, document, verdict)
    # (2026-12-20) the vector is NAMED by the document: only such a vector earns the level, and only it is certified
    ("the Werner state at 0.34", wdoc(wern("0.34"), witness=[1, 0, 0, 1]), "entangled"),
    ("the Werner state at 0.33: below the threshold", wdoc(wern("0.33"), witness=[1, 0, 0, 1]), "not shown"),
    ("a singlet with wide errors", wdoc(wern("0.9"), "0.03", witness=[1, 0, 0, 1]), "entangled"),
    ("the same by chebyshev", wdoc(wern("0.9"), "0.01", "chebyshev", witness=[1, 0, 0, 1]), "entangled"),
    ("wide errors, no vector named: not shown", wdoc(wern("0.4"), "0.05"), "not shown"),
    ("another Bell state, another vector", wdoc({"XX": "0.9", "YY": "-0.9", "ZZ": "0.9"}, "0.03", witness=[0, 1, -1, 0]), "entangled"),
]
with tempfile.TemporaryDirectory() as tmp:
    for i_, (label, doc, want) in enumerate(WDOCS):
        try: m_ = WC.build(doc)
        except C.Refused as e: ok(False, f"witness, {label}: refused ({e})"); continue
        text = WC.lean(m_); path = os.path.join(tmp, f"wc{i_}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(m_["verdict"] == want and k["ok"], f"witness, {label}: verdict {m_['verdict']} (expected {want}), kernel {'ok' if k['ok'] else k['output'][:400]}")
        ok(all(f"#print axioms Cert.{x_}\n" in text for x_ in ("estimate", "sigma", "quantile", "interval", "witness_verdict")) and "Peres" in text and "NOT a theorem" in text,
           f"witness, {label}: the file does not name every step, or does not say what it is not")
        print(f"  witness: {label}: {m_['verdict']} at {m_['conf']}, [{float(m_['lo']):.4f}, {float(m_['hi']):.4f}], kernel {'CHECKED' if k['ok'] else 'NOT CHECKED'}  {k['seconds']} s")
    for where, mut, idx in ((WC, "verdict", 0), (WC, "verdict", 1), (IC, "quantile", 0), (IC, "quantile", 3), (IC, "sigma", 2), (IC, "estimate", 5)):
        where.MUTANT.clear(); where.MUTANT[mut] = True
        try: text = WC.lean(WC.build(WDOCS[idx][1]))
        except C.Refused as e:
            ok(False, f"sabotage {mut!r} of the witness ({WDOCS[idx][0]}): stopped in the builder ({e}) - it never reached the kernel"); continue
        finally: where.MUTANT.clear()
        path = os.path.join(tmp, f"wcmut_{mut}_{idx}.lean")
        with open(path, "w", encoding="utf-8") as fh: fh.write(text)
        k = C.kernel_check(path)
        ok(not k["ok"], f"sabotage {mut!r} of the witness certificate ({WDOCS[idx][0]}) passed the kernel")
        print(f"  sabotage {mut:9s} (witness, {WDOCS[idx][0][:36]}): {'refused' if not k['ok'] else 'PASSED (!)'}  {k['seconds']} s")
for doc, why in (({"rows": [irow("z1", "ZI")], "claim": "z1 | ~z1"}, "no `entanglement`"),
                 (wdoc({"XX": "0.9"}), "not certified"),
                 (wdoc(wern("0.34")), "no level holds")):
    try: WC.build(doc); ok(False, f"witness certificate not refused: {why}")
    except C.Refused as e: ok(why in str(e), f"witness certificate refused for another reason ({why}): {e}")

for n in sorted(times): print(f"  MEASURED kernel time, real dimension {n}: {min(times[n])} - {max(times[n])} s over {len(times[n])} certificates")
print(f"{n_ok[0] - len(bad)}/{n_ok[0]} checks" + ("" if not bad else f"  RED: {len(bad)}"))
print("QZ-CERT GREEN" if not bad else "QZ-CERT RED")
sys.exit(1 if bad else 0)
