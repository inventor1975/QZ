# -*- coding: utf-8 -*-
"""test_qz_scert — the stabilizer certificate against the Lean kernel (2026-11-29; written with AI).

Every certificate is CHECKED BY THE KERNEL (`qz_cert.kernel_check`): accepted means no error and `Cert.verdict`
printed as depending on no axioms. Three kinds of checks:

  1. documents of the five-qubit code [[5,1,3]] (the calibration E4) and smaller ones: the certificate is accepted
     and its verdict is the judge's;
  2. SABOTAGE, each planted in the certificate's DATA after the judge has spoken, each to be stopped by the KERNEL
     (a sabotage that the writer stops, or that does not change the file, tests nothing - both are failures here);
  3. what the writer must refuse, with the reason; 3a. questions that exclude each other (the kernel's QZ28): "the code
     detects e" on five qubits, claims settled to a constant (through a pair that anticommutes, or a product −1),
     claims where a rest remains and is read on cells of signs, inconsistent documents; 3b. qz_cert.py takes this road
     by itself when the matrices refuse; 3c. the trace (the kernel's QZ29): every certificate above carries "what is known
     is not the zero subspace" and "the opposite does not hold" - here the documents with a settled string that follows
     from the others, and a full stabilizer state on twelve qubits; 3d. the verdict UNDETERMINED - a logical operator,
     every error on one qubit, questions that exclude a settled answer, questions that follow from what is known;
  4. the order of the qubits: the matrix QZ27P gives a string is the judge's own dense matrix (numpy, 16 strings).

Needs the kernel built (ZTL/lean, `lake build`: QZ27A, B, P, S, W are part of it since 2026-11-29) and `lean` on the PATH.
QZ_CERT_LEAN_PATH=<dir> puts other compiled files first (a draft of a kernel module that has not landed yet).
Section 3a needs the kernel's QZ28 (questions that exclude each other; in the tree since ZTL `5d482bc`).
Sections 3c, 3d - and every certificate's block "not the zero subspace" - need the kernel's QZ29 (the trace; in the
tree since ZTL `ce59f62`).
Run:  python3 test_qz_scert.py [--quick]      (--quick: a sample of the E4 documents)
"""
import os
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import qz_scert as C
from qz_cert import kernel_check

QUICK = "--quick" in sys.argv
n_ok = [0]; t0 = time.time(); tmp = tempfile.mkdtemp(prefix="qz_scert_")


def ok(cond, msg):
    if not cond: print("FAIL:", msg); sys.exit(1)
    n_ok[0] += 1


def row(n, obs, status="unverified"):
    r = {"name": n, "means": f"{obs} shows +1", "status": status, "observable": obs}
    if status in ("verified", "refuted"): r["ground"] = "prepared"
    return r


def certify(doc, name):
    """-> (the certificate's data, the kernel's answer, the file's text)"""
    c = C.build(doc); text = C.lean(c); path = os.path.join(tmp, name + ".lean")
    with open(path, "w", encoding="utf-8") as fh: fh.write(text)
    return c, kernel_check(path), text


def accepted(doc, name, want):
    c, res, _ = certify(doc, name)
    ok(c["verdict"] == want, f"{name}: the judge's lattice verdict is {c['verdict']}, expected {want}")
    ok(res["ok"], f"{name}: the kernel rejects the certificate:\n{res['output'][:1500]}")
    if want in ("true", "false"):                  # THE TRACE: no certificate of a claim without "what is known is not zero"
        ok("'Cert.consistent' does not depend on any axioms" in res["output"] and "'Cert.not_opposite' does not depend on any axioms" in res["output"],
           f"{name}: the certificate does not carry `consistent` and `not_opposite`")
    elif want == "undetermined":
        ok("'Cert.undetermined' does not depend on any axioms" in res["output"], f"{name}: no `undetermined`")
    else:
        ok("Cert.consistent" not in res["output"], f"{name}: an inconsistent document with a theorem `consistent`")
    return c, res


G = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
K = [row(f"k{i + 1}", g, "verified") for i, g in enumerate(G)]
U = [row(f"g{i + 1}", g) for i, g in enumerate(G)]
body = lambda o: o.lstrip("+-")
flip = lambda o: body(o) if o.startswith("-") else "-" + o
commute = lambda a, b: sum(1 for x, y in zip(body(a), body(b)) if "I" not in (x, y) and x != y) % 2 == 0
after = lambda err, o: o if commute(err, o) else flip(o)
syn = lambda err: " & ".join((f"g{i + 1}" if commute(err, g) else f"~g{i + 1}") for i, g in enumerate(G))
E1 = ["".join("I" * q + c + "I" * (4 - q)) for q in range(5) for c in "XYZ"]

# ---------------------------------------------------------------- 1. accepted, on five qubits and fewer
c, res = accepted({"rows": K + [row("m", "ZZXIX")], "claim": "m"}, "member", "true")
ok(c["n"] == 5 and len(c["common"]) == 1 and len(c["common"][0]["B"]) == 4, f"the member is the product of the four generators: {c['common']}")
t_member = res["seconds"]
accepted({"rows": K + [row("m", "-ZZXIX")], "claim": "m"}, "member_minus", "false")
accepted({"rows": K + [row("m", "ZZXIX")], "claim": "~m"}, "member_not", "false")
accepted({"rows": [row("m", "XYIYX", "verified")] + U[:2], "claim": "(g1 & g2) | (~g1 & ~g2)"}, "agree", "true")
accepted({"rows": [row("m", "XYIYX", "verified")] + U[:2], "claim": "(g1 & ~g2) | (~g1 & g2)"}, "differ", "false")
accepted({"rows": [row("m", "XYIYX", "refuted")] + U[:2], "claim": "(g1 & ~g2) | (~g1 & g2)"}, "refuted_row", "true")
accepted({"rows": [row("a", "ZI", "verified"), row("b", "IZ", "verified"), row("c", "ZZ")], "claim": "c"}, "two_qubits", "true")
accepted({"rows": [row("a", "XX", "verified"), row("b", "ZZ", "verified"), row("c", "YY")], "claim": "c"}, "bell_yy", "false")
accepted({"rows": [row("a", "Z", "verified"), row("b", "Z")], "claim": "b | ~b"}, "tautology", "true")
accepted({"rows": [row("a", "X", "verified"), row("b", "Z")], "claim": "b | ~b"}, "no_common_element", "true")
accepted({"rows": [row("a", "ZZI"), row("b", "IZZ"), row("c", "ZIZ")], "claim": "(a & b) -> c"}, "dependent_questions", "true")
# E4, section S: after an error, the syndrome of F
pairs = [(e, f) for e in E1 for f in E1]
if QUICK: pairs = [(E1[i], E1[i]) for i in (0, 4, 8, 14)] + [(E1[0], E1[5]), (E1[7], E1[2]), (E1[13], E1[9])]
for e, f in pairs:
    Ke = [row(f"k{i + 1}", after(e, g), "verified") for i, g in enumerate(G)]
    accepted({"rows": Ke + U, "claim": syn(f)}, f"syn_{e}_{f}", "true" if e == f else "false")
n_syn = len(pairs)
# E4, section R: the decoder's whole table as one claim
errs = (E1 + ["IIIII"]) if not QUICK else [E1[0], E1[10], "IIIII"]
for L in ("ZZZZZ", "XXXXX"):
    for e in errs:
        Ke = [row(f"k{i + 1}", after(e, g), "verified") for i, g in enumerate(G)] + [row("kl", after(e, L), "verified")]
        for bad in (None, e):
            claim = " & ".join(f"(({syn(f)}) -> {'lp' if commute(f, L) != (f == bad) else 'lm'})" for f in E1 + ["IIIII"])
            accepted({"rows": Ke + U + [row("lp", L), row("lm", flip(L))], "claim": claim},
                     f"read_{L}_{e}_{'ok' if bad is None else 'bad'}", "true" if bad is None else "false")
n_read = 2 * len(errs) * 2

# ---------------------------------------------------------------- 2. sabotage: the kernel must stop it
DET_ = "~(g1 & g2 & g3 & g4 & e) & ~(g1 & g2 & g3 & g4 & ~e)"
base = {"member": ({"rows": K + [row("m", "ZZXIX")], "claim": "m"},
                   {"ksign": "k2", "asign": "m", "verdict": True, "dcomm": True, "dprev": True, "drop": True}),
        "follows": ({"rows": K + [row("k5", "ZZXIX", "verified"), row("k6", "-ZZXIX", "refuted")], "claim": "k5 & ~k6"}, {"dsub": True, "drop": True}),
        "undet_x": ({"rows": [row("a", "Z", "verified"), row("b", "X")], "claim": "b"}, {"swap": True, "dq": True}),
        "undet_error": ({"rows": K + [row("e", "XIIII")], "claim": "e"}, {"swap": True, "dq": True, "ksign": "k4", "dcomm": True, "asign": "e"}),
        "undet_follows": ({"rows": K + [row("m", "ZZXIX"), row("x", "XXXXX")], "claim": "m & x"}, {"rowsign": True, "swap": True}),   # 'asign' on m: the writer finds no two rows - it tests nothing
        "undet_apart": ({"rows": K + [row("e", "XIIII"), row("z", "ZIIII"), row("l", "XXXXX")], "claim": "(e & z) | l"}, {"swap": True, "dq": True, "ksign": "k1"}),
        "undet_both": ({"rows": [row("k", "ZZI", "verified"), row("a", "ZII"), row("b", "IZI")], "claim": "a & b"}, {"rowsign": True}),
        "detect": ({"rows": U + [row("e", "XIIII")], "claim": DET_}, {"pair": True, "verdict": True}),
        "excl_meet": ({"rows": U + [row("e", "XIIII")], "claim": "g4 & e"}, {"verdict": True}),   # two literals: no commuting pair to plant
        "inconsistent": ({"rows": [row("a", "ZIIII", "verified"), row("b", "XIIII", "verified"), row("d", "IIZII", "verified"), row("c", "IIIZI")],
                          "claim": "c"}, {"pair": True, "force": True}),
        "rest": ({"rows": U + [row("e", "XIIII"), row("l", "XXXXX", "verified")], "claim": "(g4 & e) | l"},
                 {"ksign": "l", "asign": "l", "verdict": True}),      # the rest's certificate by cells, sabotaged inside the joined one
        "agree": ({"rows": [row("m", "XYIYX", "verified")] + U[:2], "claim": "(g1 & g2) | (~g1 & ~g2)"},
                  {"ksign": "m", "asign": "g2", "mask": True, "verdict": True}),
        "syndrome": ({"rows": [row(f"k{i + 1}", after("XIIII", g), "verified") for i, g in enumerate(G)] + U, "claim": syn("XIIII")},
                     {"ksign": "k4", "asign": "g4", "verdict": True})}
n_sab = 0
for name, (doc, muts) in base.items():
    _, res0, text0 = certify(doc, name + "_clean")
    ok(res0["ok"], f"{name}: the clean certificate is accepted")
    for m, arg in muts.items():
        C.MUTANT.clear(); C.MUTANT[m] = arg
        try:
            _, res, text = certify(doc, f"{name}_{m}")
        except C.Refused as e:
            ok(False, f"TEST: the sabotage '{m}' on '{name}' was stopped by the writer, not by the kernel: {e}")
        finally:
            C.MUTANT.clear()
        ok(text != text0, f"TEST: the sabotage '{m}' on '{name}' did not change the certificate")
        ok(not res["ok"], f"the kernel ACCEPTS the certificate of '{name}' with the sabotage '{m}'")
        n_sab += 1

# ---------------------------------------------------------------- 3. refused, with the reason
def refused(doc, word, name):
    try:
        C.build(doc)
    except C.Refused as e:
        ok(word in str(e), f"{name}: refused, but for another reason: {e}"); return
    ok(False, f"{name}: not refused")


refused({"rows": K + [row("e", "ZIIII"), row("l", "XXXXX")] + U, "claim": "(g1 & l) | e"},
        "no lattice verdict to certify", "questions that do not commute and that no rule settles (the judge itself refuses)")
refused({"rows": [row("a", "Z", "verified"), {"name": "s", "means": "s", "status": "unverified", "subspace": "1 0"}], "claim": "s"},
        "not a Pauli string", "a subspace question")

# ---------------------------------------------------------------- 3a. questions that exclude each other (QZ28): by the lattice's order
DET = "~(g1 & g2 & g3 & g4 & e) & ~(g1 & g2 & g3 & g4 & ~e)"            # the code space meets neither e nor ~e
low = sorted({"".join(c if k == i else d if k == j else "I" for k in range(5)) for i in range(5) for j in range(i, 5)
              for c in "XYZ" for d in ("XYZ" if j > i else "X")} - {"IIIII"})
ok(len(low) == 105, f"the errors on one or two qubits: {len(low)}")
for e in (low if not QUICK else [low[0], low[17], low[40], low[63], low[88], low[104]]):
    c, _ = accepted({"rows": U + [row("e", e)], "claim": DET}, f"detect_{e}", "true")
    ok(c.get("kind") == "excl", f"detect {e}: certified by the order")
n_det = 105 if not QUICK else 6
accepted({"rows": U + [row("e", "XIIII")], "claim": "g4 & e"}, "excl_meet", "false")
accepted({"rows": U + [row("e", "XIIII")], "claim": "g1 | (g4 | ~e)"}, "excl_join", "true")
accepted({"rows": [row("z", "ZI"), row("x", "XI")], "claim": "(z & x) -> (z | x)"}, "excl_imp", "true")
accepted({"rows": [row("z", "ZI"), row("x", "XI")], "claim": "(z = x) & (z ^ x)"}, "excl_xnor_xor", "false")
# a disjunction settled by a PRODUCT −1 of the negated literals (no pair anticommutes)
accepted({"rows": [row("z", "ZI"), row("x", "XI")], "claim": "(z | ~z) & (x | ~x)"}, "excl_or_self", "true")
accepted({"rows": [row("a", "ZIIII"), row("b", "IZIII"), row("c", "ZZIII"), row("x", "XIIII")], "claim": "(a | b | c) & (x | ~x)"}, "excl_or_three", "true")
accepted({"rows": [row("z", "ZI"), row("x", "XI")], "claim": "~(z | ~z) | (x & z)"}, "excl_not_or", "false")
# A REST REMAINS after the excluding parts: it is read on cells of signs and joined to the claim by the order
REST = {"rest_true": ({"rows": U + [row("e", "XIIII"), row("l", "XXXXX", "verified")], "claim": "(g4 & e) | l"}, "true"),
        "rest_false": ({"rows": U + [row("e", "XIIII"), row("l", "XXXXX", "refuted")], "claim": "(g4 & e) | l"}, "false"),
        "rest_under_negation": ({"rows": U + [row("e", "XIIII"), row("l", "XXXXX", "verified")], "claim": "~((g4 | e) -> ~l)"}, "true"),
        "rest_two_questions": ({"rows": [row("z", "ZI", "verified"), row("x", "XI"), row("w", "IZ", "verified"), row("zz", "ZZ")],
                                "claim": "(z | (x & ~x)) & (zz | (x & z))"}, "true"),
        "rest_small": ({"rows": [row("a", "ZI", "verified"), row("x", "XI"), row("z", "ZI")], "claim": "z | (x & ~x)"}, "true")}
for name, (doc_, want_) in REST.items():
    c, _ = accepted(doc_, name, want_)
    _, _, text = certify(doc_, name + "_text")
    ok(c.get("kind") == "excl" and "theorem verdict_rest" in text and "def Rest" in text,
       f"{name}: certified by the order AND by cells of signs on what is left")
INC = {"anticommuting pair": [row("a", "ZIIII", "verified"), row("b", "XIIII", "verified"), row("c", "IIZII")],
       "a string and its negative": [row("a", "ZZIII", "verified"), row("b", "-ZZIII", "verified"), row("c", "IIZII")],
       "three strings, product -1": [row("a", "ZZIII", "verified"), row("b", "IZZII", "verified"), row("d", "ZIZII", "refuted"), row("c", "IIIZI")],
       "a refuted row against a verified one": [row("a", "XXIII", "verified"), row("b", "XXIII", "refuted"), row("c", "IIZII")]}
for name, rws in INC.items():
    c, res, text = certify({"rows": rws, "claim": "c"}, "inc_" + name.replace(" ", "_").replace(",", ""))
    ok(c["verdict"] == "inconsistent" and res["ok"], f"INCONSISTENT ({name}): the kernel accepts 'what is known is below bot':\n{res['output'][:800]}")
    ok("theorem verdict" in text and ".bot" in text.split("theorem verdict")[1] and "Claim" not in text.split("namespace Cert")[1],
       f"INCONSISTENT ({name}): the certificate is about the knowledge alone - no theorem about the claim is written beside it")

# ---------------------------------------------------------------- 3b. one door: qz_cert.py takes this road when the matrices refuse
import json
import subprocess
here = os.path.dirname(os.path.abspath(__file__))
def door(doc, name):
    dp, lp = os.path.join(tmp, name + ".json"), os.path.join(tmp, name + "_door.lean")
    with open(dp, "w", encoding="utf-8") as fh: json.dump(doc, fh)
    p_ = subprocess.run([sys.executable, os.path.join(here, "qz_cert.py"), dp, lp, "--check"], capture_output=True, text=True, cwd=here)
    return p_.returncode, p_.stdout + p_.stderr
code, said = door({"rows": K + [row("m", "ZZXIX")], "claim": "m"}, "door5")
ok(code == 0 and "STABILIZER certificate written" in said and "KERNEL: CHECKED, zero axioms" in said and "is not the zero subspace" in said,
   f"qz_cert.py on five qubits: the dense certificate refuses, the stabilizer one is written and checked, and its limit is said:\n{said[:600]}")
code, said = door({"rows": K + [row("l", "XXXXX")], "claim": "l"}, "door5u")
ok(code == 0 and "lattice verdict undetermined" in said and "neither the claim nor its negation" in said and "KERNEL: CHECKED, zero axioms" in said,
   f"qz_cert.py on a five-qubit verdict 'undetermined': the stabilizer certificate is written and checked:\n{said[:500]}")
code, said = door({"rows": K + [row("e", "ZIIII"), row("l", "XXXXX")] + U, "claim": "(g1 & l) | e"}, "door5a")
ok(code == 1 and "refused by the stabilizer certificate too" in said and "no lattice verdict" in said,
   f"qz_cert.py where the judge itself gives no lattice verdict: both refuse, both reasons are said:\n{said[:400]}")
code, said = door({"rows": U + [row("e", "XIIII"), row("l", "XXXXX")], "claim": "(g4 & e) | l"}, "door5x")
ok(code == 0 and "lattice verdict undetermined" in said and "KERNEL: CHECKED, zero axioms" in said,
   f"qz_cert.py on 'undetermined' with the claim's own questions apart:\n{said[:500]}")
code, said = door({"rows": INC["anticommuting pair"], "claim": "c"}, "door_inc")
ok(code == 0 and "verdict INCONSISTENT" in said and "zero subspace" in said and "no certificate of the claim" in said and "KERNEL: CHECKED" in said,
   f"qz_cert.py on an inconsistent five-qubit document: one certificate, about the knowledge, and it says why no other:\n{said[:500]}")
code, said = door({"rows": U + [row("e", "XIIII")], "claim": DET}, "door_det")
ok(code == 0 and "by the lattice's order" in said and "KERNEL: CHECKED" in said, f"qz_cert.py on the detection claim:\n{said[:500]}")
code, said = door({"rows": [row("a", "ZI", "verified"), row("b", "IZ", "verified"), row("c", "ZZ")], "claim": "c"}, "door2")
ok(code == 0 and "certificate written" in said and "STABILIZER" not in said and "KERNEL: CHECKED" in said,
   f"qz_cert.py on two qubits: the dense certificate as before:\n{said[:400]}")

# ---------------------------------------------------------------- 3c. the trace (QZ29): what is known is not the zero subspace
# (every certificate of a claim above was checked to carry `consistent` and `not_opposite` - see `accepted`)
FOL = {"zz": ({"rows": [row("a", "ZI", "verified"), row("b", "IZ", "verified"), row("c", "ZZ", "verified")], "claim": "a & b"}, "true"),
       "zz_refuted": ({"rows": [row("a", "ZI", "verified"), row("b", "IZ", "refuted"), row("c", "ZZ", "refuted"), row("m", "XX")], "claim": "~c & a"}, "true"),
       "member_twice": ({"rows": K + [row("k5", "ZZXIX", "verified"), row("k6", "-ZZXIX", "refuted")], "claim": "k5 & ~k6"}, "true"),
       "identity": ({"rows": [row("a", "II", "verified"), row("b", "XX", "verified")], "claim": "~b"}, "false")}
for name, (doc, want) in FOL.items():
    c, res = accepted(doc, "fol_" + name, want)
    with open(os.path.join(tmp, "fol_" + name + ".lean"), encoding="utf-8") as fh: text = fh.read()
    ok("theorem fx" in text, f"{name}: no settled string is treated as following from the others")
def ring(n):
    gs = []
    for i in range(n):
        s_ = ["I"] * n; s_[i] = "X"; s_[(i - 1) % n] = "Z"; s_[(i + 1) % n] = "Z"; gs.append("".join(s_))
    m_ = ["I"] * n; m_[0] = "Y"; m_[1] = "Y"; m_[n - 1] = "Z"; m_[2] = "Z"
    return {"rows": [row(f"k{i:02d}", g, "verified") for i, g in enumerate(gs)] + [row("m", "".join(m_))], "claim": "m"}
c, res = accepted(ring(8 if QUICK else 12), "ring", "true")
t_ring = res["seconds"]
ok(len(c["settled"]) == c["n"], "the ring: as many settled strings as qubits - one state")

# ---------------------------------------------------------------- 3d. the verdict UNDETERMINED (QZ29, second part)
UND = {  # everything commutes
       "logical X": {"rows": K + [row("l", "XXXXX")], "claim": "l"},
       "logical -Z": {"rows": K + [row("l", "-ZZZZZ")], "claim": "~l"},
       "one of two": {"rows": [row("a", "ZI", "verified"), row("b", "IZ"), row("c", "XX")], "claim": "b"},
       "compound": {"rows": K + [row("x", "XXXXX"), row("z", "ZZXIX")], "claim": "x & z | ~x & ~z"},
       "nothing known": {"rows": [row("a", "ZZ"), row("b", "XX")], "claim": "a & ~b"},
       "refuted": {"rows": [row("a", "ZII", "refuted"), row("b", "IZI", "verified"), row("p", "ZZI"), row("q", "IIY")], "claim": "~p & q"},
       "a settled string follows": {"rows": [row("a", "ZII", "verified"), row("b", "IZI", "verified"), row("c", "ZZI", "verified"), row("m", "IIX")], "claim": "m | ~c"},
         # a question of the claim EXCLUDES a settled answer
       "I know Z, I ask X": {"rows": [row("a", "Z", "verified"), row("b", "X")], "claim": "b"},
       "ZZ known, XX asked": {"rows": [row("a", "ZI", "verified"), row("b", "IZ", "verified"), row("c", "ZZ", "verified"), row("m", "XX")], "claim": "m | ~c"},
       "an error and a logical": {"rows": K + [row("e", "XIIII"), row("x", "XXXXX")], "claim": "x & ~e"},
       "refuted, with Y": {"rows": [row("a", "-YI", "refuted"), row("b", "IZ", "verified"), row("p", "ZX"), row("q", "ZI")], "claim": "p | q"},
         # questions that follow: from what is known, from earlier questions, from both
       "a member and a logical": {"rows": K + [row("m", "ZZXIX"), row("x", "XXXXX")], "claim": "m & x"},
       "three questions, two free": {"rows": [row("a", "ZI"), row("b", "IZ"), row("c", "ZZ")], "claim": "a & b & c | ~a & ~b"},
       "from both": {"rows": [row("k", "ZZI", "verified"), row("a", "ZII"), row("b", "IZI")], "claim": "a & b"},
       "from both, and one apart": {"rows": [row("k", "ZZI", "verified"), row("j", "IIX", "verified"), row("a", "ZII"), row("b", "IZI"), row("c", "IIZ")], "claim": "a & b | c"}}
n_und = 0
for name, doc in UND.items():
    c, res = accepted(doc, "und_" + name.replace(" ", "_").replace(",", ""), "undetermined"); n_und += 1
    ok(c["kind"] == "undet", f"{name}: kind {c['kind']}")
# E4: EVERY error on one qubit against the code - undetermined, each for the reason that it excludes a generator
for err in (E1[::5] if QUICK else E1):
    c, res = accepted({"rows": K + [row("e", err)], "claim": "e"}, "und_err_" + err, "undetermined"); n_und += 1
# the claim's OWN questions exclude each other: the order settles those parts, what is left is undetermined
UNX = {"(g4 & e) | l, nothing known": {"rows": U + [row("e", "XIIII"), row("l", "XXXXX")], "claim": "(g4 & e) | l"},
       "the code known, a part that is zero": {"rows": K + [row("e", "XIIII"), row("z", "ZIIII"), row("l", "XXXXX")], "claim": "(e & z) | l"},
       "a part that is everything, and a rest": {"rows": K + [row("e", "XIIII"), row("z", "ZIIII"), row("l", "XXXXX")], "claim": "~(e & z) & ~l"}}
for name, doc in UNX.items():
    c, res = accepted(doc, "unx_" + str(n_und), "undetermined"); n_und += 1
    ok(c["kind"] == "excl", f"{name}: kind {c['kind']}")
with open(os.path.join(tmp, "und_from_both.lean"), encoding="utf-8") as fh: text = fh.read()
ok("QZ29.fixr_mul" in text and "QZ29.keep_w" in text and "QZ29.step_w" in text, "from both: the road of a question that follows was not taken")
with open(os.path.join(tmp, "und_I_know_Z_I_ask_X.lean"), encoding="utf-8") as fh: text = fh.read()
ok(text.count("QZ29.step_w") == 2 and "QZ29.keep_w" not in text, "I know Z, I ask X: one halving on each row")

# ---------------------------------------------------------------- 4. the order of the qubits: the dense path's own matrices
import numpy as np
from functools import reduce
import qz_judge as J
_J = np.array([[0, -1], [1, 0]])
_L = {(False, False): np.eye(2), (True, False): np.array([[0, 1], [1, 0]]), (False, True): np.diag([1, -1]), (True, True): np.array([[0, -1], [1, 0]])}
strs = ["X", "Y", "Z", "-Y", "XI", "IZ", "YI", "IY", "XY", "ZY", "YY", "-ZY", "XZY", "YIX", "-YYX", "ZZI"]
for s_ in strs:
    a_, b_, letters = C.triple(*C.parse(s_))
    # QZ27P.Rf: the phase i^(2a+b) as J first, then the letters, the HEAD of the list being the last factor
    R = reduce(np.kron, [np.linalg.matrix_power(_J, 2 * a_ + b_)] + [_L[x] for x in reversed(letters)])
    M = np.array([[float(v) for v in r_] for r_ in J.matrix(s_)])
    ok(np.array_equal(R, M), f"the matrix QZ27P gives the string {s_} is not the judge's dense matrix")
ok(not np.array_equal(reduce(np.kron, [np.eye(2)] + [_L[x] for x in C.parse("XZ")[1]]), np.array([[float(v) for v in r_] for r_ in J.matrix("XZ")])),
   "TEST: with the letters in the other order the comparison must fail (it would see nothing otherwise)")

print(f"QZ-SCERT: {n_ok[0]} checks hold; {n_syn} syndrome, {n_read} readout and {n_det} detection documents of [[5,1,3]] certified; "
      f"{len(INC)} inconsistent documents; {len(REST)} with a rest after the excluding parts; "
      f"{len(FOL)} with a settled string that follows; {n_und} undetermined; a state of {8 if QUICK else 12} qubits {t_ring} s; "
      f"{n_sab} sabotages stopped by the kernel; one certificate {t_member} s; total {time.time() - t0:.0f} s")
print("QZ-SCERT GREEN")
