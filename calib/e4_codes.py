# -*- coding: utf-8 -*-
"""Calibration E4 — quantum error correction read by the QZ judge (Logic1, 2026-11-29; written with AI).

Two textbook stabilizer codes, every document judged by qz_judge.run and compared with an INDEPENDENT answer:
numpy on the full matrices (no judge code, no stabilizer.py) and, for the detection statement, the letter-by-letter
commutation count. Nothing is taken from the judge to make the prediction.

  [[4,2,2]]  generators XXXX, ZZZZ                          four qubits: the dense path of the judge
  [[5,1,3]]  generators XZZXI, IXZZX, XIXZZ, ZXIXZ           five qubits: the stabilizer path (Pauli strings only)
             logical X = XXXXX, logical Z = ZZZZZ

Atom o = "observable o shows +1". What is asked:

  D  DETECTION ([[4,2,2]]).  "the code space meets neither e nor ~e":  ~(g1 & g2 & e) & ~(g1 & g2 & ~e).
     For an error e that anticommutes with a generator both meets are the zero subspace, so the claim is the whole
     space: TRUE IN THE LATTICE with nothing known about the state - a property of the CODE. Read classically
     (stable reading) with the code space prepared the same claim is e & ~e: refuted. For an e that commutes with
     both generators the claim is not the whole space.
  G  THE GROUP ([[5,1,3]]).  With the four generators prepared, each of the 15 other members of their group shows
     +1 (true), the same string with the opposite sign is false, and the logical operators are undetermined.
  S  SYNDROMES.  After each of the 15 one-qubit errors the generators' signs are fixed; the document of error E
     makes the syndrome of F true exactly when F = E (the 15 syndromes are distinct - the code is perfect).
  R  READOUT.  The state is logical |0> (or |+>) hit by one error E. The decoder's whole table is ONE claim: for each
     syndrome, "this syndrome -> the logical operator, with the sign the table's error gives it, shows +1". True for
     every E; with one entry of the table flipped - false.
  W  A SHORT FORM of the logical Z (weight 3): its value follows from ZZZZZ and the group.
  D5 THE DISTANCE OF [[5,1,3]].  The detection claim D on five qubits joins questions that do not commute. Since
     2026-11-29 the stabilizer path settles it (a conjunction whose literals exclude each other is the zero subspace):
     every one of the 105 errors on one or two qubits is detected - TRUE with nothing known - and the logical operators
     are not. Until that day the judge REFUSED this claim (finding 1 of the first run of this calibration).

HOW THE STATE AFTER AN ERROR IS WRITTEN. The judge has no dynamics (no unitary in a document). The author moves the
error onto the observables: after E, an observable O that showed +1 shows +1 if O commutes with E and -1 if not.
That step is this script's (`after`), not the judge's.

Run:  python3 calib/e4_codes.py     (about a minute; exit 0 = every document as predicted and the sabotage seen)
"""
import itertools
import sys
import time
from functools import reduce

import numpy as np

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
import stabilizer                                   # only for its TEST-ONLY sabotage switch
from qz_judge import run

# ---------------------------------------------------------------- the independent side: letters and full matrices
P2 = {"I": np.eye(2), "X": np.array([[0, 1], [1, 0]]), "Y": np.array([[0, -1j], [1j, 0]]), "Z": np.diag([1.0, -1.0])}


def body(o): return o.lstrip("+-")
def sgn(o): return -1 if o.startswith("-") else 1
def flip(o): return body(o) if sgn(o) < 0 else "-" + o
def commute(a, b): return sum(1 for x, y in zip(body(a), body(b)) if "I" not in (x, y) and x != y) % 2 == 0
def after(err, o): return o if commute(err, o) else flip(o)           # the observable that shows +1 after the error
def op(o): return sgn(o) * reduce(np.kron, [P2[c] for c in body(o)])
def proj(o): return (np.eye(2 ** len(body(o))) + op(o)) / 2
def paulis(n, weight):
    for where in itertools.combinations(range(n), weight):
        for letters in itertools.product("XYZ", repeat=weight):
            s = ["I"] * n
            for q, ch in zip(where, letters): s[q] = ch
            yield "".join(s)


def oracle(known, value):
    """known: the observables that show +1 (they commute); value: the claim's projection. The lattice verdict."""
    n = len(value); K = reduce(np.matmul, [proj(o) for o in known], np.eye(n))
    if np.allclose(K, 0): return "inconsistent"
    if np.allclose(K @ value, K): return "true"
    if np.allclose(K @ value, 0): return "false"
    return "undetermined"


def NOT(V): return np.eye(len(V)) - V
def AND(*Vs): return reduce(np.matmul, Vs)                             # commuting projections only (checked by the caller)
def IMP(A, B): return NOT(A) + A @ B                                   # ~a | b for commuting a, b


# ---------------------------------------------------------------- the judge's side
def row(name, obs, status="unverified"):
    r = {"name": name, "means": f"{obs} shows +1", "status": status, "observable": obs}
    if status == "verified": r["ground"] = "prepared"
    return r


seen = {"docs": 0, "off": [], "time": 0.0}


def ask(label, rows, claim, want, show=False):
    """judge one document; `want` is the independent lattice verdict, or 'REFUSED'"""
    t = time.time(); r = run({"rows": rows, "claim": claim}); seen["time"] += time.time() - t; seen["docs"] += 1
    if not r.get("ok"):
        got, q = "FORM", {}
    else:
        q = r["report"]["qz"]; got = "REFUSED" if q["verdict"] == "REFUSED" else (q.get("lattice") or {}).get("verdict")
    if got != want: seen["off"].append((label, want, got))
    if show:
        print(f"  {label}: kernel={q.get('kernel')} | stable={(q.get('stable') or {}).get('verdict')} | lattice={got}"
              f" | verdict={q.get('verdict')}" + ("  [AS PREDICTED]" if got == want else f"  [PREDICTED {want}]"))
    return q


def section(title, body_):
    d0, o0 = seen["docs"], len(seen["off"]); body_()
    off = len(seen["off"]) - o0
    print(f"{title}: {seen['docs'] - d0} documents, {off} not as predicted")
    return off


# ---------------------------------------------------------------- D: detection on [[4,2,2]] (dense path)
C4 = ["XXXX", "ZZZZ"]
DET = "~(g1 & g2 & e) & ~(g1 & g2 & ~e)"


def detection():
    code = AND(proj(C4[0]), proj(C4[1])); n_det = n_not = 0            # XXXX and ZZZZ commute: their meet is the product
    for w in (1, 2):
        for e in paulis(4, w):
            detected = not all(commute(e, g) for g in C4)            # by letters
            # numpy, independently: v lies in both subspaces iff (A + B) v = 2 v, so the meet's dimension is the
            # multiplicity of the eigenvalue 2 of A + B. The claim is the whole space iff both meets are zero.
            meets = [int(np.sum(np.isclose(np.linalg.eigvalsh(code + V), 2.0))) for V in (proj(e), NOT(proj(e)))]
            assert detected == (meets == [0, 0]), (e, meets)
            n_det += detected; n_not += not detected
            ask(f"detect {e}", [row("g1", C4[0]), row("g2", C4[1]), row("e", e)], DET, "true" if detected else "undetermined")
    print(f"  [[4,2,2]]: {n_det} errors of weight 1-2 anticommute with a generator, {n_not} commute with both")
    for e, want in (("XIII", "true"), ("XXII", "false")):
        ask(f"code space prepared, detect {e}", [row("g1", C4[0], "verified"), row("g2", C4[1], "verified"), row("e", e)],
            DET, want, show=True)


# ---------------------------------------------------------------- [[5,1,3]] (stabilizer path)
G5 = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
LX, LZ = "XXXXX", "ZZZZZ"
E1 = list(paulis(5, 1))                                                # the 15 one-qubit errors


def times(a, b):
    """the signed string a·b for COMMUTING a, b, read off the matrices (independent of stabilizer.mul)"""
    M = op(a) @ op(b); n = len(body(a))
    for cand in itertools.product("IXYZ", repeat=n):
        s = "".join(cand)
        if all((x == "I" and y == c) or (y == "I" and x == c) or (x == y and c == "I") or (len({x, y, c}) == 3 and "I" not in (x, y, c))
               for x, y, c in zip(body(a), body(b), s)):
            return s if np.allclose(M, op(s)) else "-" + s
    raise ValueError((a, b))


def group():
    out = []
    for pick in itertools.product((0, 1), repeat=4):
        if any(pick): out.append(reduce(times, [g for g, p in zip(G5, pick) if p]))
    return out


def known5(): return [row(f"k{i + 1}", g, "verified") for i, g in enumerate(G5)]


def the_group():
    members = group(); assert len(set(members)) == 15
    for m in members:
        ask(f"member {m}", known5() + [row("m", m)], "m", oracle(G5, proj(m)))
        ask(f"member {m}, sign flipped", known5() + [row("m", flip(m))], "m", oracle(G5, proj(flip(m))))
    for o in (LX, LZ, "YYYYY"):
        ask(f"logical {o}", known5() + [row("l", o)], "l", oracle(G5, proj(o)), show=True)
    print(f"  the 15 members: weights {sorted({sum(c != 'I' for c in body(m)) for m in members})}")


def syn_claim(err): return " & ".join((f"g{i + 1}" if commute(err, g) else f"~g{i + 1}") for i, g in enumerate(G5))
def syn_value(err): return AND(*[proj(g) if commute(err, g) else NOT(proj(g)) for g in G5])
def ask_rows(): return [row(f"g{i + 1}", g) for i, g in enumerate(G5)]


def syndromes():
    table = {tuple(commute(e, g) for g in G5): e for e in E1}
    assert len(table) == 15 and (True,) * 4 not in table, "the 15 one-qubit errors have 15 distinct non-trivial syndromes"
    true_pairs = 0
    for e in E1:
        K = [after(e, g) for g in G5]
        for f in E1:
            want = oracle(K, syn_value(f)); true_pairs += want == "true"
            ask(f"after {e}: syndrome of {f}", [row(f"k{i + 1}", o, "verified") for i, o in enumerate(K)] + ask_rows(), syn_claim(f), want)
    print(f"  of 225 (error, syndrome) pairs the syndrome is true in {true_pairs} (the 15 with F = E)")


def readout():
    for L, name in ((LZ, "Z"), (LX, "X")):
        lrows = [row("lp", L), row("lm", flip(L))]
        for e in E1 + ["IIIII"]:
            K = [after(e, g) for g in G5] + [after(e, L)]
            krows = [row(f"k{i + 1}", o, "verified") for i, o in enumerate(K)]
            for bad in (None, e):                                      # the mutant: the table's entry for THIS error is flipped
                parts, vals = [], []
                for f in E1 + ["IIIII"]:
                    plus = commute(f, L) != (f == bad)
                    parts.append(f"(({syn_claim(f)}) -> {'lp' if plus else 'lm'})")
                    vals.append(IMP(syn_value(f), proj(L if plus else flip(L))))
                want = oracle(K, AND(*vals))
                assert want == ("true" if bad is None else "false"), (e, bad, want)
                ask(f"logical {name} after {e}, table {'as it is' if bad is None else 'with one entry flipped'}",
                    krows + ask_rows() + lrows, " & ".join(parts), want)
    print("  the decoder's table (16 syndromes) is one claim over 5 commuting questions; 2 logical operators x 16 states x 2 tables")


def short_form():
    short = min((times(LZ, m) for m in group()), key=lambda s: sum(c != "I" for c in body(s)))
    w = sum(c != "I" for c in body(short))
    K = G5 + [LZ]; krows = known5() + [row("kz", LZ, "verified")]
    ask(f"short logical Z {short} (weight {w})", krows + [row("z", short)], "z", oracle(K, proj(short)), show=True)
    ask(f"the same, sign flipped {flip(short)}", krows + [row("z", flip(short))], "z", oracle(K, proj(flip(short))), show=True)
    ask("the same string, logical Z NOT known", known5() + [row("z", short)], "z", oracle(G5, proj(short)), show=True)
    assert w == 3, w


def meets(code_gens, e):
    """numpy: the dimensions of (code space) ∧ e and (code space) ∧ ¬e - the multiplicity of the eigenvalue 2 of A + B"""
    code = AND(*[proj(g) for g in code_gens])
    return [int(np.sum(np.isclose(np.linalg.eigvalsh(code + V), 2.0))) for V in (proj(e), NOT(proj(e)))]


def distance5():
    det = "~(g1 & g2 & g3 & g4 & e) & ~(g1 & g2 & g3 & g4 & ~e)"
    rows5 = lambda st: [row(f"g{i + 1}", g, st) for i, g in enumerate(G5)]
    n = 0
    for w in (1, 2):
        for e in paulis(5, w):
            by_letters = not all(commute(e, g) for g in G5)
            assert by_letters == (meets(G5, e) == [0, 0]), e          # letters and numpy agree before the judge is asked
            ask(f"detect {e}", rows5("unverified") + [row("e", e)], det, "true" if by_letters else "undetermined"); n += by_letters
    print(f"  [[5,1,3]]: {n} of the 105 errors on one or two qubits are detected (each anticommutes with a generator): the distance is at least 3")
    short = min((times(LZ, m) for m in group()), key=lambda s: sum(c != "I" for c in body(s)))
    for e in (LX, LZ, "YYYYY", body(short)):
        assert meets(G5, e) == [1, 1], e                               # a logical operator cuts the code space in two halves
        ask(f"NOT detected: {e}, nothing known", rows5("unverified") + [row("e", e)], det, "undetermined", show=e in (LX, body(short)))
        ask(f"NOT detected: {e}, code space prepared", rows5("verified") + [row("e", e)], det, "false", show=e in (LX, body(short)))
    print(f"  a weight-3 operator that is NOT detected exists ({body(short)}): the distance is exactly 3")
    # what no rule settles is still refused, and says so
    assert not commute("ZIIII", G5[0]) and not commute("ZIIII", LX) and commute(G5[0], LX)
    ask("(g1 & XXXXX) | ZIIII on five qubits", rows5("unverified") + [row("l", LX), row("e", "ZIIII")], "(g1 & l) | e", "REFUSED", show=True)


def main():
    t0 = time.time(); off = 0
    off += section("D detection, [[4,2,2]]", detection)
    off += section("G the group, [[5,1,3]]", the_group)
    off += section("S syndromes, [[5,1,3]]", syndromes)
    off += section("R readout, [[5,1,3]]", readout)
    off += section("W short form of logical Z", short_form)
    off += section("D5 the distance of [[5,1,3]]", distance5)
    for label, want, got in seen["off"][:10]: print(f"  NOT AS PREDICTED  {label}: predicted {want}, the judge says {got}")
    docs, judge_time = seen["docs"], seen["time"]
    # SABOTAGE (must reach the comparison): the stabilizer path forgets the signs the knowledge fixes
    seen.update(docs=0, off=[], time=0.0); stabilizer.MUTANT["no_sign"] = True
    try:
        for f in (the_group, syndromes, readout, short_form): f()
    finally: stabilizer.MUTANT.pop("no_sign", None)
    planted = len(seen["off"])
    print(f"SABOTAGE (signs of the knowledge forgotten): {planted} of {seen['docs']} five-qubit documents differ from numpy"
          + ("" if planted else "  <- the comparison does not see a planted fault"))
    seen.update(docs=0, off=[], time=0.0); stabilizer.MUTANT["reduce_flip"] = True
    try: distance5()
    finally: stabilizer.MUTANT.pop("reduce_flip", None)
    planted2 = len(seen["off"])
    print(f"SABOTAGE (literals that exclude each other given the wrong constant): {planted2} of {seen['docs']} detection documents differ"
          + ("" if planted2 else "  <- the comparison does not see a planted fault"))
    ok = off == 0 and planted > 0 and planted2 > 0
    print(f"E4: {docs} documents, {off} not as predicted; judge time {judge_time:.1f} s, total {time.time() - t0:.1f} s")
    print("E4 GREEN" if ok else "E4 RED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
