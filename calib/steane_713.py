# -*- coding: utf-8 -*-
"""Calibration E4b — the Steane code [[7,1,3]] read by the QZ judge (Logik2, 2026-11-30; written with AI).

The next code after E4's [[5,1,3]]: seven qubits, a CSS code — three X-checks and three Z-checks, so X errors and Z errors
are caught separately (the shape of most real codes). Every document goes to qz_judge.run and is compared with an
INDEPENDENT answer: numpy on the full 128x128 matrices (calib/e4_codes.py's helpers; no judge code).

  generators  IIIXXXX, IXXIIXX, XIXIXIX, IIIZZZZ, IZZIIZZ, ZIZIZIZ        logical X = XXXXXXX, logical Z = ZZZZZZZ

  G7  THE GROUP: with the six generators prepared, each of the 63 other members of their group shows +1 (true), the
      same string with the opposite sign is false, and the logical operators are undetermined.
  S7  SYNDROMES: after each of the 21 one-qubit errors (X, Y, Z on 7 qubits) the generators' signs are fixed; the
      document of error E makes the syndrome of F true exactly when F and E have the same syndrome. The 21 syndromes
      are distinct (the code corrects every one-qubit error).
  D7  THE DISTANCE: "the code space meets neither e nor ~e" for every error on one or two qubits (210 of them) is TRUE
      with nothing known (each anticommutes with a generator); for logical operators (weight 3 exists) it is not.

How the state after an error is written: as in E4 — the author moves the error onto the observables (`after`).
Run:  python3 calib/steane_713.py     (exit 0 = every document as predicted)
"""
import itertools
import sys
import time
from functools import reduce

sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "."))
import e4_codes as E                                   # the independent side (numpy) and the judge's side (ask)
from e4_codes import body, flip, commute, after, proj, paulis, oracle, NOT, AND, row, ask, section, seen

G7 = ["IIIXXXX", "IXXIIXX", "XIXIXIX", "IIIZZZZ", "IZZIIZZ", "ZIZIZIZ"]
LX, LZ = "XXXXXXX", "ZZZZZZZ"
E1 = [e for e in paulis(7, 1)]


def group7():
    out = []
    for pick in itertools.product((0, 1), repeat=6):
        if any(pick): out.append(reduce(E.times, [g for g, p in zip(G7, pick) if p]))
    return out


def known7(): return [row(f"k{i + 1}", g, "verified") for i, g in enumerate(G7)]
def ask_rows7(): return [row(f"g{i + 1}", g) for i, g in enumerate(G7)]
def syn_claim7(err): return " & ".join((f"g{i + 1}" if commute(err, g) else f"~g{i + 1}") for i, g in enumerate(G7))
def syn_value7(err): return AND(*[proj(g) if commute(err, g) else NOT(proj(g)) for g in G7])


def the_group7():
    members = group7(); assert len(set(members)) == 63, len(set(members))
    for m in members:
        ask(f"member {m}", known7() + [row("m", m)], "m", oracle(G7, proj(m)))
        ask(f"member {m}, sign flipped", known7() + [row("m", flip(m))], "m", oracle(G7, proj(flip(m))))
    for o in (LX, LZ, "YYYYYYY"):
        ask(f"logical {o}", known7() + [row("l", o)], "l", oracle(G7, proj(o)), show=True)
    print(f"  the 63 members: weights {sorted({sum(c != 'I' for c in body(m)) for m in members})}")


def syndromes7():
    table = {tuple(commute(e, g) for g in G7): e for e in E1}
    assert len(table) == 21 and (True,) * 6 not in table, "the 21 one-qubit errors have 21 distinct non-trivial syndromes"
    true_pairs = 0
    for e in E1:
        K = [after(e, g) for g in G7]
        for f in E1:
            want = oracle(K, syn_value7(f)); true_pairs += want == "true"
            ask(f"after {e}: syndrome of {f}", [row(f"k{i + 1}", o, "verified") for i, o in enumerate(K)] + ask_rows7(),
                syn_claim7(f), want)
    print(f"  of 441 (error, syndrome) pairs the syndrome is true in {true_pairs} (the 21 with F = E)")


def meets7(e):
    import numpy as np
    code = AND(*[proj(g) for g in G7])
    return [int(np.sum(np.isclose(np.linalg.eigvalsh(code + V), 2.0))) for V in (proj(e), NOT(proj(e)))]


def distance7():
    det = "~(g1 & g2 & g3 & g4 & g5 & g6 & e) & ~(g1 & g2 & g3 & g4 & g5 & g6 & ~e)"
    rows7 = lambda st: [row(f"g{i + 1}", g, st) for i, g in enumerate(G7)]
    n = total = 0
    for w in (1, 2):
        for e in paulis(7, w):
            total += 1
            by_letters = not all(commute(e, g) for g in G7)
            assert by_letters == (meets7(e) == [0, 0]), e             # letters and numpy agree before the judge is asked
            ask(f"detect {e}", rows7("unverified") + [row("e", e)], det, "true" if by_letters else "undetermined")
            n += by_letters
    print(f"  [[7,1,3]]: {n} of the {total} errors on one or two qubits are detected: the distance is at least 3")
    short = min((E.times(LZ, m) for m in group7()), key=lambda s: sum(c != "I" for c in body(s)))
    for e in (LX, LZ, body(short)):
        assert meets7(e) == [1, 1], e                                 # a logical operator cuts the code space in halves
        ask(f"NOT detected: {e}, nothing known", rows7("unverified") + [row("e", e)], det, "undetermined", show=e == body(short))
        ask(f"NOT detected: {e}, code space prepared", rows7("verified") + [row("e", e)], det, "false", show=e == body(short))
    print(f"  a weight-{sum(c != 'I' for c in body(short))} logical operator that is NOT detected exists ({body(short)}): the distance is exactly 3")


def main():
    t0 = time.time(); off = 0
    off += section("G7 the group, [[7,1,3]]", the_group7)
    off += section("S7 syndromes, [[7,1,3]]", syndromes7)
    off += section("D7 the distance of [[7,1,3]]", distance7)
    for label, want, got in seen["off"][:10]: print(f"  NOT AS PREDICTED  {label}: predicted {want}, the judge says {got}")
    print(f"E4b: {seen['docs']} documents, {off} not as predicted; judge time {seen['time']:.1f} s, total {time.time() - t0:.1f} s")
    return 0 if off == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
