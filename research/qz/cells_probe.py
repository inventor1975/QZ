# -*- coding: utf-8 -*-
"""QZ probe 12 (2026-11-27, written with AI): theorem 6 (QZ6.lean) in numbers - is the formula's probability the
classical one over the cells?

For a state and a formula, the cells are the meets of one literal per atom of the formula; the "joint distribution"
gives each world the exact Born probability of its cell. Checked on the two-qubit census (22 states, 3244 formulas):
  the weights add up to 1,  each atom's marginal is its Born probability,  and the weight of the worlds where the
  formula is classically true equals the Born probability of the formula's subspace.
Theorem 6 says all three hold inside one context. Nothing is assumed about what happens across contexts.

MEASURED 2026-11-27 (22 states, 3244 formulas, 71368 cases):
  one context       a joint distribution with the true mass: 23320 of 23320
  across contexts   the weights do not even add up to 1:     48048 of 48048   (the cells of two questions that cannot
                    be asked together are empty: z1 & x1 in |00> has four empty cells)
"""
import sys, itertools, collections
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import mo2_probe as m, two_qubit_probe as t
from born_probe import born
from degree_probe import states, classical

def main():
    F = t.formulas(2); Q = {f: t.q(f) for f in F}; full = t.rref(t.E)
    tab = collections.Counter(); ex = {}
    for kind, psi in states():
        cellp = {}
        for f in F:
            at = tuple(sorted(m.atoms(f)))
            one = all(t.compatible(u, v) for u in at for v in at)
            if at not in cellp:
                ws = {}
                for bits in itertools.product((True, False), repeat=len(at)):
                    c = full
                    for a, b in zip(at, bits): c = t.meet(c, t.ATOM[a] if b else t.comp(t.ATOM[a]))
                    ws[bits] = born(c, psi)
                cellp[at] = ws
            ws = cellp[at]
            total = sum(ws.values()) == 1
            marg = all(sum(p for bits, p in ws.items() if bits[i]) == born(t.ATOM[a], psi) for i, a in enumerate(at))
            mass = sum(p for bits, p in ws.items() if classical(f, dict(zip(at, bits)))) == born(Q[f], psi)
            key = ("one context" if one else "across contexts",
                   "a joint distribution with the true mass" if (total and marg and mass) else
                   "weights do not add up to 1" if not total else "a marginal is wrong" if not marg else "the mass is wrong")
            tab[key] += 1; ex.setdefault(key, f"{m.text(f)}  state {kind} {psi}")
    for cls in ("one context", "across contexts"):
        print(cls)
        for key in sorted(k for k in tab if k[0] == cls): print(f"   {key[1]:42s} {tab[key]:6d}   e.g. {ex[key]}")
    assert all(k[1].startswith("a joint") for k in tab if k[0] == "one context")

if __name__ == "__main__":
    main()
