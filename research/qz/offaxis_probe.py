# -*- coding: utf-8 -*-
"""QZ probe 9 (2026-11-27, written with AI): the same checks with questions that are NOT along the axes.

Every census so far asked "up along Z" and "up along X": probabilities 0, 1/2, 1 and their products. Here the second
question on each qubit is a tilted one with rational amplitudes - on qubit 1 "along (3, 4)/5", on qubit 2 "along
(5, 12)/13" - so the probabilities are 9/25, 16/25, 25/169, 144/169 and their products. The atoms keep their names
(x1, x2 now mean the tilted questions); z and the tilted question of one qubit still cannot be asked together.

Re-run with these atoms: the degree probe (the kernel's range against the true probability, one context / across) and
the splits probe (theorem 4's condition against the stable reading). Nothing is assumed about the outcome.

MEASURED 2026-11-27 (22 states, 3244 formulas, 71368 cases):
  kernel degree, one context       inside 23320, OUTSIDE 0     (mean width 0.076)
  kernel degree, across contexts   inside 38510, OUTSIDE 9538  (0.115)     shortest: z1 & x1 in |00>, range [9/25, 9/25], true P = 0
  order-only range                 OUTSIDE 0 everywhere        (0.442 / 0.418)
  splits probe (77856 cases): the forbidden cell (splits, stable reading wrong) is 0; all 160 undue stable verdicts lie
  where the state does not split - the same counts as along the axes, as the lattice is the same.
"""
import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import two_qubit_probe as t

def tilt():
    E = t.E
    t.ATOM["x1"] = t.rref([[3, 0, 4, 0], [0, 3, 0, 4]])            # (3|0> + 4|1>) on qubit 1, anything on qubit 2
    t.ATOM["x2"] = t.rref([[5, 12, 0, 0], [0, 0, 5, 12]])          # (5|0> + 12|1>) on qubit 2
    for u in t.ATOM:                                               # the physics of the new atoms, checked the same way
        for v in t.ATOM:
            P, Q = t.ATOM[u], t.ATOM[v]
            dist = t.meet(P, t.join(Q, t.comp(Q))) == t.join(t.meet(P, Q), t.meet(P, t.comp(Q)))
            assert dist == t.compatible(u, v), (u, v)

def states():
    import itertools
    from degree_probe import kron
    q1 = ([1, 0], [0, 1], [3, 4], [4, -3]); q2 = ([1, 0], [0, 1], [5, 12], [12, -5])
    for a, b in itertools.product(q1, q2): yield "product", kron(a, b)
    for v in ([1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]): yield "Bell", v
    yield "tilted", kron([1, 2], [2, 3]); yield "tilted", kron([2, 1], [1, 5])

if __name__ == "__main__":
    tilt()
    import degree_probe, splits_probe
    degree_probe.states = states
    print("=== degree probe, tilted questions"); degree_probe.main()
    print("\n=== splits probe, tilted questions"); splits_probe.main()
