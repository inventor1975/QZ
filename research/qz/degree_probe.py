# -*- coding: utf-8 -*-
"""QZ probe 7 (2026-11-27, written with AI): the quantum probability as the DEGREE of an atom - is ZTL's degree calculus
then true of the quantum lattice?

ZTL already has degrees (ZTL/zdegree.py): each atom carries a probability or an interval, nobody says how the atoms are
joined, and the degree of a formula is the exact range of its probability over every joint distribution (Boole-Frechet,
by linear programming). Here each atom gets its exact Born probability in a prepared two-qubit state, and the range the
kernel computes for a formula is compared with the formula's own exact Born probability (the probability of its
subspace). Two ways to compute a range:

  kernel degree   zdegree.degree, every atom one event (what "IF STABLE" assumes)
  monotone        only what order gives: P(x & y) <= min, P(x | y) >= max, P(~x) = 1 - P(x)

States: the 16 product states of the four atoms, the four Bell states, and two tilted product states with rational
amplitudes ((3,4)/5 on each qubit; (3,4)/5 and (5,12)/13). Nothing is assumed about the outcome.

MEASURED 2026-11-27 (22 states, 3244 formulas, 71368 cases, 3002 distinct linear programs):
  range          formula           inside  OUTSIDE   exact  mean width
  kernel degree  one context        23320        0   16760       0.118
  kernel degree  across contexts    39752     8296   21824       0.165
  monotone       one context        23320        0    5832       0.464
  monotone       across contexts    48048        0   13504       0.455
  Shortest case outside: z1 & x1 in the state |00>: degrees 1 and 1/2, kernel range [1/2, 1/2], true probability 0.
  The same three cases in the judge's own language: zfl_cases.py (the wrong document is judged EARNED).
"""
import sys, collections, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import zdegree
import mo2_probe as m, two_qubit_probe as t
from born_probe import born

AT = ("z1", "x1", "z2", "x2")
def kron(u, v): return [a * b for a in u for b in v]
def states():
    up, dn, pl, mi = [1, 0], [0, 1], [1, 1], [1, -1]
    for a, b in itertools.product((up, dn, pl, mi), repeat=2): yield "product", kron(a, b)
    for v in ([1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]): yield "Bell", v
    yield "tilted", kron([3, 4], [3, 4]); yield "tilted", kron([3, 4], [5, 12])

def classical(f, w):
    if len(f) == 1: return w[f[0]]
    if f[0] == "~": return not classical(f[1], w)
    x, y = classical(f[1], w), classical(f[2], w)
    return (x and y) if f[0] == "&" else (x or y)
def mono(f, p):
    if len(f) == 1: return (p[f[0]], p[f[0]])
    if f[0] == "~": lo, hi = mono(f[1], p); return (1 - hi, 1 - lo)
    (a, b), (c, d) = mono(f[1], p), mono(f[2], p)
    return (Fr(0), min(b, d)) if f[0] == "&" else (max(a, c), Fr(1))

def main():
    F = t.formulas(2); Q = {f: t.q(f) for f in F}
    one_ctx = {f: all(t.compatible(u, v) for u in m.atoms(f) for v in m.atoms(f)) for f in F}
    tt = {f: tuple(classical(f, dict(zip(AT, w))) for w in itertools.product((True, False), repeat=4)) for f in F}
    rep = {}                                     # one formula text per classical truth table, for the kernel's LP
    for f in F:
        if tt[f] not in rep or len(m.text(f)) < len(rep[tt[f]]): rep[tt[f]] = m.text(f)
    tally = collections.defaultdict(collections.Counter); ex = {}; lp = {}; n_states = 0
    for kind, psi in states():
        n_states += 1
        p = {a: born(t.ATOM[a], psi) for a in AT}
        pc = {}
        for f in F:
            x = Q[f]
            if x not in pc: pc[x] = born(x, psi)
            P = pc[x]; cls = "one context" if one_ctx[f] else "across contexts"
            key = (tt[f], tuple(p[a] for a in AT))
            if key not in lp:
                atoms_in = sorted(set(a for a in AT if a in rep[tt[f]]))
                d = zdegree.degree(rep[tt[f]], {a: p[a] for a in atoms_in}, dirty=[])
                lp[key] = (d["lo"], d["hi"])
            for name, (lo, hi) in (("kernel degree", lp[key]), ("monotone", mono(f, p))):
                c = tally[(name, cls)]
                ok = lo <= P <= hi
                c["inside" if ok else "OUTSIDE"] += 1; c["exact"] += (lo == hi and ok); c["width"] += hi - lo
                if not ok:
                    k = (name, cls); tx = m.text(f)
                    if k not in ex or len(tx) < len(ex[k][0]): ex[k] = (tx, kind, psi, {a: str(v) for a, v in p.items() if a in m.atoms(f)}, f"[{lo}, {hi}]", str(P))
    print(f"states: {n_states}; formulas: {len(F)}; cases: {n_states * len(F)}; distinct linear programs: {len(lp)}")
    print(f"\n{'range':15s} {'formula':16s} {'inside':>8s} {'OUTSIDE':>8s} {'exact':>8s} {'mean width':>11s}")
    for name in ("kernel degree", "monotone"):
        for cls in ("one context", "across contexts"):
            c = tally[(name, cls)]; n = c["inside"] + c["OUTSIDE"]
            print(f"{name:15s} {cls:16s} {c['inside']:8d} {c['OUTSIDE']:8d} {c['exact']:8d} {float(c['width'] / n):11.3f}")
    print("\nshortest cases where the true probability lies OUTSIDE the range:")
    for k, v in sorted(ex.items()):
        print(f"   {k[0]}, {k[1]}: {v[0]}   state {v[1]} {v[2]}   atoms {v[3]}   range {v[4]}   true P = {v[5]}")

if __name__ == "__main__":
    main()
