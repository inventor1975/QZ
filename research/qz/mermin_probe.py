# -*- coding: utf-8 -*-
"""QZ probe 10 (2026-11-27, written with AI): the Mermin-Peres square - nine questions, six contexts, two qubits.

    XI  IX  XX        every row is a context (three questions that can be asked together), product +I
    IZ  ZI  ZZ        every column is a context: products +I, +I, -I
    XZ  ZX  YY        (all nine matrices are real, so the exact rational subspaces of two_qubit_probe serve)

An atom is "this observable shows +1". A context's LAW says what the product forces: p <-> (q <-> r) for +I,
its negation for -I. The six laws are read twice:

  CLASSICALLY, one value per atom (the stable reading): how many of the 512 assignments satisfy all six?
  IN THE LATTICE, by the kernel's reading of <-> ((x & y) | (~x & ~y)): which subspace is each law, and their meet?

and the condition of theorem 4 (QZ4.lean) is computed: does the state "nothing known" split along the nine atoms?
Nothing is assumed about the outcome; the known physics (Mermin 1990, Peres 1990, Kochen-Specker) is the check.

MEASURED 2026-11-27:
  K1  six contexts, each commuting inside; products +I, +I, +I, +I, +I, -I; the 36 cross pairs do not commute.
  K2  one value per atom: 0 of 512 assignments satisfy all six laws - stably FALSE.
  K3  in the lattice every law is the WHOLE space, and so is their meet - true in every state.
  K4  the state "nothing known" does not split along the nine atoms (by rows: False, by columns: False); along one
      context it splits (True).
  So here the stable reading and the lattice are flatly contrary, and it is exactly where theorem 4's condition fails.
"""
import sys, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import two_qubit_probe as t
from splits_probe import splits

I2 = [[1, 0], [0, 1]]; X = [[0, 1], [1, 0]]; Z = [[1, 0], [0, -1]]
YY = [[0, 0, 0, -1], [0, 0, 1, 0], [0, 1, 0, 0], [-1, 0, 0, 0]]          # Y (x) Y, real
def kron(a, b): return [[a[i // 2][j // 2] * b[i % 2][j % 2] for j in range(4)] for i in range(4)]
def mul(a, b): return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
ID = [[int(i == j) for j in range(4)] for i in range(4)]
NEG = [[-x for x in r] for r in ID]
SQ = [[("XI", kron(X, I2)), ("IX", kron(I2, X)), ("XX", kron(X, X))],
      [("IZ", kron(I2, Z)), ("ZI", kron(Z, I2)), ("ZZ", kron(Z, Z))],
      [("XZ", kron(X, Z)), ("ZX", kron(Z, X)), ("YY", YY)]]
def plus(O):                      # the subspace where the observable shows +1: the null space of O - I
    return t.comp(t.rref([[O[i][j] - ID[i][j] for j in range(4)] for i in range(4)]))
def xnor(x, y): return t.join(t.meet(x, y), t.meet(t.comp(x), t.comp(y)))

def main():
    atom = {(r, c): plus(SQ[r][c][1]) for r in range(3) for c in range(3)}
    contexts = [("row %d" % (r + 1), [(r, c) for c in range(3)]) for r in range(3)] + \
               [("column %d" % (c + 1), [(r, c) for r in range(3)]) for c in range(3)]
    full = t.rref(t.E); zero = ()
    print("K1  the physics, from the matrices")
    signs = {}
    for name, cells in contexts:
        ms = [SQ[r][c][1] for r, c in cells]
        prod = mul(mul(ms[0], ms[1]), ms[2]); signs[name] = +1 if prod == ID else -1 if prod == NEG else None
        commute = all(mul(a, b) == mul(b, a) for a in ms for b in ms)
        assert signs[name] is not None and commute
        print(f"    {name:9s} {' '.join(SQ[r][c][0] for r, c in cells)}   product {'+I' if signs[name] == 1 else '-I'}; commute inside: {commute}")
    cross = sum(1 for p in atom for q in atom if p[0] != q[0] and p[1] != q[1] and mul(SQ[p[0]][p[1]][1], SQ[q[0]][q[1]][1]) != mul(SQ[q[0]][q[1]][1], SQ[p[0]][p[1]][1]))
    print(f"    questions from another row AND another column that do not commute: {cross} of 36 ordered pairs")
    print("\nK2  one value per atom (the stable reading): the six laws together")
    sat = 0
    for bits in itertools.product((True, False), repeat=9):
        v = {(r, c): bits[3 * r + c] for r in range(3) for c in range(3)}
        ok = True
        for name, cells in contexts:
            p, q, r_ = (v[x] for x in cells); law = (p == (q == r_))
            ok = ok and (law if signs[name] == 1 else not law)
        sat += ok
    print(f"    assignments that satisfy all six laws: {sat} of 512   -> stably FALSE: false under every cleaning")
    print("\nK3  the lattice (the kernel's reading of <->): each law, and all six together")
    laws = {}
    for name, cells in contexts:
        p, q, r_ = (atom[x] for x in cells); L = xnor(p, xnor(q, r_))
        laws[name] = L if signs[name] == 1 else t.comp(L)
        print(f"    {name:9s} the law is the {'WHOLE space' if laws[name] == full else 'zero subspace' if laws[name] == zero else 'a proper subspace (dim %d)' % len(laws[name])}")
    allsix = full
    for L in laws.values(): allsix = t.meet(allsix, L)
    print(f"    all six together: {'the WHOLE space - true in every state, probability 1' if allsix == full else 'dim %d' % len(allsix)}")
    print("\nK4  theorem 4's condition: does the state 'nothing known' split along the nine atoms?")
    order = [atom[(r, c)] for r in range(3) for c in range(3)]
    print(f"    by rows: {splits(full, order)};  by columns: {splits(full, [atom[(r, c)] for c in range(3) for r in range(3)])}")
    for name, cells in contexts[:1] + contexts[3:4]:
        print(f"    along one context only ({name}): {splits(full, [atom[x] for x in cells])}")
    assert sat == 0 and allsix == full and not splits(full, order)
    print("\n    The stable reading REFUTES the six laws together; the lattice EARNS them together; and the state does not")
    print("    split along the nine questions - the one place where theorem 4 allows the two to part. Inside a single")
    print("    context it splits, and there the two readings agree. This is Kochen-Specker contextuality, in QZ's words.")

if __name__ == "__main__":
    main()
