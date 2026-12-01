# -*- coding: utf-8 -*-
"""QZ probe 11 (2026-11-27, written with AI): three qubits - the all-versus-nothing argument, in real arithmetic.

The usual GHZ argument uses X and Y; Y is complex. The same argument runs with X and Z: the three observables
    XZZ   ZXZ   ZZX      commute, and their product is  -XXX
so in their common +1 state (a GHZ-type state with real amplitudes) XXX shows -1 with certainty, while values carried
one per question would give x1x2x3 = (x1 z2 z3)(z1 x2 z3)(z1 z2 x3) = +1.

Six atoms: x1, x2, x3, z1, z2, z3 ("this qubit shows +1 along X / along Z"); questions on different qubits can be asked
together, x and z of one qubit cannot. Four laws, each inside ONE context (three questions on three qubits):
    L1  x1 <-> (z2 <-> z3)      L2  z1 <-> (x2 <-> z3)      L3  z1 <-> (z2 <-> x3)      L4  ~(x1 <-> (x2 <-> x3))
Read classically (one value per atom), in the lattice (exact subspaces of the 8-dimensional space), and against
theorem 4's condition. Nothing is assumed about the outcome.

MEASURED 2026-11-27:
  G1  XZZ, ZXZ, ZZX commute, their product is -XXX; the common +1 subspace is one ray (1, 1, 1, -1, 1, -1, -1, -1).
  G2  one value per atom: 0 of 64 assignments satisfy the four laws - stably FALSE.
  G3  each law is a subspace of dimension 4 and the state lies in it; all four together: dimension 1, the state itself.
      Along a law's three atoms the STATE does not split (it decides none of them), "nothing settled" splits.
  G4  along the six atoms neither the state nor "nothing settled" splits.
"""
import sys, itertools
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from subspace import Space

S = Space(8)
I2 = [[1, 0], [0, 1]]; X = [[0, 1], [1, 0]]; Z = [[1, 0], [0, -1]]
def kron(a, b):
    n, m = len(a), len(b)
    return [[a[i // m][j // m] * b[i % m][j % m] for j in range(n * m)] for i in range(n * m)]
def k3(a, b, c): return kron(kron(a, b), c)
def mul(a, b): return [[sum(a[i][k] * b[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
ID = [[int(i == j) for j in range(8)] for i in range(8)]
def plus(O): return S.null([[O[i][j] - ID[i][j] for j in range(8)] for i in range(8)])
def xnor(x, y): return S.join(S.meet(x, y), S.meet(S.comp(x), S.comp(y)))

def main():
    XZZ, ZXZ, ZZX, XXX = k3(X, Z, Z), k3(Z, X, Z), k3(Z, Z, X), k3(X, X, X)
    atom = {"x1": plus(k3(X, I2, I2)), "x2": plus(k3(I2, X, I2)), "x3": plus(k3(I2, I2, X)),
            "z1": plus(k3(Z, I2, I2)), "z2": plus(k3(I2, Z, I2)), "z3": plus(k3(I2, I2, Z))}
    print("G1  the physics, from the 8x8 matrices")
    comm = all(mul(a, b) == mul(b, a) for a in (XZZ, ZXZ, ZZX) for b in (XZZ, ZXZ, ZZX))
    prod = mul(mul(XZZ, ZXZ), ZZX); neg_xxx = [[-x for x in r] for r in XXX]
    print(f"    XZZ, ZXZ, ZZX commute: {comm};  their product is -XXX: {prod == neg_xxx}")
    state = S.meet(S.meet(plus(XZZ), plus(ZXZ)), plus(ZZX))
    print(f"    their common +1 subspace has dimension {len(state)}: {[str(x) for x in state[0]] if len(state) == 1 else ''}")
    assert comm and prod == neg_xxx and len(state) == 1
    names = ("x1", "x2", "x3", "z1", "z2", "z3")
    laws = [("L1  x1 <-> (z2 <-> z3)", ("x1", "z2", "z3"), True), ("L2  z1 <-> (x2 <-> z3)", ("z1", "x2", "z3"), True),
            ("L3  z1 <-> (z2 <-> x3)", ("z1", "z2", "x3"), True), ("L4  ~(x1 <-> (x2 <-> x3))", ("x1", "x2", "x3"), False)]
    print("\nG2  one value per atom (the stable reading): the four laws together")
    sat = 0
    for bits in itertools.product((True, False), repeat=6):
        v = dict(zip(names, bits))
        sat += all((v[p] == (v[q] == v[r])) == pos for _, (p, q, r), pos in laws)
    print(f"    assignments that satisfy all four: {sat} of 64   -> stably FALSE")
    print("\nG3  the lattice, in the GHZ-type state")
    allfour = S.full
    for name, (p, q, r), pos in laws:
        L = xnor(atom[p], xnor(atom[q], atom[r])); L = L if pos else S.comp(L)
        allfour = S.meet(allfour, L)
        three = [atom[p], atom[q], atom[r]]
        print(f"    {name:26s} dimension {len(L)};  the state lies in it: {S.leq(state, L)};  along its three atoms the STATE splits: {S.splits(state, three)}, 'nothing settled' splits: {S.splits(S.full, three)}")
    print(f"    all four together: dimension {len(allfour)};  the state lies in it: {S.leq(state, allfour)}")
    print("\nG4  theorem 4's condition for the four laws together (six atoms)")
    orders = [("x1 x2 x3 z1 z2 z3", names), ("z1 z2 z3 x1 x2 x3", names[3:] + names[:3]), ("x1 z1 x2 z2 x3 z3", ("x1", "z1", "x2", "z2", "x3", "z3"))]
    res = [(o, S.splits(state, [atom[a] for a in seq])) for o, seq in orders]
    for o, r in res: print(f"    the state splits along {o}: {r}")
    print(f"    'nothing settled' splits along the six: {S.splits(S.full, [atom[a] for a in names])}")
    print("    (A prepared pure state splits only along questions it already decides; theorem 4d asks the splitting of")
    print("     what the formula's own settled atoms say - here nothing, the whole space - and that splits inside one")
    print("     context and not across the six.)")
    assert sat == 0 and S.leq(state, allfour) and not any(r for _, r in res)
    print("\n    In the state, each law holds with certainty and so do all four together; one value per atom makes them")
    print("    impossible together; and the state does not split along the six questions. Each law alone lies in one")
    print("    context. Three qubits say what the two-qubit square said, now for ONE prepared state.")

if __name__ == "__main__":
    main()
