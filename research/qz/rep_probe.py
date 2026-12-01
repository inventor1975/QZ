# -*- coding: utf-8 -*-
"""QZ probe (2026-11-28, written with AI): is the judge's lattice of subspaces a lattice of PROJECTIONS in the sense of
QZ7's `Rep` and QZ9's `Closed`?

QZ7-QZ10 prove layer 3 and the reading of layer 2 for any lattice carried by symmetric projections of the matrices,
in the order P·Q = P = Q·P, with 1 - P for the negation, holding the sum of two orthogonal members and the product
of two commuting ones. That the SUBSPACES the judge computes with (subspace.py: intersection, span, orthogonal
complement) are such a lattice is not proved in Lean (it needs Gram-Schmidt). This probe is the measured tie, in
exact arithmetic - not a theorem. For a subspace with basis B the projection is P = B^T (B B^T)^-1 B.

  proj      P is symmetric and P·P = P
  order     A <= B in the judge's lattice   <->   P_A·P_B = P_A = P_B·P_A
  neg       P of the complement = 1 - P
  ends      P of the whole space = 1, of the zero space = 0
  sum       P_A·P_B = 0 = P_B·P_A   ->   P of the join = P_A + P_B
  product   P_A·P_B = P_B·P_A       ->   P of the meet = P_A·P_B                       (QZ9 `Closed`, `meet_of_comm`)
  split     S splits along A in the judge's lattice   <->   P_S·P_A = P_A·P_S          (QZ9 `comm_split`, `split_comm`)
  born      born(B, psi)·<psi,psi> = psi^T P psi                                        (QZ8's weight is the judge's)

Random subspaces of Q^n and Q(sqrt 2)^n, n = 2..5; pairs are also built to be comparable, orthogonal and commuting,
so that both sides of each line occur. Sabotage: an OBLIQUE projection (idempotent, not symmetric) in place of P -
must break at least one line.

Run: python3 research/qz/rep_probe.py
"""
import sys, random, collections
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
from subspace import Space, R2
from born_probe import born, solve

def mmul(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def madd(A, B): return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]
def msub(A, B): return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]
def eye(n): return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
def zero(n): return [[Fr(0)] * n for _ in range(n)]
def meq(A, B): return all(a == b for r, s in zip(A, B) for a, b in zip(r, s))

def proj(B, n):
    """the orthogonal projection on the row space of B: B^T (B B^T)^-1 B, exactly"""
    if not B: return zero(n)
    G = [[sum(x * y for x, y in zip(r, s)) for s in B] for r in B]
    cols = [solve(G, [r[j] for r in B]) for j in range(n)]               # (B B^T)^-1 B, column by column
    return [[sum(B[k][i] * cols[j][k] for k in range(len(B))) for j in range(n)] for i in range(n)]

def oblique(B, n):
    """NOT the orthogonal projection: an idempotent with the same range and a skewed kernel (sabotage)"""
    P = proj(B, n)
    if not B or len(B) == n: return P
    S = [[Fr(int(i == j)) + (Fr(1) if (i, j) == (0, n - 1) else 0) for j in range(n)] for i in range(n)]
    Si = [[Fr(int(i == j)) - (Fr(1) if (i, j) == (0, n - 1) else 0) for j in range(n)] for i in range(n)]
    return mmul(mmul(S, P), Si)

def run(P_of, seed=20261128, per=300):
    rnd = random.Random(seed); held = collections.Counter(); broke = collections.Counter(); sides = collections.Counter()
    def num(root2):
        a = Fr(rnd.randint(-3, 3), rnd.randint(1, 2))
        return R2(a, Fr(rnd.randint(-2, 2), rnd.randint(1, 2))) if root2 and rnd.random() < 0.5 else a
    for root2 in (False, True):
        for n in (2, 3, 4, 5):
            S = Space(n, R2.of) if root2 else Space(n)
            vec = lambda: [num(root2) for _ in range(n)]
            sub = lambda k=None: S.rref([vec() for _ in range(rnd.randint(0, n) if k is None else k)])
            I, O = eye(n), zero(n)
            for _ in range(per):
                def say(name, ok): (held if ok else broke)[name] += 1
                A = sub(); kind = rnd.randrange(4)
                if kind == 0: B = sub()                                      # a random pair
                elif kind == 1: B = S.join(A, sub(rnd.randint(0, 1)))        # comparable: A <= B
                elif kind == 2: B = S.meet(sub(), S.comp(A))                 # orthogonal to A
                else:                                                        # commuting with A: a part of A plus a part of its complement
                    B = S.join(S.rref(list(A)[:rnd.randint(0, len(A))]), S.meet(sub(), S.comp(A)))
                PA, PB = P_of(A, n), P_of(B, n)
                say("proj", meq(mmul(PA, PA), PA) and meq(PA, [list(c) for c in zip(*PA)]))
                le_alg = meq(mmul(PA, PB), PA) and meq(mmul(PB, PA), PA)
                say("order", S.leq(A, B) == le_alg); sides["order: " + ("<=" if le_alg else "not <=")] += 1
                say("neg", meq(P_of(S.comp(A), n), msub(I, PA)))
                say("ends", meq(P_of(S.full, n), I) and meq(P_of((), n), O))
                AB, BA = mmul(PA, PB), mmul(PB, PA)
                if meq(AB, O) and meq(BA, O):
                    say("sum", meq(P_of(S.join(A, B), n), madd(PA, PB))); sides["sum"] += 1
                comm = meq(AB, BA)
                if comm:
                    say("product", meq(P_of(S.meet(A, B), n), AB)); sides["product"] += 1
                splits = S.leq(A, S.join(S.meet(A, B), S.meet(A, S.comp(B))))
                say("split", splits == comm); sides["split: " + ("commute" if comm else "do not commute")] += 1
                psi = vec()
                if any(psi):
                    say("born", born(A, psi) * sum(x * x for x in psi) == sum(p * sum(a * q for a, q in zip(r, psi)) for p, r in zip(psi, PA)))
    return held, broke, sides

def main():
    held, broke, sides = run(proj)
    print("THE JUDGE'S SUBSPACES as a lattice of projections (exact; Q^n and Q(sqrt 2)^n, n = 2..5):")
    for k in ("proj", "order", "neg", "ends", "sum", "product", "split", "born"):
        print(f"   {k:8s} held {held[k]:5d}   broken {broke[k]:5d}")
    print("   both sides occurred:", ", ".join(f"{k} {v}" for k, v in sorted(sides.items())))
    h2, b2, _ = run(oblique, per=80)
    print(f"SABOTAGE (an oblique idempotent for the projection): broken {sum(b2.values())} ({dict(b2)})")
    two = all(sides[k] > 100 for k in ("order: <=", "order: not <=", "split: commute", "split: do not commute", "sum", "product"))
    good = not broke and two and all(held[k] > 500 for k in ("proj", "order", "neg", "ends", "split", "born")) and sum(b2.values()) > 0
    print("REP PROBE: every instance holds; MEASURED, not a theorem" if good else "REP PROBE RED")
    sys.exit(0 if good else 1)

if __name__ == "__main__":
    main()
