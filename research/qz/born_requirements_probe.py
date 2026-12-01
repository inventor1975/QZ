# -*- coding: utf-8 -*-
"""QZ probe (2026-11-27, written with AI): does the Born rule meet what layer 3 REQUIRES of a probability?

QZ5 (`Prob`) and QZ6 (`Count`) prove their conclusions for ANY weight with these properties; that the Born weight
mu(x) = |P_x psi|^2 / |psi|^2 has them is standard Hilbert-space mathematics and is NOT proved in our Lean files (no
linear algebra there). This probe is the measured tie, in exact arithmetic - not a theorem:

  Prob:  mono         x <= y          ->  mu(x) <= mu(y)
         neg          mu(not x) = 1 - mu(x)
         bounds       0 <= mu(x) <= 1,  mu(top) = 1,  mu(bot) = 0
  Count: super        u <= y, u' <= y, u <= not u'   ->  mu(u) + mu(u') <= mu(y)
         split        s <= (s and a) or (s and not a) ->  mu(s) = mu(s and a) + mu(s and not a)

Random subspaces of Q^n and of Q(sqrt 2)^n, n = 2..5, random states; the premises are MADE to hold (y built above
x, u' built inside not u, a built from a part of s's own orthogonal basis), and where a premise is not built it is
tested and the case skipped. Sabotage: a weight that is not the Born rule (the squared length of the projection
onto the basis rows without the Gram correction) must break at least one requirement.

Run: python3 research/qz/born_requirements_probe.py
"""
import sys, random, collections
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
from subspace import Space, R2
from born_probe import born

def wrong(B, psi):                                   # NOT the Born rule: no Gram matrix (rows are not orthonormal)
    if not B: return Fr(0)
    dots = [(sum(x * y for x, y in zip(r, psi)), sum(x * x for x in r)) for r in B]
    return sum(d * d / l for d, l in dots) / sum(x * x for x in psi)

def run(weight, seed=20261127, per=400):
    rnd = random.Random(seed); held = collections.Counter(); broke = collections.Counter()
    def num(root2):
        a = Fr(rnd.randint(-3, 3), rnd.randint(1, 2))
        return R2(a, Fr(rnd.randint(-2, 2), rnd.randint(1, 2))) if root2 and rnd.random() < 0.5 else a
    for root2 in (False, True):
        for n in (2, 3, 4, 5):
            S = Space(n, R2.of) if root2 else Space(n)
            vec = lambda: [num(root2) for _ in range(n)]
            def sub(k=None):
                k = rnd.randint(0, n) if k is None else k
                return S.rref([vec() for _ in range(k)])
            for _ in range(per):
                psi = vec()
                if not any(psi): continue
                mu = lambda x: weight(x, psi)
                def say(name, ok): (held if ok else broke)[name] += 1
                x, z = sub(), sub(); y = S.join(x, z)
                say("mono", mu(x) <= mu(y))
                say("neg", mu(S.comp(x)) == 1 - mu(x))
                say("bounds", 0 <= mu(x) <= 1 and mu(S.full) == 1 and mu(()) == 0)
                u = sub(rnd.randint(0, n - 1)); u2 = S.meet(z, S.comp(u)); yy = S.join(S.join(u, u2), sub(rnd.randint(0, 1)))
                if S.leq(u, S.comp(u2)): say("super", mu(u) + mu(u2) <= mu(yy))
                # split: a = a part of s plus something orthogonal to s -> s splits along a
                s = sub(rnd.randint(1, n)); part = S.rref(list(s)[:rnd.randint(0, len(s))])
                a = S.join(part, S.meet(sub(), S.comp(s)))
                sa, sn = S.meet(s, a), S.meet(s, S.comp(a))
                if S.leq(s, S.join(sa, sn)): say("split", mu(s) == mu(sa) + mu(sn))
    return held, broke

def main():
    held, broke = run(born)
    print("THE BORN WEIGHT against the requirements of layer 3 (exact; Q^n and Q(sqrt 2)^n, n = 2..5):")
    for k in ("mono", "neg", "bounds", "super", "split"):
        print(f"   {k:7s} held {held[k]:5d}   broken {broke[k]:5d}")
    h2, b2 = run(wrong, per=120)
    print(f"SABOTAGE (a weight without the Gram correction): broken {sum(b2.values())} ({dict(b2)})")
    good = not broke and all(held[k] > 500 for k in ("mono", "neg", "bounds", "super", "split")) and sum(b2.values()) > 0
    print("BORN REQUIREMENTS: every instance holds; MEASURED, not a theorem" if good else "BORN REQUIREMENTS RED")
    sys.exit(0 if good else 1)

if __name__ == "__main__":
    main()
