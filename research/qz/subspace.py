# -*- coding: utf-8 -*-
"""Exact subspaces of Q^n (2026-11-27, written with AI): the lattice of a quantum system with real rational amplitudes -
and of Q(sqrt 2)^n (class R2, the same day): amplitudes a + b*sqrt(2), which is what multiples of pi/8 need.

A subspace is its reduced row echelon basis (a tuple of tuples of Fractions) - canonical, so equal subspaces are equal
tuples. meet = intersection, join = span, comp = orthogonal complement. The same code as in two_qubit_probe.py, with
the dimension as a parameter (that file keeps its own copy: its measured numbers are tied to it).
"""
from fractions import Fraction as Fr
import re

class R2:
    """a + b*sqrt(2), a and b rational: the field Q(sqrt 2), exact. Enough for amplitudes at multiples of pi/8 up to a
    common factor (tan(pi/8) = sqrt(2) - 1), the Hadamard and T gates' entries, and the CHSH optimum 2*sqrt(2).
    Written "a+br2": "r2", "-1+r2", "1/2+1/4r2". Compared as real numbers, exactly (no floats)."""
    __slots__ = ("a", "b")
    def __init__(self, a=0, b=0): self.a = Fr(a); self.b = Fr(b)
    @staticmethod
    def of(x):
        if isinstance(x, R2): return x
        if isinstance(x, str): return R2.parse(x)
        return R2(x)
    @staticmethod
    def parse(text):
        t = str(text).replace(" ", "")
        terms = re.findall(r"([+-]?)(\d+(?:/\d+)?|\d*\.\d+)?(r2)?", t)
        if not t or "".join(sg + (n or "") + (r or "") for sg, n, r in terms) != t or any(not n and not r for sg, n, r in terms if sg or n or r):
            raise ValueError(f"'{text}' is not a number: write 3, 1/2, r2 (the square root of 2) or a sum like -1+r2, 1/2+1/4r2")
        if any(not sg for sg, n, r in [x for x in terms if any(x)][1:]):      # "r2r2" is not r2 + r2 (2026-11-28)
            raise ValueError(f"'{text}': two terms with no sign between them")
        a = b = Fr(0)
        for sg, n, r in terms:
            if not (sg or n or r): continue
            try: v = Fr(n) if n else Fr(1)
            except ZeroDivisionError: raise ValueError(f"'{text}': a fraction with a zero denominator")
            if sg == "-": v = -v
            if r: b += v
            else: a += v
        return R2(a, b)
    def sign(self):
        a, b = self.a, self.b
        if b == 0: return (a > 0) - (a < 0)
        if a == 0: return (b > 0) - (b < 0)
        if (a > 0) == (b > 0): return 1 if a > 0 else -1
        big = a * a > 2 * b * b                    # never equal: sqrt 2 is irrational
        return (1 if a > 0 else -1) if big else (1 if b > 0 else -1)
    def __add__(self, o): o = R2.of(o); return R2(self.a + o.a, self.b + o.b)
    __radd__ = __add__
    def __neg__(self): return R2(-self.a, -self.b)
    def __sub__(self, o): return self + (-R2.of(o))
    def __rsub__(self, o): return R2.of(o) - self
    def __mul__(self, o): o = R2.of(o); return R2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__
    def __truediv__(self, o):
        o = R2.of(o); d = o.a * o.a - 2 * o.b * o.b
        if d == 0: raise ZeroDivisionError("division by zero in Q(sqrt 2)")
        return self * R2(o.a / d, -o.b / d)
    def __rtruediv__(self, o): return R2.of(o) / self
    def __eq__(self, o):
        try: o = R2.of(o)
        except (TypeError, ValueError): return NotImplemented
        return self.a == o.a and self.b == o.b
    def __hash__(self): return hash(self.a) if self.b == 0 else hash((self.a, self.b))
    def __bool__(self): return self.a != 0 or self.b != 0
    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __str__(self):
        a, b = self.a, self.b
        if b == 0: return str(a)
        rb = ("" if abs(b) == 1 else str(abs(b))) + "r2"
        if a == 0: return ("-" if b < 0 else "") + rb
        return f"{a}{'-' if b < 0 else '+'}{rb}"
    __repr__ = __str__
    def approx(self, digits=12):
        """a decimal enclosure [lo, hi] of the value, by integer square root (exact bounds, no floats)"""
        from math import isqrt
        s = 10 ** digits; r = isqrt(2 * s * s)                      # r <= sqrt(2) * s < r + 1
        lo = self.a + self.b * (Fr(r, s) if self.b >= 0 else Fr(r + 1, s)); hi = self.a + self.b * (Fr(r + 1, s) if self.b >= 0 else Fr(r, s))
        return lo, hi

class R23:
    """u + v*sqrt(3) with u, v in Q(sqrt 2): the field Q(sqrt 2, sqrt 3), exact (2026-11-28, queue item F). Its
    numbers are a + b*r2 + c*r3 + d*r6 (r6 = r2*r3). Enough for directions at multiples of pi/12 (tan(pi/12) = 2 - r3,
    cos(pi/12) = (r6 + r2)/4) together with those at multiples of pi/8. The order is exact, by the same rule as R2 one
    step up (the norm u*u - 3*v*v, compared in Q(sqrt 2)): sqrt 3 is not in Q(sqrt 2), so the norm is never zero
    for v != 0. Written like R2: "r3", "2-r3", "1/4r2+1/4r6"."""
    __slots__ = ("u", "v")
    def __init__(self, u=0, v=0): self.u = R2.of(u); self.v = R2.of(v)
    @staticmethod
    def of(x):
        if isinstance(x, R23): return x
        if isinstance(x, str): return R23.parse(x)
        return R23(x)
    @staticmethod
    def parse(text):
        t = str(text).replace(" ", "")
        terms = re.findall(r"([+-]?)(\d+(?:/\d+)?|\d*\.\d+)?(r2|r3|r6)?", t)
        if not t or "".join(sg + (n or "") + (r or "") for sg, n, r in terms) != t or any(not n and not r for sg, n, r in terms if sg or n or r):
            raise ValueError(f"'{text}' is not a number: write 3, 1/2, r2, r3, r6 (the square roots of 2, 3, 6) or a sum like 2-r3")
        if any(not sg for sg, n, r in [x for x in terms if any(x)][1:]):
            raise ValueError(f"'{text}': two terms with no sign between them")
        c = {"": Fr(0), "r2": Fr(0), "r3": Fr(0), "r6": Fr(0)}
        for sg, n, r in terms:
            if not (sg or n or r): continue
            try: x = Fr(n) if n else Fr(1)
            except ZeroDivisionError: raise ValueError(f"'{text}': a fraction with a zero denominator")
            c[r] += -x if sg == "-" else x
        return R23(R2(c[""], c["r2"]), R2(c["r3"], c["r6"]))
    def sign(self):
        u, v = self.u, self.v
        if not v: return u.sign()
        if not u: return v.sign()
        su, sv = u.sign(), v.sign()
        if su == sv: return su
        return su if (u * u - 3 * v * v).sign() > 0 else sv           # never zero: sqrt 3 is not in Q(sqrt 2)
    def __add__(self, o): o = R23.of(o); return R23(self.u + o.u, self.v + o.v)
    __radd__ = __add__
    def __neg__(self): return R23(-self.u, -self.v)
    def __sub__(self, o): return self + (-R23.of(o))
    def __rsub__(self, o): return R23.of(o) - self
    def __mul__(self, o): o = R23.of(o); return R23(self.u * o.u + 3 * self.v * o.v, self.u * o.v + self.v * o.u)
    __rmul__ = __mul__
    def __truediv__(self, o):
        o = R23.of(o); d = o.u * o.u - 3 * o.v * o.v
        if not d: raise ZeroDivisionError("division by zero in Q(sqrt 2, sqrt 3)")
        return self * R23(o.u / d, -o.v / d)
    def __rtruediv__(self, o): return R23.of(o) / self
    def __eq__(self, o):
        try: o = R23.of(o)
        except (TypeError, ValueError): return NotImplemented
        return self.u == o.u and self.v == o.v
    def __hash__(self): return hash(self.u) if not self.v else hash((self.u, self.v))
    def __bool__(self): return bool(self.u) or bool(self.v)
    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __str__(self):
        out = ""
        for x, tag in ((self.u.a, ""), (self.u.b, "r2"), (self.v.a, "r3"), (self.v.b, "r6")):
            if x == 0: continue
            body = (str(abs(x)) if (not tag or abs(x) != 1) else "") + tag
            out += ("-" if x < 0 else "+" if out else "") + body
        return out or "0"
    __repr__ = __str__
    def approx(self, digits=12):
        """a decimal enclosure [lo, hi] of the value, by integer square roots (exact bounds, no floats)"""
        from math import isqrt
        s = 10 ** digits; lo = hi = self.u.a
        for x, k in ((self.u.b, 2), (self.v.a, 3), (self.v.b, 6)):
            r = isqrt(k * s * s)                                    # r <= sqrt(k) * s < r + 1
            lo += x * (Fr(r, s) if x >= 0 else Fr(r + 1, s)); hi += x * (Fr(r + 1, s) if x >= 0 else Fr(r, s))
        return lo, hi


def number(text):
    """a number as the judge reads it: a rational, or with r2 (Q(sqrt 2)), or with r3 / r6 (Q(sqrt 2, sqrt 3))"""
    t = str(text)
    return R23.parse(t) if ("r3" in t or "r6" in t) else R2.parse(t) if "r2" in t else Fr(t)


class Space:
    def __init__(self, n, num=Fr):
        """num: how a component is made a number of the field - Fraction (the rationals, the default) or R2.of"""
        self.n = n; self.num = num; self.full = self.rref([[int(i == j) for j in range(n)] for i in range(n)])
    def rref(self, rows):
        n = self.n; rows = [[self.num(x) for x in r] for r in rows]; out = []; col = 0
        while rows and col < n:
            piv = next((r for r in rows if r[col] != 0), None)
            if piv is None: col += 1; continue
            rows.remove(piv); piv = [x / piv[col] for x in piv]
            rows = [[x - r[col] * p for x, p in zip(r, piv)] for r in rows]
            out = [[x - r[col] * p for x, p in zip(r, piv)] for r in out] + [piv]
            rows = [r for r in rows if any(r)]; col += 1
        return tuple(sorted(tuple(r) for r in out))
    def join(self, A, B): return self.rref(list(A) + list(B))
    def comp(self, A):
        n = self.n; piv = [next(i for i, x in enumerate(r) if x != 0) for r in A]
        basis = []
        for j in (j for j in range(n) if j not in piv):
            v = [self.num(0)] * n; v[j] = self.num(1)
            for r, p in zip(A, piv): v[p] = -r[j]
            basis.append(v)
        return self.rref(basis)
    def meet(self, A, B): return self.comp(self.join(self.comp(A), self.comp(B)))
    def leq(self, A, B): return self.join(A, B) == B
    def null(self, M): return self.comp(self.rref(M))                       # the null space of a matrix
    def splits(self, S, xs):
        if not xs or not S: return True          # the zero subspace splits along anything (both pieces are zero)
        x, rest = xs[0], xs[1:]
        a, b = self.meet(S, x), self.meet(S, self.comp(x))
        return self.leq(S, self.join(a, b)) and self.splits(a, rest) and self.splits(b, rest)
