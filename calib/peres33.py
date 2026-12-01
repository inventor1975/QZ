# Calibration K6 (Logik2, 2026-11-28): Peres's 33 rays in R^3 (components 0, ±1, ±√2; Peres, J. Phys. A 24 (1991) L175,
# via arXiv 0909.4502: "1̄ = -1, 2 = √2"). The set is rebuilt from its description and CHECKED, not trusted:
# 33 rays, the number of orthogonal triads (literature: 16), and KS-uncolourability by an exhaustive backtracking search.
# Then the QZ lattice layer (root2 arithmetic) and a mutant. √2 is the symbol r2 (exact, Q(√2)).
import itertools, sys
S2 = "r2"
def rays():
    out = set()
    for p in itertools.permutations(range(3)):
        for base in [(1, 0, 0), (1, 1, 0), (1, -1, 0), (0, 1, S2), (0, 1, "-r2"), (1, 1, S2), (1, -1, S2), (1, 1, "-r2"), (1, -1, "-r2")]:
            v = [None] * 3
            for i, c in zip(p, base): v[i] = c
            out.add(norm(tuple(v)))
    return sorted(out, key=str)
val = lambda c: {S2: 2 ** 0.5, "-r2": -(2 ** 0.5)}.get(c, c)
def norm(v):                                       # sign-normalise a ray: first nonzero component positive
    f = next(c for c in v if val(c) != 0)
    if val(f) > 0: return v
    neg = lambda c: {S2: "-r2", "-r2": S2}.get(c, -c if isinstance(c, int) else c)
    return tuple(neg(c) for c in v)
def dot(u, w):                                     # exact: components in {0, ±1, ±√2}; √2·√2 = 2
    s_rat, s_r2 = 0, 0
    for a, b in zip(u, w):
        ra, rb = isinstance(a, str), isinstance(b, str)
        sa = -1 if (ra and a.startswith("-")) else 1; sb = -1 if (rb and b.startswith("-")) else 1
        if ra and rb: s_rat += 2 * sa * sb
        elif ra: s_r2 += sa * b
        elif rb: s_r2 += a * sb
        else: s_rat += a * b
    return (s_rat, s_r2)
R = rays()
orth = {(i, j) for i, j in itertools.combinations(range(len(R)), 2) if dot(R[i], R[j]) == (0, 0)}
O = lambda i, j: (min(i, j), max(i, j)) in orth
triads = [t for t in itertools.combinations(range(len(R)), 3) if O(t[0], t[1]) and O(t[0], t[2]) and O(t[1], t[2])]
def colourable():                                  # exactly one 1 per triad, never two orthogonal 1s
    f = {}
    def ok(i):
        if f[i] == 1 and any(f.get(j) == 1 for j in range(len(R)) if j != i and O(i, j)): return False
        for t in triads:
            if i in t:
                vs = [f.get(k) for k in t]
                if vs.count(1) > 1 or (None not in vs and vs.count(1) != 1): return False
        return True
    def go(i):
        if i == len(R): return True
        for b in (1, 0):
            f[i] = b
            if ok(i) and go(i + 1): return True
        del f[i]; return False
    return go(0)
if __name__ == "__main__":
    print(f"rays {len(R)}, orthogonal pairs {len(orth)}, orthogonal triads {len(triads)}, KS-colourable: {colourable()}")
