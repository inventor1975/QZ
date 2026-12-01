# T5 FULL, (⇐) by CONSTRUCTION (Logik2, 2026-11-30; written with AI): the four questions form a cycle A0–B0–A1–B1–A0
# (only the cycle's edges are given). Add the CHORD c = <A0 A1>: two triangles (A0, A1, B0) and (A0, A1, B1).
#   a triangle has a joint  <=>  some third moment t keeps its 8 probabilities >= 0      (one variable eliminated)
#   a chord fits both       <=>  the bounds on c from both triangles meet                  (one more variable)
#   the joint of all four   =  p0(a0,a1,b0) · p1(a0,a1,b1) / pA(a0,a1)                    (gluing along the chord)
# Checked here in exact fractions against fine_full.py's LP: the construction must succeed exactly on the local boxes,
# and its joint must reproduce the four pair tables.
import itertools, random, sys, time
from fractions import Fraction as Q
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "."))
from fine_full import rbox, positivity, tables, local_lp, broken24

S3 = list(itertools.product((1, -1), repeat=3))                       # (a0, a1, b)

def R(box, y, s, c):                                                 # 8·p(s) without the third-moment term
    mA, mB, E = box; a0, a1, b = s
    return 1 + a0 * mA[0] + a1 * mA[1] + b * mB[y] + a0 * a1 * c + a0 * b * E[0][y] + a1 * b * E[1][y]

def chord_bounds(box):
    """lower and upper bounds on c (each a pair (coef, const): coef·c + const >= 0) from both triangles"""
    mA, mB, E = box; cons = []
    for y in (0, 1):
        for sp in S3:
            for sm in S3:
                if sp[0] * sp[1] * sp[2] == 1 and sm[0] * sm[1] * sm[2] == -1:   # t >= -R(sp), t <= R(sm)
                    coef = sp[0] * sp[1] + sm[0] * sm[1]
                    const = R(box, y, sp, 0) + R(box, y, sm, 0)
                    cons.append((coef, const))
    lo = [Q(-const, coef) for coef, const in cons if coef > 0]
    hi = [Q(-const, coef) for coef, const in cons if coef < 0]
    flat_ok = all(const >= 0 for coef, const in cons if coef == 0)
    return lo, hi, flat_ok

def construct(box):
    lo, hi, flat_ok = chord_bounds(box)
    L = max(lo) if lo else Q(-1); U = min(hi) if hi else Q(1)
    if not flat_ok or L > U: return None
    c = L
    ts = []
    for y in (0, 1):
        tl = max(-R(box, y, s, c) for s in S3 if s[0] * s[1] * s[2] == 1)
        ts.append(tl)
    p3 = [{s: (R(box, y, s, c) + s[0] * s[1] * s[2] * ts[y]) / 8 for s in S3} for y in (0, 1)]
    joint = {}
    for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
        pA = (1 + a0 * box[0][0] + a1 * box[0][1] + a0 * a1 * c) / 4
        joint[(a0, a1, b0, b1)] = Q(0) if pA == 0 else p3[0][(a0, a1, b0)] * p3[1][(a0, a1, b1)] / pA
    return joint

def reproduces(box, joint):
    if any(v < 0 for v in joint.values()) or sum(joint.values()) != 1: return False
    T = tables(box)
    return all(sum(v for w, v in joint.items() if w[x] == a and w[2 + y] == b) == val for (x, y, a, b), val in T.items())

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1); N = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
n = ok = loc = 0; bad = []; t0 = time.time()
while n < N:
    box = rbox(rng, rng.choice([4, 6, 10, 12]))
    if not positivity(box): continue
    n += 1
    is_local = local_lp(box) is not None; loc += is_local
    j = construct(box)
    good = (j is not None and reproduces(box, j)) if is_local else (j is None)
    ok += good
    if not good and len(bad) < 3: bad.append((box, is_local, j is not None))
print(f"{n} valid boxes: local {loc}; the chord construction agrees with the LP and its joint reproduces the tables: {ok}/{n}")
for b in bad: print("  DISAGREES:", b)
sys.exit(0 if ok == n else 1)
