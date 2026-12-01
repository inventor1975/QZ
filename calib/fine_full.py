# T5 FULL: Fine's theorem with marginals, measured on our own exact LP (ZTL/zdegree.lp_max, fractions, no third-party
# solver). Logik2, 2026-11-30 (the curator: «Да, делай замер. И далее сам смотри, как лучше»); written with AI.
#
# A no-signalling box with ±1 answers: marginals mA0 mA1 mB0 mB1 and correlators E(x,y); its pair tables are
#   P(a,b|x,y) = (1 + a·mA_x + b·mB_y + a·b·E(x,y)) / 4.
# CLAIM (Fine 1982): a joint distribution of A0 A1 B0 B1 (a mixture of the 16 stable readings) reproducing the four
# tables exists  <=>  the 16 positivity conditions P(a,b|x,y) >= 0  and the 8 CHSH inequalities.
# TWO-SIDED, each side with its own evidence:
#   local     lp_max finds p(w) >= 0 over the 16 worlds; CHECKED here: sum 1, all 16 pair probabilities exactly
#   nonlocal  lp_max: infeasible; then the box must break one of the 24 known valid inequalities (each holds on all 16
#             stable readings, so on every mixture) — that broken inequality is the certificate. A nonlocal box breaking
#             none of them would refute the claim (a facet we do not know).
import itertools, random, sys, time
from fractions import Fraction as Q
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../ZTL"))
from zdegree import lp_max, DegreeError

WORLDS = list(itertools.product((1, -1), repeat=4))                     # (A0, A1, B0, B1)
PAIRS = [(x, y, a, b) for x in (0, 1) for y in (0, 1) for a in (1, -1) for b in (1, -1)]

def tables(box):
    mA, mB, E = box
    return {(x, y, a, b): (1 + a * mA[x] + b * mB[y] + a * b * E[x][y]) / 4 for x, y, a, b in PAIRS}

def positivity(box): return all(v >= 0 for v in tables(box).values())

def chsh_list(box):
    E = box[2]; out = []
    for bad in itertools.product((0, 1), repeat=2):
        S = sum(E[x][y] * (-1 if (x, y) == bad else 1) for x in (0, 1) for y in (0, 1))
        out.append(("CHSH", bad, "+", S)); out.append(("CHSH", bad, "-", -S))
    return out

def broken24(box):
    T = tables(box)
    br = [("POS", k, v) for k, v in T.items() if v < 0]
    br += [c for c in chsh_list(box) if c[3] > 2]
    return br

def local_lp(box):
    T = tables(box)
    rows = [([1] * 16, "=", 1)]
    for (x, y, a, b), v in T.items():
        rows.append(([1 if (w[x] == a and w[2 + y] == b) else 0 for w in WORLDS], "=", v))
    try:
        _, p = lp_max([0] * 16, rows)
    except DegreeError:
        return None
    return p

def check_witness(box, p):
    T = tables(box)
    if any(q < 0 for q in p) or sum(p) != 1: return False
    return all(sum(q for q, w in zip(p, WORLDS) if w[x] == a and w[2 + y] == b) == v for (x, y, a, b), v in T.items())

# the 24 are valid: each holds on every stable reading (so on every mixture, by linearity)
for w in WORLDS:
    det = ((Q(w[0]), Q(w[1])), (Q(w[2]), Q(w[3])), [[Q(w[x] * w[2 + y]) for y in (0, 1)] for x in (0, 1)])
    assert not broken24(det), w

def rbox(rng, den):
    r = lambda: Q(rng.randint(-den, den), den)
    return ((r(), r()), (r(), r()), [[r(), r()], [r(), r()]])

def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    N = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
    n = n_local = n_nonlocal = bad = 0; kinds = {}; t0 = time.time()
    while n < N:
        box = rbox(rng, rng.choice([4, 6, 10, 12]))
        if not positivity(box): continue                                       # Fine is about valid tables
        n += 1
        p = local_lp(box); br = broken24(box)
        if p is not None:
            ok = check_witness(box, p) and not br; n_local += 1
        else:
            ok = bool(br); n_nonlocal += 1
            for c in br: kinds[c[0]] = kinds.get(c[0], 0) + 1
        if not ok:
            bad += 1
            if bad <= 3: print("COUNTEREXAMPLE?", box, "lp local:", p is not None, "broken:", br[:3])
    print(f"{n} valid boxes (biased marginals included): local {n_local} (each with a checked joint distribution), "
          f"nonlocal {n_nonlocal} (each breaks a CHSH: {kinds.get('CHSH', 0)} breaks); disagreements {bad}; {time.time() - t0:.0f} s")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
