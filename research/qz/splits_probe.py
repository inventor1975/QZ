# -*- coding: utf-8 -*-
"""QZ probe 8 (2026-11-27, written with AI): the condition of theorem 4 (research/qz/QZ4.lean) against the two-qubit census.

`Splits s [x1..xn]`: s <= (s & x1) | (s & ~x1), and each part splits along the rest. Theorem 4: where the state splits
along the dirty atoms OF THE FORMULA, the kernel's IF STABLE is the lattice's verdict. Here the condition is computed on
exact subspaces for every case of two_qubit_probe (depth <= 2), for the formula's unasked atoms in every order, and
set beside what the stable reading did. The theorem forbids one cell: splits, and the stable reading wrong.

MEASURED 2026-11-27 (77856 cases; the order of the atoms never changed the answer):
                        splits   does not split
  strict already          6952            25488
  stable right             320             1536
  stable undue               0              160
  stable contrary            0                0
  stable silent           2096            41304
  The forbidden cell: 0. All 160 undue stable verdicts lie where the state does not split. The condition is
  sufficient, not necessary: in 1536 cases the stable reading is right without it (x1 & ~x1 with z1 asked).
MEASURED 2026-11-27, theorem 4d - split what the formula's OWN settled atoms say, not the whole state:
                        splits   does not split
  strict already         10600            21840
  stable right            1568              288
  stable undue               0              160
  stable contrary            0                0
  stable silent          13272            30128
  The forbidden cell is 0 again, and 4d covers 1568 of the 1856 right stable verdicts where theorem 4 covered 320:
  a state that is a single ray splits only along questions it already decides, so the whole state is too strict.
"""
import sys, itertools, collections
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import mo2_probe as m, two_qubit_probe as t
from rivals_probe import strong

def splits(S, xs):
    if not xs: return True
    x, rest = xs[0], xs[1:]
    a, b = t.meet(S, x), t.meet(S, t.comp(x))
    return t.leq(S, t.join(a, b)) and splits(a, rest) and splits(b, rest)

def main():
    F = t.formulas(2); Q = {f: t.q(f) for f in F}; AT = {f: m.atoms(f) for f in F}; full = t.rref(t.E)
    tab = collections.Counter(); order_matters = 0; ex = {}; tab_d = collections.Counter(); cache_d = {}
    for asked in t.runs():
        S = full
        for a, s in asked.items(): S = t.meet(S, t.ATOM[a] if s == "T" else t.comp(t.ATOM[a]))
        cache = {}
        for f in F:
            un = tuple(sorted(AT[f] - set(asked)))
            if un not in cache:
                res = [splits(S, [t.ATOM[u] for u in perm]) for perm in itertools.permutations(un)]
                cache[un] = (any(res), len(set(res)) > 1)
            sp, om = cache[un]; order_matters += om
            x = Q[f]; lat = "T" if t.leq(S, x) else "F" if t.leq(S, t.comp(x)) else "U"
            v = {a: asked.get(a, "U") for a in ("z1", "x1", "z2", "x2")}
            g = t.sv(f, v, set(un)); strict = strong(f, v)
            kind = ("strict already" if strict != "U" else "stable silent" if g == "U" else
                    "stable right" if g == lat else "stable undue" if lat == "U" else "stable contrary")
            tab[(sp, kind)] += 1
            # theorem 4d: split "what the formula's own settled atoms say", not the whole state
            mine = tuple(sorted((a, s) for a, s in asked.items() if a in AT[f]))
            if (mine, un) not in cache_d:
                tt = full
                for a, s in mine: tt = t.meet(tt, t.ATOM[a] if s == "T" else t.comp(t.ATOM[a]))
                cache_d[(mine, un)] = any(splits(tt, [t.ATOM[u] for u in perm]) for perm in itertools.permutations(un))
            tab_d[(cache_d[(mine, un)], kind)] += 1
            ex.setdefault((sp, kind), f"{m.text(f)}  asked {asked}")
    print(f"cases: {sum(tab.values())}; cases where the order of the atoms changes the answer: {order_matters}")
    print(f"\n{'':22s} {'splits':>9s} {'does not split':>15s}")
    for kind in ("strict already", "stable right", "stable undue", "stable contrary", "stable silent"):
        print(f"{kind:22s} {tab[(True, kind)]:9d} {tab[(False, kind)]:15d}")
    print(f"\nTHEOREM 4d (split what the formula's own settled atoms say):\n{'':22s} {'splits':>9s} {'does not split':>15s}")
    for kind in ("strict already", "stable right", "stable undue", "stable contrary", "stable silent"):
        print(f"{kind:22s} {tab_d[(True, kind)]:9d} {tab_d[(False, kind)]:15d}")
    print(f"the forbidden cell under 4d: {tab_d[(True, 'stable undue')] + tab_d[(True, 'stable contrary')]}")
    bad = tab[(True, "stable undue")] + tab[(True, "stable contrary")]
    print(f"\nthe cell the theorem forbids (splits, stable reading wrong): {bad}")
    for k in ((False, "stable undue"), (False, "stable right"), (True, "stable right")):
        if k in ex: print(f"   example, {'splits' if k[0] else 'does not split'}, {k[1]}: {ex[k]}")

if __name__ == "__main__":
    main()
