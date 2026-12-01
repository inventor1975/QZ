# -*- coding: utf-8 -*-
"""QZ probe 1 (2026-11-27, written with AI): the smallest quantum lattice against the ZTL judge, by enumeration.

MO2 = {0, 1, a, a', b, b'}: two contexts, {a, a'} and {b, b'}; the four middle elements are pairwise incomparable.
A RUN asks one context and gets one answer. Every formula over the atoms a, b (~ & |, depth <= 2) is read twice:

  QUANTUM  ~ & | as orthocomplement, meet, join of MO2; in the state s (the answer) the formula is
           true if s <= x, false if s <= x', else undetermined.
  ZTL      the asked atom is T or F by the answer, the unasked atom is Z; the judge gives verdict and disposition.

Nothing is assumed about how the two should relate: the table is printed as it comes out.

MEASURED 2026-11-27 (302 formulas, 4 runs, 1208 judgements):
  one context (296):  the judge's disposition fixes the quantum status with no exception -
        EARNED, EARNED IF STABLE -> true;  REFUTED, REFUTED IF STABLE -> false;  OPEN, ON CREDIT -> undetermined.
  both contexts (912):
        456  EARNED <-> true, REFUTED <-> false (every strict verdict of the judge is the lattice's too);
        312  the lattice decides, the judge says OPEN or ON CREDIT   (a & b: lattice 0; b | ~a at a=T: lattice 1);
         16  IF STABLE and the lattice agree;
         16  IF STABLE, the lattice undetermined   (~b | (a & b) at a=T: every stable reading T, lattice value b');
        112  both undecided.
  Opposite decided verdicts (EARNED-side against false, REFUTED-side against true): 0.
  The letter alone can differ: ~(a | b) at a=F reads T ON CREDIT while the lattice value is 0 (4 cases).
"""
import sys, itertools, collections
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import ztljudge

# ---- MO2 (the same definitions as lean/QuantumWitness.lean) ----
MID = {"a": "A", "A": "a", "b": "B", "B": "b"}          # A = a', B = b'
def neg(x):  return {"0": "1", "1": "0"}.get(x) or MID[x]
def meet(x, y):
    if x == y: return x
    if "0" in (x, y): return "0"
    if x == "1": return y
    if y == "1": return x
    return "0"
def join(x, y): return neg(meet(neg(x), neg(y)))
def leq(x, y): return meet(x, y) == x

# ---- formulas as trees: ("a",) ("b",) ("~",f) ("&",f,g) ("|",f,g) ----
def text(f):
    if len(f) == 1: return f[0]
    if f[0] == "~": return "~" + text(f[1]) if len(f[1]) < 3 else "~(" + text(f[1]) + ")"
    w = lambda g: text(g) if len(g) < 3 else "(" + text(g) + ")"
    return w(f[1]) + " " + f[0] + " " + w(f[2])
def q(f):
    if len(f) == 1: return f[0]
    if f[0] == "~": return neg(q(f[1]))
    return (meet if f[0] == "&" else join)(q(f[1]), q(f[2]))
def atoms(f):
    return {f[0]} if len(f) == 1 else set().union(*[atoms(g) for g in f[1:]])
def classical(f, v):
    if len(f) == 1: return v[f[0]]
    if f[0] == "~": return not classical(f[1], v)
    x, y = classical(f[1], v), classical(f[2], v)
    return (x and y) if f[0] == "&" else (x or y)

def formulas(depth):
    level = [("a",), ("b",)]
    for _ in range(depth):
        new = list(level)
        new += [("~", f) for f in level]
        new += [(op, f, g) for op in "&|" for f in level for g in level]
        seen, level = set(), []
        for f in new:
            if f not in seen: seen.add(f); level.append(f)
    return level

def main(depth=2):
    F = formulas(depth)
    runs = [("a", "T", "a"), ("a", "F", "A"), ("b", "T", "b"), ("b", "F", "B")]   # asked atom, its value, the state
    table = collections.Counter(); first = {}
    for asked, val, state in runs:
        other = "b" if asked == "a" else "a"
        for f in F:
            x = q(f)
            qs = "true" if leq(state, x) else "false" if leq(state, neg(x)) else "undetermined"
            r = ztljudge.judge(text(f), {asked: val, other: "Z"})
            sv = {classical(f, {asked: val == "T", other: o}) for o in (True, False)}
            stable = "T" if sv == {True} else "F" if sv == {False} else "split"
            kind = ("one context, asked" if atoms(f) == {asked} else "one context, unasked" if atoms(f) == {other}
                    else "both contexts")
            key = (kind, qs, r["verdict"], r["disposition"], stable)
            table[key] += 1
            first.setdefault(key, f"{text(f)}   [asked {asked}={val}]  lattice value {x}")
    print(f"formulas: {len(F)} (depth <= {depth}); runs: {len(runs)}; judged: {sum(table.values())}")
    for kind in ("one context, asked", "one context, unasked", "both contexts"):
        print(f"\n== {kind}")
        print(f"   {'quantum':13s} {'ZTL verdict':11s} {'disposition':20s} {'stable reading':14s} count   first example")
        for key in sorted(k for k in table if k[0] == kind):
            _, qs, v, d, st = key
            print(f"   {qs:13s} {v:11s} {d:20s} {st:14s} {table[key]:5d}   {first[key]}")
    return table

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 2)
