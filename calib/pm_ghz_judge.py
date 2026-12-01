# Calibrations K3 (Peres–Mermin square) and K4 (GHZ / Mermin), full QZ judge (Logik2, 2026-11-28).
# Atom o = "observable o shows +1". A product of three commuting observables = +I means an EVEN number of -1 outcomes,
# i.e. an ODD number of +1 atoms: x3(a,b,c) = a xor b xor c. Product -I: not x3.
import sys, time
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
X = lambda p, q: f"(({p} & ~{q}) | (~{p} & {q}))"
x3 = lambda a, b, c: X(X(a, b), c)
def row(n, obs, status="unverified", sub=None):
    r = {"name": n, "means": f"{obs or 'state'} shows +1" if obs else "the system is in this state", "status": status}
    if obs: r["observable"] = obs
    if sub: r["subspace"] = sub
    if status == "verified": r["ground"] = "prepared"
    return r
def show(label, d, want):
    t = time.time(); r = run(d)
    if not r.get("ok"): print(label, "REFUSED:", r.get("issues")); return
    q = r["report"]["qz"]; got = (q["kernel"], (q.get("stable") or {}).get("verdict"), (q.get("lattice") or {}).get("verdict"))
    print(f"{label}: kernel={got[0]} | stable={got[1]} | lattice={got[2]} | verdict={q['verdict']} | {time.time()-t:.1f}s"
          + ("  [AS PREDICTED]" if got == want else f"  [PREDICTED {want}]") + (f" CONTRADICTION {q['CONTRADICTION']}" if q.get('CONTRADICTION') else ""))
    return q
# K3: rows XI IX XX / IZ ZI ZZ / XZ ZX YY: rows +I, columns +I, +I, -I (column 3: XX·ZZ·YY = -I)
sq = [["XI", "IX", "XX"], ["IZ", "ZI", "ZZ"], ["XZ", "ZX", "YY"]]
nm = {o: o.lower() for r_ in sq for o in r_}
cons = [x3(*[nm[o] for o in r_]) for r_ in sq] + [x3(*[nm[sq[i][j]] for i in range(3)]) for j in range(2)] \
       + ["~" + x3(*[nm[sq[i][2]] for i in range(3)])]
d3 = {"rows": [row(nm[o], o) for r_ in sq for o in r_], "claim": " & ".join(cons)}
show("K3 Peres–Mermin", d3, ("REFUTED IF STABLE", "WITHDRAWN", "true"))
# mutant K3: column 3 claimed +I (wrong sign): classically satisfiable? lattice must NOT say true
d3m = dict(d3, claim=" & ".join(cons[:-1] + [x3(*[nm[sq[i][2]] for i in range(3)])]))
show("K3 mutant (col 3 sign flipped)", d3m, ("?", "?", "false"))
# K4: GHZ state (1,0,0,0,0,0,0,1); XXX = +1, XYY = YXY = YYX = -1 on it; local atoms x1 y1 x2 y2 x3 y3
loc = {"x1": "XII", "y1": "YII", "x2": "IXI", "y2": "IYI", "x3": "IIX", "y3": "IIY"}
ghz = row("ghz", None, "verified", sub="1 0 0 0 0 0 0 1")
c4 = [x3("x1", "x2", "x3"), "~" + x3("x1", "y2", "y3"), "~" + x3("y1", "x2", "y3"), "~" + x3("y1", "y2", "x3")]
d4 = {"rows": [ghz] + [row(a, o) for a, o in loc.items()], "claim": " & ".join(c4)}
show("K4 GHZ/Mermin", d4, ("REFUTED IF STABLE", "WITHDRAWN", "true"))
