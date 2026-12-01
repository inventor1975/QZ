# Literature dataset (Logik2, 2026-11-28): every published value the QZ work leans on, recomputed independently and
# EXACTLY (sympy / Fractions; no judge code). One line per value: published, ours, match. Run: python3 literature_check.py
import itertools, sympy as sp
from fractions import Fraction as Fr
rows = []
def rec(name, published, ours, source, note=""):
    ok = sp.simplify(sp.nsimplify(published) - sp.nsimplify(ours)) == 0 if not isinstance(published, str) else (published == ours)
    rows.append((name, str(published), str(ours), "MATCH" if ok else "MISMATCH", source, note))
I2 = sp.eye(2); X = sp.Matrix([[0, 1], [1, 0]]); Y = sp.Matrix([[0, -sp.I], [sp.I, 0]]); Z = sp.Matrix([[1, 0], [0, -1]])
P = {"I": I2, "X": X, "Y": Y, "Z": Z}
kron = lambda *ms: sp.Matrix(sp.kronecker_product(*ms))
op = lambda s: kron(*[P[c] for c in s])
# CHSH: classical 3/4 (16 deterministic strategies), quantum (2+√2)/4
best = max(sum(1 for x in (0, 1) for y in (0, 1) if (a[x] ^ b[y]) == (x & y)) for a in itertools.product((0, 1), repeat=2) for b in itertools.product((0, 1), repeat=2))
rec("CHSH classical win probability", sp.Rational(3, 4), sp.Rational(best, 4), "Clauser-Horne-Shimony-Holt 1969 (standard)")
th = sp.pi / 8
rec("CHSH quantum win probability (Tsirelson)", (2 + sp.sqrt(2)) / 4, sp.simplify(sp.cos(th) ** 2), "Tsirelson 1980 (standard)", "optimal angles: win = cos²(π/8)")
# Peres–Mermin square
sq = [["XI", "IX", "XX"], ["IZ", "ZI", "ZZ"], ["XZ", "ZX", "YY"]]
prod = lambda ss: sp.prod([op(s) for s in ss], start=sp.eye(4))
sign = lambda M: "+I" if M == sp.eye(4) else "-I" if M == -sp.eye(4) else "?"
rec("Peres–Mermin rows / columns", "+I+I+I/+I+I-I", "".join(sign(prod(r)) for r in sq) + "/" + "".join(sign(prod([sq[i][j] for i in range(3)])) for j in range(3)), "Mermin 1990, Peres 1990")
# GHZ
g = sp.Matrix([1, 0, 0, 0, 0, 0, 0, 1]) / sp.sqrt(2)
rec("GHZ ⟨XXX⟩,⟨XYY⟩,⟨YXY⟩,⟨YYX⟩", "1,-1,-1,-1", ",".join(str(sp.simplify((g.H * op(s) * g)[0])) for s in ["XXX", "XYY", "YXY", "YYX"]), "Greenberger-Horne-Zeilinger 1989; Mermin 1990")
# Kochen–Specker sets
from ks18_set import bases as B18, vecs as V18
import collections
cnt18 = collections.Counter(v for b in B18 for v in b)
col18 = sum(1 for bits in itertools.product((0, 1), repeat=18) if all(sum(bits[V18.index(v)] for v in b) == 1 for b in B18))
rec("Cabello 18: rays / bases / each in 2 / colourings", "18/9/True/0", f"{len(V18)}/{len(B18)}/{set(cnt18.values()) == {2}}/{col18}", "Cabello-Estebaranz-García-Alcaine 1996, quant-ph/9706009")
import peres33 as P33
rec("Peres 33: rays / triads / KS-colourable", "33/16/False", f"{len(P33.R)}/{len(P33.triads)}/{P33.colourable()}", "Peres 1991 (via arXiv 0909.4502)")
# Hardy (our rational state) and the optimum
psi = sp.Matrix([1, 1, 1, 0]) / sp.sqrt(3)
pz = lambda plus: (I2 + (1 if plus else -1) * Z) / 2; px = lambda plus: (I2 + (1 if plus else -1) * X) / 2
hp = lambda A, Bm: sp.simplify((psi.T * kron(A, Bm) * psi)[0])
rec("Hardy state: P(z1,¬x2), P(¬x1,z2), P(¬z1,¬z2), P(¬x1,¬x2)", "0,0,0,1/12", ",".join(str(hp(*ab)) for ab in [(pz(1), px(0)), (px(0), pz(1)), (pz(0), pz(0)), (px(0), px(0))]), "Hardy 1993 (this state: standard textbook example)")
# KCBS pentagram: classical 2 (independence number of C5), quantum √5
alpha = max(sum(s) for s in itertools.product((0, 1), repeat=5) if all(not (s[k] and s[(k + 1) % 5]) for k in range(5)))
rec("KCBS classical bound (α(C5))", 2, alpha, "Klyachko-Can-Binicioğlu-Shumovsky 2008")
c = sp.cos(sp.pi / 5); t2 = c / (1 + c)          # cos²θ of the pentagram cone, state (0,0,1)
# cos²θ is the VERTICAL part (θ from the symmetry axis); a first version had the two parts swapped and its own
# orthogonality check caught it (neighbours orthogonal: False, value 5 − √5)
vk = [sp.Matrix([sp.sqrt(1 - t2) * sp.cos(4 * sp.pi * k / 5), sp.sqrt(1 - t2) * sp.sin(4 * sp.pi * k / 5), sp.sqrt(t2)]) for k in range(5)]
orth_ok = all(sp.simplify(vk[k].dot(vk[(k + 1) % 5])) == 0 for k in range(5))
qsum = sp.nsimplify(sp.simplify(sum((v[2] ** 2) for v in vk)))
rec("KCBS quantum value Σ p_k (and neighbours orthogonal)", sp.sqrt(5), qsum, "KCBS 2008; arXiv 1006.0500", f"neighbours orthogonal: {orth_ok}")
# Yu–Oh
import yuoh_inequality as YO
rec("Yu–Oh quantum value (state-independent)", sp.Rational(25, 3), "25/3" if YO.O == [[Fr(25, 3) * int(i == j) for j in range(3)] for i in range(3)] else YO.O, "Yu-Oh PRL 108, 030402 (2012)", "sum over ORDERED pairs with 1/4")
rec("Yu–Oh non-contextual maximum", 8, YO.best, "Yu-Oh 2012")
# three boxes and pigeonhole (ABL)
def abl(pre, post, Pm):
    a = abs((post.H * Pm * pre)[0]) ** 2; b = abs((post.H * (sp.eye(Pm.shape[0]) - Pm) * pre)[0]) ** 2; return sp.simplify(a / (a + b))
pre3 = sp.Matrix([1, 1, 1]); post3 = sp.Matrix([1, 1, -1])
rec("three-box ABL P(box1), P(box2), P(box3)", "1,1,1/5", ",".join(str(abl(pre3, post3, sp.diag(*[int(i == k) for i in range(3)]))) for k in range(3)), "Aharonov-Vaidman 1991", "box 3 value computed, not checked against a source")
pre8 = sp.ones(8, 1); post8 = sp.Matrix([sp.I ** bin(k).count("1") for k in range(8)])
same = lambda i, j: sp.diag(*[int(((k >> (2 - i)) & 1) == ((k >> (2 - j)) & 1)) for k in range(8)])
rec("pigeonhole ABL P(pair same), 3 pairs", "0,0,0", ",".join(str(abl(pre8, post8, same(i, j))) for i, j in [(0, 1), (0, 2), (1, 2)]), "Aharonov et al. PNAS 113 (2016) 532")
# Cheshire cat, the PAPER's conventions: |±> = (|H> ± i|V>)/√2, σ_z = |+><+| − |−><−|
Lv, Rv, H, V = sp.Matrix([1, 0]), sp.Matrix([0, 1]), sp.Matrix([1, 0]), sp.Matrix([0, 1])
pre = (sp.I * kron(Lv, H) + kron(Rv, H)) / sp.sqrt(2); post = (kron(Lv, H) + kron(Rv, V)) / sp.sqrt(2)
pl, mi = (H + sp.I * V) / sp.sqrt(2), (H - sp.I * V) / sp.sqrt(2)
sz = pl * pl.H - mi * mi.H; PL, PR = Lv * Lv.T, Rv * Rv.T
w = lambda A: sp.simplify((post.H * A * pre)[0] / (post.H * pre)[0])
rec("Cheshire weak values Π_L, Π_R, σ_z^(L), σ_z^(R)", "1,0,0,1", ",".join(str(w(kron(*m))) for m in [(PL, I2), (PR, I2), (PL, sz), (PR, sz)]), "Aharonov-Popescu-Rohrlich-Skrzypczyk NJP 15 (2013) 113015, eqs. (1)-(9)", "my earlier −i came from MY diagonal basis; the paper's basis is circular")
w1 = max(len(r[0]) for r in rows)
for r in rows: print(f"{r[3]:8} {r[0]:{w1}}  published {r[1]:20} ours {r[2]:20}  [{r[4]}]" + (f"  ({r[5]})" if r[5] else ""))
print(f"\n{sum(r[3] == 'MATCH' for r in rows)} / {len(rows)} match")
