# qz31_gen — writes tools/gen/QZ31.agda.in: the ring holes ⟪R …⟫ of Q.QZ31 (Peres' criterion), their two sides built by
# MIRRORING the Agda definitions (cadd, cmul, cj, csc, s2) on strings, so the normaliser's denotation is the goal itself.
# Then: python3 tools/gen/agdagen.py tools/gen/QZ31.agda.in Q/QZ31.agda (sympy checks each identity first).
import pathlib
T = pathlib.Path(__file__).resolve().parent

def cadd(z, w): return (f"({z[0]}) + ({w[0]})", f"({z[1]}) + ({w[1]})")
def cmul(z, w): return (f"({z[0]})*({w[0]}) + -(({z[1]})*({w[1]}))", f"({z[0]})*({w[1]}) + ({z[1]})*({w[0]})")
def cj(z): return (z[0], f"-({z[1]})")
def csc(p, z): return (f"({p})*({z[0]})", f"({p})*({z[1]})")
CZ = ("0", "0")
def s2(f): return cadd(cadd(f(0, 0), f(0, 1)), cadd(f(1, 0), f(1, 1)))
def at(n): return (n + "r", n + "i")
def atoms(pairs): return "; ".join(f"{n}r=fst {t}; {n}i=snd {t}" for n, t in pairs)
def hole(spec, l, r): return f"⟪R {spec} | {l} | {r}⟫"
def pair(spec, L, R): return f"(cong₂ _,_ {hole(spec, L[0], R[0])} {hole(spec, L[1], R[1])})"

H = {}
# term-fact
sp = atoms([("vik", "vik"), ("vjl", "vjl"), ("ai", "ai"), ("aj", "aj"), ("bk", "bk"), ("bl", "bl")])
vik, vjl, ai, aj, bk, bl = map(at, ["vik", "vjl", "ai", "aj", "bk", "bl"])
H["TERM"] = pair(sp, cmul(cmul(cj(vik), cmul(cmul(ai, cj(aj)), cmul(bl, cj(bk)))), vjl),
                 cmul(cj(cmul(cmul(cj(ai), bk), vik)), cmul(cmul(cj(aj), bl), vjl)))
# sum-fact
ys = [("y%d%d" % (i, k), "(y %d %d)" % (i, k)) for i in (0, 1) for k in (0, 1)]
sp = atoms(ys)
y = lambda i, k: at("y%d%d" % (i, k))
H["SUM"] = pair(sp, s2(lambda i, k: s2(lambda j, l: cmul(cj(y(i, k)), y(j, l)))), cmul(cj(s2(y)), s2(y)))
# norm-re
sp = atoms([("w", "w")]); w = at("w")
H["NORM"] = hole(sp, cmul(cj(w), w)[0], "(wr)*(wr) + (wi)*(wi)")
# term-add, term-sc, term-zero
sp = atoms([("x", "x"), ("y", "y"), ("p", "p"), ("q", "q")]); x, yy, p, q = map(at, ["x", "y", "p", "q"])
H["TADD"] = pair(sp, cmul(cmul(cj(x), cadd(p, q)), yy), cadd(cmul(cmul(cj(x), p), yy), cmul(cmul(cj(x), q), yy)))
sp = atoms([("x", "x"), ("y", "y"), ("q", "q")]) + "; c=c"
H["TSC"] = pair(sp, cmul(cmul(cj(x), csc("c", q)), yy), csc("c", cmul(cmul(cj(x), q), yy)))
sp = atoms([("x", "x"), ("y", "y")])
H["TZERO"] = pair(sp, cmul(cmul(cj(x), CZ), yy), CZ)
# s2-add, s2-sc, s2-zero
fs = [("f%d%d" % (i, k), "(f %d %d)" % (i, k)) for i in (0, 1) for k in (0, 1)]
gs = [("g%d%d" % (i, k), "(g %d %d)" % (i, k)) for i in (0, 1) for k in (0, 1)]
fa = lambda i, k: at("f%d%d" % (i, k)); ga = lambda i, k: at("g%d%d" % (i, k))
H["S2ADD"] = pair(atoms(fs + gs), s2(lambda i, k: cadd(fa(i, k), ga(i, k))), cadd(s2(fa), s2(ga)))
H["S2SC"] = pair(atoms(fs) + "; c=c", s2(lambda i, k: csc("c", fa(i, k))), csc("c", s2(fa)))
H["S2ZERO"] = pair("", s2(lambda i, k: CZ), CZ)
# bell-value: dg and vb as constants
def dg(i, k): return "1" if (i, k) in ((0, 0), (1, 1)) else "0"
def vb(i, k): return ("1", "0") if (i, k) == (0, 1) else (("-(1)", "0") if (i, k) == (1, 0) else ("0", "0"))
def bell2(i, k, j, l): return (f"({dg(i, k)})*({dg(j, l)})", "0")
def pt_bell(i, k, j, l): return bell2(i, l, j, k)
form_b = s2(lambda i, k: s2(lambda j, l: cmul(cmul(cj(vb(i, k)), pt_bell(i, k, j, l)), vb(j, l))))
H["BELL"] = pair("", form_b, ("-((1) + (1))", "0"))

src = (T / "QZ31.agda.skel").read_text()
for k, v in H.items(): src = src.replace("@" + k + "@", v)
(T / "QZ31.agda.in").write_text(src)
print("wrote", T / "QZ31.agda.in")
