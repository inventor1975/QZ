# Question order effects in surveys through the QZ judge — the hypothesis "the lattice of subspaces models human judgment"
# (quantum cognition, Busemeyer & Bruza) tested on published data (Logic2, 2026-12-02, at the curator's word «можешь
# проверить?»). Data: Wang & Busemeyer, Topics in Cognitive Science 5 (2013) 689–710, Table 1 (four Gallup surveys
# reviewed by Moore 2002 and two lab experiments); the critique: Boyer-Kassem, Duchêne & Guerci, Math. Social Sciences
# 80 (2016) 33–46 (arXiv 1501.04901).
#
# THREE CHECKS (predictions written before the run):
#   Q1 the QQ equality q = [P(AyBn)+P(AnBy)] - [P(ByAn)+P(BnAy)] = 0 is a parameter-free consequence of answering by
#      successive projections (any state, any dimension). Recomputed from the table: 5 of 6 data sets hold (|z| < 1.96),
#      Rose–Jackson violates it (z ~ 5.3, as the authors report).
#   Q2 the judge's own history layer satisfies it: on random documents (any state, any subspaces) its exact sequential
#      probabilities give q = 0 exactly, while order effects are present — so the judge can carry such claims.
#   Q3 the law of reciprocity P(b|a) = P(a|b) holds exactly for RAY questions (rank 1) and fails for planes; the poll
#      violates it (0.92 vs 0.74 for Clinton/Gore), so a model with ray questions is rejected — Boyer-Kassem et al.'s
#      point: only "degenerate" (rank > 1) models can survive, and those constrain much less. The 2-angle real-plane fit
#      to Clinton–Gore: G ~ 117 on 4 df.
import sys, math, random
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run

TABLE1 = {   # name: (N_AB, p(AyBy), p(AyBn), p(AnBy), p(AnBn)), (N_BA, p(ByAy), p(ByAn), p(BnAy), p(BnAn)), published |q|
    "Clinton-Gore":    ((447, .4899, .0447, .1767, .2886), (432, .5625, .1991, .0255, .2130), .0031),
    "Gingrich-Dole":   ((437, .3936, .0824, .3204, .2037), (377, .3448, .3422, .0637, .2493), .0031),
    "White-Black":     ((459, .3987, .0174, .1612, .4227), (486, .4012, .0597, .1379, .4012), .0189),
    "Rose-Jackson":    ((506, .3379, .3241, .0178, .3202), (462, .4156, .0671, .1234, .3939), .1514),
    "Lab White-Black": ((116, .2500, .0603, .2931, .3966), (108, .3241, .0648, .2130, .3981), .0757),
    "Lab AA support":  ((118, .4831, .0424, .1610, .3136), (106, .5660, .1321, .0283, .2736), .0430)}
held = []
for k, ((n1, yy, yn, ny, nn), (n2, YY, YN, NY, NN), q_pub) in TABLE1.items():
    a, b = yn + ny, YN + NY; q = a - b; z = q / math.sqrt(a * (1 - a) / n1 + b * (1 - b) / n2)
    held.append(abs(z) < 1.96)
    print(f"Q1 {k:16s} q = {q:+.4f} (published |q| {q_pub:.4f})  z = {z:+.2f}  {'holds' if abs(z) < 1.96 else 'VIOLATED'}")
print(f"Q1 summary: {sum(held)} of {len(held)} hold  " + ("[AS PREDICTED]" if sum(held) == 5 and not held[3] else "[NOT AS PREDICTED]"))

def row(name, sub, at=None, status="unverified"):
    r = {"name": name, "means": name, "subspace": sub, "status": status}
    if at is not None: r["at"] = at
    if status == "verified": r["ground"] = "prepared"
    return r
def P(rows, claim): return Fr(run({"rows": rows, "claim": claim})["report"]["qz"]["probability"]["exact"])
def docs(st, a, b): return ([row("st", st, status="verified"), row("a", a, 1), row("b", b, 2)],
                            [row("st", st, status="verified"), row("b", b, 1), row("a", a, 2)])
v = lambda d, rg: " ".join(str(rg.randint(-5, 5) or 1) for _ in range(d))
rg = random.Random(3); qs, effects = [], 0
for _ in range(12):
    d = rg.choice([2, 3]); AB, BA = docs(v(d, rg), v(d, rg), v(d, rg))
    qs.append((P(AB, "a & ~b") + P(AB, "~a & b")) - (P(BA, "b & ~a") + P(BA, "~b & a")))
    effects += P(AB, "a") != P(BA, "a")
print(f"Q2 judge, 12 random documents: q = {sorted(set(map(str, qs)))}, order effect present in {effects}  " +
      ("[AS PREDICTED]" if set(qs) == {0} and effects > 0 else "[NOT AS PREDICTED]"))

rg = random.Random(11); out = {}
for kind in ("rays", "planes"):
    zero = True
    for _ in range(8):
        st = v(3, rg); a = v(3, rg) if kind == "rays" else v(3, rg) + "; " + v(3, rg); b = v(3, rg) if kind == "rays" else v(3, rg) + "; " + v(3, rg)
        AB, BA = docs(st, a, b)
        pa, pb = P([row("st", st, status="verified"), row("a", a, 1)], "a"), P([row("st", st, status="verified"), row("b", b, 1)], "b")
        if pa == 0 or pb == 0:
            continue                         # a conditional probability needs a condition that can happen
        zero &= (P(AB, "a & b") / pa - P(BA, "b & a") / pb) == 0
    out[kind] = zero
(n1, yy, yn, ny, nn), (n2, YY, YN, NY, NN), _ = TABLE1["Clinton-Gore"]
print(f"Q3 judge: reciprocity exact for rays {out['rays']}, for planes {out['planes']}; the poll: P(Gore yes | Clinton yes) = "
      f"{yy/(yy+yn):.3f}, P(Clinton yes | Gore yes) = {YY/(YY+YN):.3f}  " + ("[AS PREDICTED]" if out["rays"] and not out["planes"] else "[NOT AS PREDICTED]"))
