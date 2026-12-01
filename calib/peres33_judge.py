# K6 through the QZ judge (Logik2, 2026-11-30): Peres's 33 rays as a ZFL document of subspace rows (√2 = r2, exact),
# claim = every orthogonal triad "exactly one" and every other orthogonal pair "not both". Classically
# unsatisfiable (KS); true in the lattice. Since ZTL 59b9bee the kernel admits it (width 25) and decides the stable
# reading by its own solver zcdcl with an LRAT certificate checked by zlrat.
import sys, time, itertools
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, ".")
import peres33 as P
from qz_judge import run
nm = lambda i: f"v{i}"
tri = {(a, b) for t in P.triads for a, b in itertools.combinations(t, 2)}
def ex1(t):
    a = [nm(i) for i in t]
    return "(" + " & ".join(["(" + " | ".join(a) + ")"] + [f"~({x} & {y})" for x, y in itertools.combinations(a, 2)]) + ")"
def doc(R, triads, orth):
    rows = [{"name": nm(i), "means": f"the system has the property of ray {v}", "subspace": " ".join(map(str, v)),
             "status": "unverified"} for i, v in enumerate(R)]
    extra = sorted(orth - {(a, b) for t in triads for a, b in itertools.combinations(t, 2)})
    return {"rows": rows, "claim": " & ".join([ex1(t) for t in triads] + [f"~({nm(i)} & {nm(j)})" for i, j in extra])}
def judge(d, label, want):
    t = time.time(); r = run(d)
    if not r.get("ok"): print(label, "REFUSED:", [i.get("code") for i in r.get("issues", [])]); return
    q = r["report"]["qz"]
    got = (q["kernel"], (q.get("lattice") or {}).get("verdict"))
    print(f"{label}: kernel={q['kernel']} | stable={(q.get('stable') or {}).get('verdict')} | lattice={got[1]} | "
          f"verdict={q['verdict']} | {time.time()-t:.1f}s  [{'AS PREDICTED' if got == want else f'PREDICTED {want}'}]")
if __name__ == "__main__":
    judge(doc(P.R, P.triads, P.orth), "K6 Peres 33 through the QZ judge", ("REFUTED IF STABLE", "true"))
    # control: 8 triads only, so no KS contradiction: the stable reading settles nothing (OPEN), the lattice still true
    judge(doc(P.R, P.triads[:8], P.orth), "control: 8 of the 16 triads", ("OPEN", "true"))
