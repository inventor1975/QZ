# Calibration K5 (Logik2, 2026-11-28): the 18-vector KS set as a ZFL document, judged by the QZ judge.
# claim = for every basis "exactly one of its four rays": classically unsatisfiable (KS), true in the lattice.
import sys, time, json
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, ".")
from ks18_set import bases, vecs
from qz_judge import run
name = {v: f"v{i}" for i, v in enumerate(vecs)}
def exactly_one(b):
    a = [name[v] for v in b]
    return "(" + " & ".join(["(" + " | ".join(a) + ")"] + [f"~({x} & {y})" for i, x in enumerate(a) for y in a[i+1:]]) + ")"
def doc(bs, status=None):
    rows = [{"name": name[v], "means": f"the system has the property of ray {v}", "subspace": " ".join(map(str, v)),
             "status": "unverified"} for v in vecs]
    return {"rows": rows, "claim": " & ".join(exactly_one(b) for b in bs)}
def judge(bs, label):
    t = time.time(); r = run(doc(bs))
    if not r.get("ok"): print(label, "REFUSED BY FORM:", r.get("issues")); return
    q = r["report"]["qz"]
    print(f"{label}: verdict={q['verdict']} | kernel={q['kernel']} | stable={(q.get('stable') or {}).get('verdict')} "
          f"| lattice={(q.get('lattice') or {}).get('verdict')} | {time.time()-t:.1f}s"
          + (f" | CONTRADICTION {q['CONTRADICTION']}" if q.get("CONTRADICTION") else "") + (f" | {q['kernel_reading']}" if q.get("kernel_reading") else "") + (f" | note {q.get('note')}" if q.get('note') else ""))
if __name__ == "__main__":
    judge(bases, "K5 all 9 bases")
    judge(bases[:8], "control: 8 bases (classically satisfiable?)")
