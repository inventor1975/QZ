# K6 lattice layer: the 33 rays as subspace rows (√2 = r2, exact), Sasaki exclusivity, per-triad and whole; numpy check;
# mutant (1,1,√2) -> (1,1,1).
import sys, itertools, time
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../ZTL"))
import peres33 as P
from qz_judge import Lattice
from ztljudge import formalize
def run(R, label):
    O = lambda i, j: P.dot(R[i], R[j]) == (0, 0)
    triads = [t for t in itertools.combinations(range(len(R)), 3) if O(t[0], t[1]) and O(t[0], t[2]) and O(t[1], t[2])]
    T0 = [t for t in itertools.combinations(range(len(P.R)), 3)
          if all(P.dot(P.R[a], P.R[b]) == (0, 0) for a, b in itertools.combinations(t, 2))]   # the ORIGINAL triads
    obs = {f"v{i}": ("subspace", " ".join(map(str, v))) for i, v in enumerate(R)}
    t = time.time(); L = Lattice(obs); S = L.S
    def ex1(tr):
        a = [f"v{i}" for i in tr]
        return "(" + " & ".join(["(" + " | ".join(a) + ")"] + [f"(~{x} | ({x} & ~{y}))" for x, y in itertools.permutations(a, 2)]) + ")"
    rd = lambda val: "T" if S.leq(S.full, val) else ("F" if S.leq(S.full, S.comp(val)) else "U")
    per = "".join(rd(L.value(formalize(ex1(tr)))) for tr in T0)          # judge the ORIGINAL 16 triads on these rays
    whole = rd(L.value(formalize(" & ".join(ex1(tr) for tr in T0))))
    fl = lambda v: np.array([P.val(c) for c in v], float)
    npc = "".join("T" if np.allclose(sum(np.outer(fl(R[i]), fl(R[i])) / fl(R[i]).dot(fl(R[i])) for i in tr), np.eye(3)) else "F" for tr in T0)
    print(f"{label}: whole={whole} per-triad={per} | numpy={npc} | {time.time()-t:.1f}s")
if __name__ == "__main__":
    run(P.R, "K6 Peres 33")
    k = P.R.index((1, 1, "r2")); Rm = list(P.R); Rm[k] = (1, 1, 1)
    run(Rm, "mutant (1,1,√2)->(1,1,1)")
