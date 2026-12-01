# Calibration K5, lattice layer (Logik2, 2026-11-28). The full judge refuses (kernel cap: >10 repeated atoms), so the
# QZ lattice is called directly. Exclusivity is written in the SASAKI form ~a | (a & ~b): it is 1 in the lattice iff
# a ⊥ b (classically it is ~(a & b)). ~(a & b) alone would be 1 for ANY two distinct rays - an empty test.
# Independent check: numpy ranks / projector sums in floats. Mutants: one ray moved off orthogonality.
import sys, itertools
import numpy as np
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../ZTL"))
from ks18_set import bases, vecs
from qz_judge import Lattice
from ztljudge import formalize
def run(bs, vs, label):
    name = {v: f"v{i}" for i, v in enumerate(vs)}
    obs = {name[v]: ("subspace", " ".join(map(str, v))) for v in vs}
    L = Lattice(obs); S = L.S
    def ex1(b):
        a = [name[v] for v in b]
        return "(" + " & ".join(["(" + " | ".join(a) + ")"] + [f"(~{x} | ({x} & ~{y}))" for x, y in itertools.permutations(a, 2)]) + ")"
    per = []
    for b in bs:
        val = L.value(formalize(ex1(b)))
        per.append("T" if S.leq(S.full, val) else ("F" if S.leq(S.full, S.comp(val)) else "U"))
    whole = L.value(formalize(" & ".join(ex1(b) for b in bs)))
    lat = "true" if S.leq(S.full, whole) else ("false" if S.leq(S.full, S.comp(whole)) else "undetermined")
    # independent: numpy - each basis's projectors sum to the identity iff it is an orthonormal resolution
    np_ok = []
    for b in bs:
        P = sum(np.outer(v, v) / np.dot(v, v) for v in map(np.array, b))
        np_ok.append(bool(np.allclose(P, np.eye(4))))
    print(f"{label}: lattice={lat} per-basis={''.join(per)} | numpy resolutions of 1: {''.join('T' if x else 'F' for x in np_ok)}")
if __name__ == "__main__":
    run(bases, vecs, "K5 18 vectors")
    # mutant: move ray (1,1,0,0) to (1,2,0,0) wherever it occurs - bases 1 and 3 stop being orthogonal
    m = {(1, 1, 0, 0): (1, 2, 0, 0)}
    mb = [[m.get(v, v) for v in b] for b in bases]; mv = sorted({v for b in mb for v in b})
    run(mb, mv, "mutant (1,1,0,0)->(1,2,0,0)")
