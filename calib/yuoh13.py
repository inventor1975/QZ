# Falsification test for F2 (Logik2, 2026-11-28): the Yu–Oh 13 rays in R^3 (PRL 108, 030402 (2012)) - state-independent
# contextuality that is NOT a Kochen–Specker set (colourable). If F2 said "lattice true <=> contextual", this set
# would break it. Vectors from the paper's description; checked here (count, triads, colourability).
import itertools, sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../ZTL"))
V = [(1,0,0),(0,1,0),(0,0,1),(0,1,-1),(0,1,1),(1,0,-1),(1,0,1),(1,-1,0),(1,1,0),(1,1,1),(-1,1,1),(1,-1,1),(1,1,-1)]
dot = lambda u, w: sum(a*b for a, b in zip(u, w))
O = lambda i, j: dot(V[i], V[j]) == 0
pairs = [(i, j) for i, j in itertools.combinations(range(13), 2) if O(i, j)]
triads = [t for t in itertools.combinations(range(13), 3) if all(O(a, b) for a, b in itertools.combinations(t, 2))]
def colourings():
    n = 0
    for bits in itertools.product((0, 1), repeat=13):
        if any(bits[i] and bits[j] for i, j in pairs): continue
        if all(sum(bits[k] for k in t) == 1 for t in triads): n += 1
    return n
from qz_judge import Lattice
from ztljudge import formalize
L = Lattice({f"v{i}": ("subspace", " ".join(map(str, v))) for i, v in enumerate(V)}); S = L.S
ex = lambda x, y: f"(~v{x} | (v{x} & ~v{y}))"
phi = " & ".join(["(" + " | ".join(f"v{k}" for k in t) + ")" for t in triads] + [ex(i, j) + " & " + ex(j, i) for i, j in pairs])
val = L.value(formalize(phi))
lat = "true" if S.leq(S.full, val) else ("false" if S.leq(S.full, S.comp(val)) else "undetermined")
print(f"Yu–Oh: rays {len(V)}, orthogonal pairs {len(pairs)}, complete triads {len(triads)}, classical colourings {colourings()}, lattice {lat}")
