# The 18-vector KS set: Cabello, Estebaranz, García-Alcaine, PLA 212 (1996), arXiv quant-ph/9706009, eqs. (1)-(9),
# read from ar5iv 2026-11-28. Checked below, independently of the judge: orthogonality and "each vector in 2 bases".
import itertools, collections
B = ["0 0 0 1|0 0 1 0|1 1 0 0|1 -1 0 0", "0 0 0 1|0 1 0 0|1 0 1 0|1 0 -1 0",
     "1 -1 1 -1|1 -1 -1 1|1 1 0 0|0 0 1 1", "1 -1 1 -1|1 1 1 1|1 0 -1 0|0 1 0 -1",
     "0 0 1 0|0 1 0 0|1 0 0 1|1 0 0 -1", "1 -1 -1 1|1 1 1 1|1 0 0 -1|0 1 -1 0",
     "1 1 -1 1|1 1 1 -1|1 -1 0 0|0 0 1 1", "1 1 -1 1|-1 1 1 1|1 0 1 0|0 1 0 -1",
     "1 1 1 -1|-1 1 1 1|1 0 0 1|0 1 -1 0"]
bases = [[tuple(int(c) for c in v.split()) for v in b.split("|")] for b in B]
def ray(v):                                    # a ray: sign-normalised (first nonzero component positive)
    s = next(c for c in v if c); return tuple(c if s > 0 else -c for c in v)
bases = [[ray(v) for v in b] for b in bases]
vecs = sorted({v for b in bases for v in b})
if __name__ == "__main__":
    dot = lambda u, w: sum(a * b for a, b in zip(u, w))
    assert all(dot(u, w) == 0 for b in bases for u, w in itertools.combinations(b, 2)), "not orthogonal"
    cnt = collections.Counter(v for b in bases for v in b)
    assert len(vecs) == 18 and set(cnt.values()) == {2}, (len(vecs), cnt)
    # classical: no 0/1 assignment with exactly one 1 per basis (18 vectors x 2 = 36 slots, 9 bases odd: parity)
    sat = sum(1 for bits in itertools.product((0, 1), repeat=18)
              if all(sum(bits[vecs.index(v)] for v in b) == 1 for b in bases))
    print(f"18 vectors, 9 bases, all orthogonal, each vector in 2 bases; classical assignments: {sat}")
