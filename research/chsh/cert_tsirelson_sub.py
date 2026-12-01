# The four strips holding the maxima (a1 = pi/2, 3pi/2 sit on the 7|8 and 23|24 seams), each cut into 6 sub-strips.
import sys, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "."))
import cert_tsirelson as CT
import zcertify as ZC
C = F(283, 100); N = 32; M = 6; TOP = F(62832, 10000)
JOBS = [(k, j) for k in (7, 8, 23, 24) for j in range(M)]
def sub(kj):
    k, j = kj
    lo = TOP * k / N + TOP / N * j / M; hi = TOP * k / N + TOP / N * (j + 1) / M
    qk = dict(CT.qs, a1=dict(CT.qs["a1"], lo=lo, hi=hi))
    t = time.time(); cert = CT.search(CT.expr, qk, "<=", C, 60); ts = time.time() - t
    if cert is None: return (k, j, None, 0, ts, 0)
    t = time.time(); ok = ZC.check(CT.expr, qk, "<=", C, cert); tk = time.time() - t
    return (k, j, ok[0], CT.size(cert), ts, tk)
if __name__ == "__main__":
    tot = 0; allok = True
    with Pool(24) as p:
        for k, j, ok, n, ts, tk in p.imap_unordered(sub, JOBS):
            print(f"strip {k:2d}.{j}: kernel {ok}, {n} pieces (search {ts:.0f}s, kernel {tk:.0f}s)", flush=True)
            tot += n; allok = allok and bool(ok)
    print(f"sub-strips of 7, 8, 23, 24: {'KERNEL TRUE on all' if allok else 'NOT ALL'} {len(JOBS)}, {tot} pieces")
