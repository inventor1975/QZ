# S <= 2.83 over all angles, a1 cut into N strips; each strip: search (outside) + zcertify.check (kernel) on that strip.
# The strips tile [0, 62832/10000] in a1 (lo of strip k+1 = hi of strip k, exact fractions): the cover is assembled here.
import sys, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "."))
import cert_tsirelson as CT   # reuses expr, qs, search, size (guarded: its loop runs only as __main__)
import zcertify as ZC
C = F(283, 100); N = 32; TOP = F(62832, 10000)
def strip(k):
    lo, hi = TOP * k / N, TOP * (k + 1) / N
    qk = dict(CT.qs, a1=dict(CT.qs["a1"], lo=lo, hi=hi))
    t = time.time(); cert = CT.search(CT.expr, qk, "<=", C, 60); ts = time.time() - t
    if cert is None: return (k, None, 0, ts, 0)
    t = time.time(); ok = ZC.check(CT.expr, qk, "<=", C, cert); tk = time.time() - t
    return (k, ok[0], CT.size(cert), ts, tk)
if __name__ == "__main__":
    tot = 0; allok = True
    with Pool(24) as p:
        for k, ok, n, ts, tk in p.imap_unordered(strip, range(N)):
            print(f"strip {k:2d}: kernel {ok}, {n} pieces (search {ts:.0f}s, kernel {tk:.0f}s)", flush=True)
            tot += n; allok = allok and bool(ok)
    print(f"S <= {float(C)} over all angles: {'KERNEL TRUE on all' if allok else 'NOT ALL'} {N} strips, {tot} pieces")
