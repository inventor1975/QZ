# Tsirelson's bound through ZTL's certificate kernel (zcertify.check, rule proved in lean/ZCertify.lean).
# The SEARCH is here, outside the kernel (it may be wrong; only what the kernel checks counts).
# Rotation invariance: S depends on angle differences only, so a0 = 0 loses nothing (an argument, not checked here).
import sys, time
from fractions import Fraction as F
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import zcertify as ZC
from znumjudge import _parse_arith, parse_quantities
def fs(x): return f"{x.numerator}/{x.denominator}" if isinstance(x, F) and x.denominator != 1 else str(x)
S = "cos(0 - b0) + cos(0 - b1) + cos(a1 - b0) - cos(a1 - b1)"
TWO_PI = F(62832, 10000)
sheet = ", ".join(f"{n}=[0,{fs(TWO_PI)}] credit" for n in ("a1", "b0", "b1"))
qs = parse_quantities(sheet)[0]
expr = _parse_arith(S, qs)
def search(expr, qs, op, bound, depth):
    names = sorted(n for n in ZC._names(expr) if n in qs)
    box = {n: (qs[n]["lo"], qs[n]["hi"]) for n in names}
    def go(piece, d):
        r = ZC._reading(expr, qs, piece)
        if r is not None and r[1] <= bound: return {"leaf": "interval"}
        if d == 0: return None
        n = max(piece, key=lambda k: piece[k][1] - piece[k][0]); lo, hi = piece[n]; at = (lo + hi) / 2
        a = go(dict(piece, **{n: (lo, at)}), d - 1)
        if a is None: return None
        b = go(dict(piece, **{n: (at, hi)}), d - 1)
        if b is None: return None
        return {"split": n, "at": fs(at), "lo": a, "hi": b}
    return go(box, depth)
def size(t): return 1 if "leaf" in t else size(t["lo"]) + size(t["hi"])
if __name__ == "__main__":
  for c, depth in [(F(3), 30), (F(29, 10), 30), (F(285, 100), 36), (F(283, 100), 42)]:
      t = time.time(); cert = search(expr, qs, "<=", c, depth); ts = time.time() - t
      if cert is None: print(f"S <= {float(c)}: searcher found no certificate (depth {depth}, {ts:.0f}s) — proves nothing"); continue
      t = time.time(); ok = ZC.check(expr, qs, "<=", c, cert); tk = time.time() - t
      print(f"S <= {float(c)}: certificate {size(cert)} pieces (search {ts:.0f}s); KERNEL: {ok[0]} {ok[1:]} ({tk:.0f}s)", flush=True)
