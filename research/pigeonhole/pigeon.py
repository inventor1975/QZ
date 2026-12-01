# Quantum pigeonhole (Aharonov et al., PNAS 2016), exact, unnormalised.
# pre: each particle |+> = |0>+|1>  (amplitude 1 on both boxes)
# post: each particle <+i| ; <+i|0> = 1, <+i|1> = -i   (conjugate of |0> + i|1>)
from itertools import product
c = {0: 1, 1: -1j}
def amp(pred):   # <phi| Pi |psi> for a projector diagonal in the box basis: sum over x satisfying pred
    return sum(c[x[0]]*c[x[1]]*c[x[2]] for x in product((0,1),repeat=3) if pred(x))
pairs = [(0,1),(1,2),(0,2)]
print("total <phi|psi> =", amp(lambda x: True), " |.|^2 =", abs(amp(lambda x: True))**2)
for (i,j) in pairs:
    s = amp(lambda x: x[i]==x[j]); d = amp(lambda x: x[i]!=x[j])
    print(f"pair {i+1}{j+1} measured alone: same amp={s}, diff amp={d}  -> P(same)={abs(s)**2/(abs(s)**2+abs(d)**2)}")
print("all three pairs different (basis states):", [x for x in product((0,1),repeat=3) if all(x[i]!=x[j] for i,j in pairs)])
# measure two pairs jointly: 12 and 23
for o12 in ('same','diff'):
  for o23 in ('same','diff'):
    f=lambda x,o12=o12,o23=o23: ((x[0]==x[1])==(o12=='same')) and ((x[1]==x[2])==(o23=='same'))
    a=amp(f); print(f"joint 12={o12},23={o23}: amp={a}, |amp|^2={abs(a)**2}")
# measure all three jointly
for o in product(('s','d'),repeat=3):
    f=lambda x,o=o: all((x[i]==x[j])==(oo=='s') for (i,j),oo in zip(pairs,o))
    a=amp(f)
    if a!=0: print("joint all", o, "amp", a, abs(a)**2)
