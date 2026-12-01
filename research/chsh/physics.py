# CHSH, exact. Phi+ unnormalised (|00>+|11>), <Phi|Phi> = 2. Alice: A0 = Z, A1 = X.
# Bob: B'0 = Z+X, B'1 = Z-X (integer; the real observables are B'/sqrt2, since B'^2 = 2I).
from itertools import product
I = [[1,0],[0,1]]; Zm = [[1,0],[0,-1]]; Xm = [[0,1],[1,0]]
add = lambda A,B,s=1: [[A[i][j]+s*B[i][j] for j in range(2)] for i in range(2)]
mul = lambda A,B: [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
phi = lambda i,j: 1 if i == j else 0
def corr(A, B):
    return sum(phi(i,j)*A[i][k]*B[j][l]*phi(k,l) for i,j,k,l in product(range(2), repeat=4))
Bp = [add(Zm,Xm), add(Zm,Xm,-1)]; Al = [Zm, Xm]
print("<Phi|Phi> =", corr(I,I))
print("B'0^2 =", mul(Bp[0],Bp[0]), " B'1^2 =", mul(Bp[1],Bp[1]))
c = {(x,y): corr(Al[x], Bp[y]) for x in range(2) for y in range(2)}
print("c'(x,y) = <Phi|A_x (x) B'_y|Phi> :", c)
Sp = c[0,0] + c[0,1] + c[1,0] - c[1,1]
print("S' =", Sp, "; S = S'/(<Phi|Phi>*sqrt2) ; S^2 =", Sp*Sp, "/", (2*2)*2, "=", Sp*Sp/8)
print("marginals <A_x (x) I>:", [corr(A,I) for A in Al], " <I (x) B'_y>:", [corr(I,B) for B in Bp])
# classical: all 16 deterministic strategies
best = []
for a0,a1,b0,b1 in product([0,1], repeat=4):
    a, b = (a0,a1), (b0,b1)
    wins = sum(((a[x]^b[y]) == (x&y)) for x in range(2) for y in range(2))
    best.append(wins)
print("classical wins over 16 strategies: max", max(best), "histogram", {k: best.count(k) for k in sorted(set(best))})
q = 0.5 + (8/(2*2**0.5))/8
print("quantum win probability (2+sqrt2)/4 =", q, " classical max 3/4 = 0.75")
