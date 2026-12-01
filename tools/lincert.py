#!/usr/bin/env python3
"""lincert — find the coefficients of a linear certificate for OCRN's `le-of-cert` (imported as `lin`), our
hand-written `rat_linarith`. It only FINDS numbers; Agda checks the certificate (normalisation + refl), so this
script adds no trust.

Input (a small Python file or stdin): names bound to atoms, hypotheses `P <= Q`, the goal `L <= R`, written with
+ - * and the constants 0, 1 over atom names, e.g.

    atoms: d T0a a b Dl
    hyp h1: d*T0a*b <= Dl*b
    hyp h2: d*T0a*a <= d*T0a*b
    goal: d*T0a*a <= Dl*b

Each line `atoms:` lists the env order (atom 0, atom 1, …). `hyp NAME: P <= Q` gives the Agda proof term NAME of
`qle ⟦P⟧ ⟦Q⟧`. The tree of each side is kept EXACTLY as written (left-assoc for chains), so ⟦L⟧, ⟦R⟧ must be
written to be definitionally the goal's sides: a − b is written `a - b` (= padd a (pneg b), i.e. qsub a b).

Output: the Agda term
    lin (envOf qzero (x₀ ∷ … ∷ [])) ((P₁ , Q₁) ∷ … ∷ []) (c₁ ∷ … ∷ []) c₀ k L R (h₁ , … , tt) refl
with (c₀ + 1)(R − L) − Σ cᵢ(Qᵢ − Pᵢ) = k  (a non-negative constant).
"""
import ast, sys
from fractions import Fraction
import sympy as sp
from scipy.optimize import linprog

def pe(node, atoms):
    if isinstance(node, ast.BinOp):
        l, r = pe(node.left, atoms), pe(node.right, atoms)
        if isinstance(node.op, ast.Add): return f"(padd {l} {r})"
        if isinstance(node.op, ast.Sub): return f"(padd {l} (pneg {r}))"
        if isinstance(node.op, ast.Mult): return f"(pmul {l} {r})"
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(pneg {pe(node.operand, atoms)})"
    if isinstance(node, ast.Constant) and node.value in (0, 1):
        return "pzero" if node.value == 0 else "pone"
    if isinstance(node, ast.Name):
        return f"(atom {atoms.index(node.id)})"
    raise ValueError(f"cannot read {ast.dump(node)}")

def main(text):
    atoms, hyps, goal = [], [], None
    for line in text.splitlines():
        line = line.split('--')[0].strip()
        if not line: continue
        if line.startswith('atoms:'): atoms = line[6:].split(); continue
        if line.startswith('hyp '):
            name, body = line[4:].split(':', 1); P, Q = body.split('<='); hyps.append((name.strip(), P.strip(), Q.strip())); continue
        if line.startswith('goal:'):
            L, R = line[5:].split('<='); goal = (L.strip(), R.strip())
    syms = {a: sp.Symbol(a) for a in atoms}
    E = lambda s: sp.expand(sp.sympify(s, locals=syms))
    target = E(f"({goal[1]}) - ({goal[0]})")
    slacks = [E(f"({Q}) - ({P})") for _, P, Q in hyps]
    monos = set()
    for p in [target] + slacks:
        monos |= set(sp.Poly(p, *syms.values()).as_dict().keys()) if p != 0 else set()
    zero = tuple(0 for _ in atoms)
    nonconst = sorted(m for m in monos if m != zero)
    coef = lambda p, m: float(sp.Poly(p, *syms.values()).as_dict().get(m, 0)) if p != 0 else 0.0
    # target − Σ cᵢ slackᵢ has zero non-constant part and constant ≥ 0; minimise Σ cᵢ
    A_eq = [[coef(s, m) for s in slacks] for m in nonconst]; b_eq = [coef(target, m) for m in nonconst]
    A_ub = [[coef(s, zero) for s in slacks]]; b_ub = [coef(target, zero)]
    res = linprog([1] * len(slacks), A_ub=A_ub or None, b_ub=b_ub or None, A_eq=A_eq or None, b_eq=b_eq or None,
                  bounds=[(0, None)] * len(slacks), method='highs')
    if not res.success: sys.exit(f"NO CERTIFICATE: {res.message}")
    fr = [Fraction(x).limit_denominator(1000) for x in res.x]
    D = 1
    for f in fr: D = D * f.denominator // __import__('math').gcd(D, f.denominator)
    cs = [int(f * D) for f in fr]
    rest = sp.expand(D * target - sum(c * s for c, s in zip(cs, slacks)))
    if rest.free_symbols or rest < 0: sys.exit(f"CERTIFICATE DOES NOT CLOSE: remainder {rest}")
    env = ' ∷ '.join(atoms)
    hl = ' ∷ '.join(f"({pe(ast.parse(P, mode='eval').body, atoms)} , {pe(ast.parse(Q, mode='eval').body, atoms)})" for _, P, Q in hyps)
    pf = ' , '.join(n for n, _, _ in hyps)
    L = pe(ast.parse(goal[0], mode='eval').body, atoms); R = pe(ast.parse(goal[1], mode='eval').body, atoms)
    print(f"lin (envOf qzero ({env} ∷ [])) ({hl} ∷ []) ({' ∷ '.join(map(str, cs))} ∷ []) {D - 1} {int(rest)}\n  {L}\n  {R}\n  ({pf} , tt) refl")

if __name__ == '__main__':
    main(open(sys.argv[1]).read() if len(sys.argv) > 1 else sys.stdin.read())
