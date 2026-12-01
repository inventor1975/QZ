# agdagen — fill ⟪R …⟫ (ring identity) and ⟪L …⟫ (linear certificate) holes in an Agda template.
#   ⟪R a=term; b=term | lhs | rhs⟫        → (eq-of-normC (E (…)) PEl PEr refl), checked first with sympy
#   ⟪L a=term; … | pf : P <= Q ;; … | L <= R⟫ → (lin (E (…)) … refl) via tools/lincert.py
# Agda re-checks every term; this script only writes them (no trust added). Env is `E` = envOf zer in the module.
import re, ast, subprocess, tempfile, pathlib, sys
import sympy as sp
T = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(T))
from lincert import pe

def atoms_of(spec):
    out = []
    for part in [p.strip() for p in spec.split(';') if p.strip()]:
        n, t = part.split('=', 1)
        out.append((n.strip(), t.strip()))
    return out

def env(at):
    return "(E [])" if not at else "(E (" + " ∷ ".join(f"({t})" for _, t in at) + " ∷ []))"

def ring(spec, lhs, rhs):
    at = atoms_of(spec); names = [n for n, _ in at]
    syms = {n: sp.Symbol(n) for n in names}
    d = sp.expand(sp.sympify(lhs, locals=syms) - sp.sympify(rhs, locals=syms))
    if d != 0: raise SystemExit(f"RING FALSE: {lhs} = {rhs}  (diff {d})")
    pl = pe(ast.parse(lhs, mode='eval').body, names); pr = pe(ast.parse(rhs, mode='eval').body, names)
    return f"(eq-of-normC {env(at)} {pl} {pr} refl)"

def linc(spec, hyps, goal):
    at = atoms_of(spec); names = [n for n, _ in at]
    hs = [h.strip() for h in hyps.split(';;') if h.strip()]
    lines = ["atoms: " + " ".join(names)]
    terms = []
    for k, h in enumerate(hs):
        pf, body = h.split(':', 1); terms.append(pf.strip())
        lines.append(f"hyp HYP{k}: {body.strip()}")
    lines.append("goal: " + goal.strip())
    f = tempfile.mktemp(suffix='.txt'); open(f, 'w').write("\n".join(lines) + "\n")
    r = subprocess.run(['python3', str(T / 'lincert.py'), f], capture_output=True, text=True)
    if r.returncode: raise SystemExit(f"LIN FAIL {goal}: {r.stdout}{r.stderr}")
    out = ' '.join(x.strip() for x in r.stdout.strip().split('\n'))
    out = out.replace("(envOf qzero (" + " ∷ ".join(names) + " ∷ []))", env(at), 1)
    for k in reversed(range(len(terms))): out = out.replace(f"HYP{k}", f"({terms[k]})")
    return "(" + out + ")"

def fill(text):
    def rep(m):
        kind, body = m.group(1), m.group(2)
        parts = body.split('|')
        if kind == 'R': return ring(parts[0], parts[1].strip(), parts[2].strip())
        return linc(parts[0], parts[1], parts[2])
    return re.sub(r"⟪([RL])\s(.*?)⟫", rep, text, flags=re.S)

if __name__ == '__main__':
    src, dst = sys.argv[1], sys.argv[2]
    open(dst, 'w').write(fill(open(src).read()))
    print("wrote", dst)
