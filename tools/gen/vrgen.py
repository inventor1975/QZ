# vrgen — fill ⟪L …⟫ (a linear certificate over VR's rationals, env `envR`) and ⟪I …⟫ (over VR's integer pairs,
# env `envI`) holes in a VR Agda template, with agdagen's syntax:  ⟪L a=term; … | pf : P <= Q ;; … | L <= R⟫.
# Agda re-checks every term (normalisation + refl); this script only finds the numbers (tools/lincert.py).
import re, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import agdagen

def fill(text):
    def rep(m):
        kind, body = m.group(1), m.group(2)
        parts = body.split('|')
        agdagen.env = (lambda at, k=kind: ("(envR (" if k == 'L' else "(envI (")
                       + " ∷ ".join(f"({t})" for _, t in at) + " ∷ []))")
        out = agdagen.linc(parts[0], parts[1], parts[2])
        return out.replace("(lin ", "(lin " if kind == 'L' else "(ilin ", 1)
    return re.sub(r"⟪([LI])\s(.*?)⟫", rep, text, flags=re.S)

if __name__ == '__main__':
    src, dst = sys.argv[1], sys.argv[2]
    open(dst, 'w').write(fill(open(src).read()))
    print("wrote", dst)
