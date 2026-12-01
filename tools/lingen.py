# lingen — LIN(atoms, hyps, goal): a one-line `lin` term via tools/lincert.py, for generators that write Agda files.
# hyps: [(agda-proof-term, 'P <= Q')]. Agda checks every certificate; this only finds the numbers.
import subprocess, os, itertools
import pathlib, tempfile
L=str(pathlib.Path(__file__).with_name('lincert.py'))
_n=itertools.count()
def LIN(atoms, hyps, goal, ind='    '):
    """hyps: list of (agda-proof-term, 'P <= Q'); returns one-line lin term"""
    f=tempfile.mktemp(suffix='.txt')
    open(f,'w').write("atoms: "+atoms+"\n"+"".join(f"hyp {n}: {h}\n" for n,h in hyps)+f"goal: {goal}\n")
    r=subprocess.run(['python3',L,f],capture_output=True,text=True)
    if r.returncode: raise SystemExit(f"FAIL {goal}: {r.stdout}{r.stderr}")
    return ' '.join(x.strip() for x in r.stdout.strip().split('\n'))
