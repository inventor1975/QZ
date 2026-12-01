import sys, json, time
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import zfl
def show(title, rows, claim):
    t = time.time(); r = zfl.run({"rows": rows, "claim": claim}); dt = time.time() - t
    if not r.get('ok'): print('NOT OK', title, r.get('issues')); return r
    rep = r['report']; j = rep.get('judge', {})
    print(f"== {title}  [{dt:.1f}s]\n   claim: {claim}\n   {j.get('disposition')} ({j.get('verdict')}) {(j.get('why') or '')[:220]}")
    for k in rep:
        if k not in ('judge', 'passport_rows'): print('  ', k, ':', json.dumps(rep[k], ensure_ascii=False)[:300])
    return r
S = "cos(a0 - b0) + cos(a0 - b1) + cos(a1 - b0) - cos(a1 - b1)"
ang = lambda n, who: {"name": n, "status": "verified", "ground": "any_setting", "means": f"{who} may set any angle", "value": "[0,6.2832]"}
free = [ang("a0","Alice"), ang("a1","Alice"), ang("b0","Bob"), ang("b1","Bob")]
show("T1 quantum, any angles: S <= 2*sqrt(2)", free, S + " <= 2*sqrt(2)")
show("T2 quantum, any angles: S <= 2", free, S + " <= 2")
# Points: the CHSH settings (radians, 8 decimals) and a classical-looking setting
pt = lambda n, v: {"name": n, "status": "verified", "ground": "lab_setting", "means": "angle set", "value": v}
best = [pt("a0","0"), pt("a1","1.57079633"), pt("b0","0.78539816"), pt("b1","-0.78539816")]
show("T3 CHSH settings: S > 2", best, S + " > 2")
show("T4 CHSH settings: S >= 2.8284", best, S + " >= 2.8284")
show("T5 CHSH settings: S <= 2.8285", best, S + " <= 2.8285")
same = [pt("a0","0"), pt("a1","0"), pt("b0","0"), pt("b1","0")]
show("T6 all angles equal: S", same, S + " == 2")
