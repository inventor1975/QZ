import sys, json
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import zfl
def show(title, doc):
    r = zfl.run(doc)
    print('==', title, '| claim:', doc.get('claim'))
    if not r.get('ok'): print('  NOT OK', r.get('issues')); return
    rep = r['report']
    for k, v in rep.items():
        if k in ('passport_rows',): continue
        print('  ', k, ':', json.dumps(v, ensure_ascii=False)[:400])
A = [{"name":"d12","status":"verified","ground":"measured_pair_12","means":"pair 12 in different boxes"},
     {"name":"d23","status":"unverified","means":"pair 23 in different boxes (not asked)"},
     {"name":"d13","status":"unverified","means":"pair 13 in different boxes (not asked)"}]
for c in ["d12", "d23", "d12 & d23 & d13"]:
    show("A run asking pair 12 (unasked = Z)", {"rows": A, "claim": c})
B = [{"name":"d12","status":"verified","ground":"measured_pair_12","means":"pair 12 differs"},
     {"name":"d23","status":"verified","ground":"abl_certain_if_asked_alone","means":"pair 23 differs (commuting, unasked)"},
     {"name":"d13","status":"verified","ground":"abl_certain_if_asked_alone","means":"pair 13 differs (commuting, unasked)"}]
show("B commuting atoms keep their certain value", {"rows": B, "claim": "d12 & d23 & d13"})
C = [{"name":"b1","status":"unverified","means":"box of particle 1"},
     {"name":"b2","status":"unverified","means":"box of particle 2"},
     {"name":"b3","status":"unverified","means":"box of particle 3"},
     {"name":"d12","status":"defined","ground":"b1 ^ b2"},
     {"name":"d23","status":"defined","ground":"b2 ^ b3"},
     {"name":"d13","status":"defined","ground":"b1 ^ b3"}]
show("C pairs defined from boxes (boxes unverified)", {"rows": C, "claim": "d12 & d23 & d13"})
show("C' the same, written out", {"rows": C[:3], "claim": "(b1 ^ b2) & (b2 ^ b3) & (b1 ^ b3)"})
show("B with a ground registry: only measurements count", {"rows": B, "claim": "d12 & d23 & d13",
     "grounds": "measured_pair_12, measured_pair_23, measured_pair_13"})
