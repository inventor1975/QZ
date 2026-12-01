import sys
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL"))
import zfl
def show(title, rows, claim, **kw):
    r = zfl.run(dict({"rows": rows, "claim": claim}, **kw))
    if not r.get('ok'): print('NOT OK', title, r.get('issues')); return
    j = r['report'].get('judge', {})
    print(f"{title:50s} | {claim:46s} | {j.get('disposition')}  ({j.get('verdict')})  {(j.get('why') or '')[:110]}")
# CHSH: win on (x,y) iff a_x XOR b_y = x AND y. Pre-written answers a0,a1 (Alice), b0,b1 (Bob).
pre = [{"name":"a0","status":"unverified","means":"Alice's pre-written answer to question 0"},
       {"name":"a1","status":"unverified","means":"Alice's pre-written answer to question 1"},
       {"name":"b0","status":"unverified","means":"Bob's pre-written answer to question 0"},
       {"name":"b1","status":"unverified","means":"Bob's pre-written answer to question 1"}]
ALL4 = "~(a0 ^ b0) & ~(a0 ^ b1) & ~(a1 ^ b0) & (a1 ^ b1)"
show("E1 envelopes: win all four rounds", pre, ALL4)
show("E1 envelopes: NOT win all four", pre, "~(" + ALL4 + ")")
show("E1 envelopes: win round 00", pre, "~(a0 ^ b0)")
# E2: one round actually played, x=0,y=1: Alice answered 1, Bob answered 1 -> win (a XOR b = 0 = x&y)
played = [{"name":"a0","status":"verified","ground":"alice_run_1","means":"Alice asked q0 answered 1"},
          {"name":"b1","status":"verified","ground":"bob_run_1","means":"Bob asked q1 answered 1"},
          {"name":"a1","status":"unverified","means":"Alice's answer to q1 (not asked)"},
          {"name":"b0","status":"unverified","means":"Bob's answer to q0 (not asked)"}]
show("E2 one round played (0,1): this round won", played, "~(a0 ^ b1)")
show("E2 the same run: all four won", played, ALL4)
show("E2 the same run: not all four", played, "~(" + ALL4 + ")")
