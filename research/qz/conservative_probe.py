# -*- coding: utf-8 -*-
"""QZ probe 13 (2026-11-27, written with AI): is the QZ judge the ZTL judge on everything the ZTL judge already does?

The curator: "Хотелось бы пользоваться судьей QZ и только. Универсально для всех вопросов?" The claim to measure:
qz_judge.run is a CONSERVATIVE extension of zfl.run - on a document that names no quantum question it returns the
kernel's result unchanged and only adds a `qz` note; it never fails where the kernel answers.

The corpus is the kernel's own: every document that ZTL/test_zfl.py passes to zfl.run (recorded by running its
sections with a recording wrapper), plus the documents of ZTL/zflexamples.py if it holds any. Each is then judged
twice, fresh: by zfl.run and by qz_judge.run; the two results are compared after removing `qz`.

MEASURED 2026-11-27 (476 documents recorded, 458 distinct; no section raised while recording):
  kernel answers (438) -> the QZ judge returns the same result: 438
  kernel refuses (20)  -> the QZ judge returns the same refusal: 20
  the QZ judge fails or differs while the kernel answers: 0
  What it added: "not a propositional formula over named atoms" 104, "no claim" 53, the rest "no question named".
"""
import sys, copy, json, collections, io, contextlib
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import zfl
import qz_judge

def record():
    docs = []; real = zfl.run
    def rec(doc, *a, **k):
        try: docs.append(copy.deepcopy(doc))
        except Exception: pass
        return real(doc, *a, **k)
    zfl.run = rec
    import test_zfl
    failed = []
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            for name, fn in list(vars(test_zfl).items()):
                if name.startswith("sec") and callable(fn):
                    try: fn()
                    except BaseException as e: failed.append((name, type(e).__name__))
    finally:
        zfl.run = real
    try:
        import zflexamples
        for v in vars(zflexamples).values():
            for d in (v if isinstance(v, (list, tuple)) else v.values() if isinstance(v, dict) else []):
                if isinstance(d, dict) and "rows" in d: docs.append(copy.deepcopy(d))
    except Exception: pass
    return docs, failed

def norm(r):
    r = copy.deepcopy(r)
    if isinstance(r, dict) and isinstance(r.get("report"), dict): r["report"].pop("qz", None)
    return json.dumps(r, sort_keys=True, default=str, ensure_ascii=False)

def main():
    docs, failed = record()
    seen = set(); uniq = []
    for d in docs:
        k = json.dumps(d, sort_keys=True, default=str, ensure_ascii=False)
        if k not in seen: seen.add(k); uniq.append(d)
    tab = collections.Counter(); notes = collections.Counter(); ex = {}
    for d in uniq:
        try: r0 = zfl.run(copy.deepcopy(d)); k0 = "ok" if r0.get("ok") else "refused"
        except BaseException as e: r0 = None; k0 = "kernel raises " + type(e).__name__
        try: r1 = qz_judge.run(copy.deepcopy(d)); k1 = "ok" if r1.get("ok") else "refused"
        except BaseException as e: r1 = None; k1 = "QZ RAISES " + type(e).__name__
        if r0 is None or r1 is None: key = (k0, k1)
        else:
            key = (k0, "the same result" if norm(r0) == norm(r1) else "A DIFFERENT RESULT")
            q = (r1.get("report") or {}).get("qz") if isinstance(r1.get("report"), dict) else None
            if q: notes[(q.get("note") or "lattice layer used")[:70]] += 1
        tab[key] += 1; ex.setdefault(key, str(d.get("claim"))[:60])
    print(f"documents recorded from the kernel's test file: {len(docs)}; distinct: {len(uniq)}; sections that raised while recording: {len(failed)}")
    for (k0, k1), n in sorted(tab.items(), key=lambda kv: -kv[1]): print(f"   kernel: {k0:28s} QZ judge: {k1:22s} {n:5d}   e.g. claim {ex[(k0, k1)]!r}")
    print("what the QZ judge added:")
    for k, n in notes.most_common(): print(f"   {n:5d}  {k}")
    bad = sum(n for (k0, k1), n in tab.items() if k1.startswith("QZ RAISES") and not k0.startswith("kernel raises")) + \
          sum(n for (k0, k1), n in tab.items() if k1 == "A DIFFERENT RESULT")
    print(f"documents where the QZ judge fails or differs while the kernel answers: {bad}")
    return bad

if __name__ == "__main__":
    sys.exit(1 if main() else 0)
