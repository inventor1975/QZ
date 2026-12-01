# Certificates for the Steane code [[7,1,3]] on the stabilizer path, checked by the Lean kernel (Logik2, 2026-11-30;
# written with AI). Five documents, one of each kind of calib/steane_713.py; qz_scert.build -> lean -> kernel_check.
import sys, os, tempfile, time
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz")); sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "."))
import qz_scert as C
from qz_cert import kernel_check
from steane_713 import G7, LX, known7, ask_rows7, syn_claim7, group7
from e4_codes import row, after, flip
tmp = tempfile.mkdtemp(prefix="steane_cert_")
DET = "~(g1 & g2 & g3 & g4 & g5 & g6 & e) & ~(g1 & g2 & g3 & g4 & g5 & g6 & ~e)"
m = group7()[-1]
docs = [
    ("member_true", {"rows": known7() + [row("m", m)], "claim": "m"}, "true"),
    ("member_flipped_false", {"rows": known7() + [row("m", flip(m))], "claim": "m"}, "false"),
    ("logical_X_undetermined", {"rows": known7() + [row("l", LX)], "claim": "l"}, "undetermined"),
    ("syndrome_after_XIIIIII", {"rows": [row(f"k{i+1}", after("XIIIIII", g), "verified") for i, g in enumerate(G7)] + ask_rows7(),
                                "claim": syn_claim7("XIIIIII")}, "true"),
    ("detects_YIIIIZI", {"rows": [row(f"g{i+1}", g) for i, g in enumerate(G7)] + [row("e", "YIIIIZI")], "claim": DET}, "true"),
]
bad = 0
for name, doc, want in docs:
    t = time.time()
    try:
        c = C.build(doc); text = C.lean(c); path = os.path.join(tmp, name + ".lean"); open(path, "w").write(text)
        k = kernel_check(path)
        good = c["verdict"] == want and k["ok"]
        print(f"{name:26s} verdict {c['verdict']:12s} (want {want}) | kernel {'ACCEPTS' if k['ok'] else 'REJECTS'} in {k['seconds']:.1f} s | "
              f"certificate {len(text.splitlines())} lines | {time.time()-t:.1f} s")
        if not k["ok"]: print("   ", k["output"][-400:])
    except Exception as e:
        good = False; print(f"{name}: ERROR {type(e).__name__}: {str(e)[:300]}")
    bad += not good
print(f"STEANE CERT: {len(docs) - bad} of {len(docs)} accepted with the expected verdict")
# THE OTHER SIDE: one sign flipped in the certificate's text must be rejected (MEASURED 2026-11-30: 6 of 6 rejected)
import re
text = C.lean(C.build(docs[0][1]))
sites = [mm.start() for mm in re.finditer(r"\(Rf F false ", text)][:6]
rej = 0
for k, pos in enumerate(sites):
    p2 = os.path.join(tmp, f"sabotage{k}.lean")
    open(p2, "w").write(text[:pos] + "(Rf F true " + text[pos + len("(Rf F false "):])
    rej += not kernel_check(p2)["ok"]
print(f"STEANE SABOTAGE: {rej} of {len(sites)} certificates with one sign flipped rejected")
sys.exit(1 if bad or rej < len(sites) else 0)
