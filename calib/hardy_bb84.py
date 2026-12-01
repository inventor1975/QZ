# K7 Hardy (state (|00>+|01>+|10>)/√3, Z and X bases) and K8 BB84 - exact Born through the full judge; numpy check.
# Atom z1 = "Z on qubit 1 shows +1" (= |0>), x1 = "X shows +1" (= |+>). Predictions written before the run.
import sys
import numpy as np
from functools import reduce
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../research/qz"))
from qz_judge import run
def row(n, obs=None, sub=None, status="unverified"):
    r = {"name": n, "means": n, "status": status}
    if obs: r["observable"] = obs
    if sub: r["subspace"] = sub
    if status == "verified": r["ground"] = "prepared"
    return r
def p(rows, claim):
    q = run({"rows": rows, "claim": claim})["report"]["qz"]
    return (q.get("probability") or {}).get("exact"), (q.get("lattice") or {}).get("verdict")
H = [row("psi", sub="1 1 1 0", status="verified"), row("z1", "ZI"), row("z2", "IZ"), row("x1", "XI"), row("x2", "IX")]
pred = {"z1 & ~x2": ("0", "false"), "~x1 & z2": ("0", "false"), "~z1 & ~z2": ("0", "false"), "~x1 & ~x2": ("1/12", "undetermined")}
Pm = {"I": np.eye(2), "X": np.array([[0, 1], [1, 0]]), "Z": np.diag([1., -1])}
proj = lambda s, plus: (np.kron(*[np.eye(2) if c == "I" else (np.eye(2) + (1 if pl else -1) * Pm[c]) / 2 for c, pl in zip(s, plus)]))
psi = np.array([1, 1, 1, 0.]) / np.sqrt(3)
num = {"z1 & ~x2": proj("ZI", (1, 1)) @ proj("IX", (1, 0)), "~x1 & z2": proj("XI", (0, 1)) @ proj("IZ", (1, 1)),
       "~z1 & ~z2": proj("ZI", (0, 1)) @ proj("IZ", (1, 0)), "~x1 & ~x2": proj("XI", (0, 1)) @ proj("IX", (1, 0))}
for c, want in pred.items():
    got = p(H, c); n = float(psi @ num[c] @ psi)
    print(f"K7 {c:10}: judge {got}  numpy {n:.6f}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
# K7, the classical INFERENCE "(the three zeros) -> not (both X = -)": the kernel's reading ~p | q and the Sasaki hook beside it
INF = "(~(z1 & ~x2) & ~(~x1 & z2) & ~(~z1 & ~z2)) -> ~(~x1 & ~x2)"
qi = run({"rows": H, "claim": INF})["report"]["qz"]; sk = qi["lattice"].get("sasaki") or {}
got = (qi["lattice"]["verdict"], qi["probability"]["exact"], sk.get("verdict"), sk.get("probability")); want = ("true", "1", "false", "0")
print(f"K7 inference: as ~p | q: lattice {got[0]}, probability {got[1]};  as the Sasaki hook: lattice {got[2]}, probability {got[3]}  "
      + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
# K8 BB84: |0> then X: 1/2; |+> then Z: 1/2; |0> then Z: 1, lattice true; mutant: |0> declared as the X state
for label, rows, claim, want in [("K8 |0>, ask X", [row("s", sub="1 0", status="verified"), row("x", "X")], "x", ("1/2", "undetermined")),
                                 ("K8 |+>, ask Z", [row("s", sub="1 1", status="verified"), row("z", "Z")], "z", ("1/2", "undetermined")),
                                 ("K8 |0>, ask Z", [row("s", sub="1 0", status="verified"), row("z", "Z")], "z", ("1", "true")),
                                 ("K8 mutant: ask Z declared as X", [row("s", sub="1 0", status="verified"), row("z", "X")], "z", ("1/2", "undetermined"))]:
    got = p(rows, claim); print(f"{label:32}: judge {got}  " + ("[AS PREDICTED]" if got == want else f"[PREDICTED {want}]"))
