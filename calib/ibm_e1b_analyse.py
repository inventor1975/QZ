# E1b analysis (Logik2, 2026-11-28): reads ibm_e1b_counts.json, no hardware calls.
# (1) raw values vs the judge's exact predictions, 99% Hoeffding; (2) the noise-robust inequalities;
# (3) a READOUT-ONLY noise model: prediction = A · ideal, with A measured on the calibration circuits (independent of the
# targets). What readout does not explain is gate/decoherence error. (4) readout-corrected point estimates (A^-1).
import json, math, numpy as np
from qiskit.quantum_info import Statevector
import ibm_e1 as E
d = json.load(open("ibm_e1b_counts.json")); C = d["counts"]; N = d["shots"]; D = 0.01
eps = math.sqrt(math.log(2 / D) / (2 * N))
def dist(counts, n):
    v = np.zeros(2 ** n)
    for s, c in counts.items(): v[int(s, 2)] += c
    return v / v.sum()
A3 = np.column_stack([dist(C[12 + k], 3) for k in range(8)]); A2 = np.column_stack([dist(C[20 + k], 2) for k in range(4)])
def ideal(qc):
    q = qc.remove_final_measurements(inplace=False); return Statevector(q).probabilities()   # little-endian = int(bitstring,2)
def value(p, n, f): return sum(p[i] * f(format(i, f"0{n}b")) for i in range(2 ** n))
rows = []; meas = {}
for i, (name, qc, kind, want, f) in enumerate(E.cases):
    n = qc.num_qubits; A = A3 if n == 3 else A2
    pm = dist(C[i], n); pi = ideal(qc)
    m = value(pm, n, f); ro = value(A @ pi, n, f); cor = value(np.linalg.solve(A, pm), n, f)
    e = 2 * eps if kind == "exp" else eps; meas[name] = m
    rows.append((name, want, m, abs(m - want) <= e, ro, abs(m - ro) <= e, cor))
print(f"backend {d['backend']}  layout {d['layout']}  shots {N}  99% Hoeffding ±{eps:.4f} (prob), ±{2*eps:.4f} (exp)")
print(f"{'case':22s} {'exact':>8s} {'measured':>9s} ok  {'readout-model':>13s} ok  {'readout-corrected':>17s}")
for r in rows: print(f"{r[0]:22s} {r[1]:8.4f} {r[2]:9.4f} {'Y' if r[3] else 'n'}   {r[4]:13.4f} {'Y' if r[5] else 'n'}   {r[6]:17.4f}")
print(f"exact agrees {sum(r[3] for r in rows)}/12; readout-only model agrees {sum(r[5] for r in rows)}/12")
g = [meas[f"GHZ <{s}>"] for s in ("XXX", "XYY", "YXY", "YYX")]; M = g[0] - g[1] - g[2] - g[3]
print(f"Mermin M = {M:.4f}, 99% lower {M - 4 * 2 * eps:.4f} (union) vs stable bound 2 -> {'CERTIFIED' if M - 8 * eps > 2 else 'not certified'}")
w = sum(meas[k] for k in meas if k.startswith("CHSH")) / 4; ew = math.sqrt(math.log(2 / D) / (2 * 4 * N))
print(f"CHSH mean win = {w:.4f}, 99% lower {w - ew:.4f} vs 0.75 -> {'CERTIFIED' if w - ew > 0.75 else 'not certified'}")
L = meas["Hardy P(x1-,x2-)"]; R = sum(meas[k] for k in meas if k.startswith("Hardy") and "x1-,x2-" not in k)
eh = math.sqrt(math.log(2 / D) / 2 * 4 / N)
print(f"Hardy P(x1-,x2-) - sum of three zeros = {L:.4f} - {R:.4f} = {L - R:.4f}, joint 99% ±{eh:.4f} -> {'CERTIFIED' if L - R - eh > 0 else 'not certified'}")
print("readout matrix diag 3q:", np.round(np.diag(A3), 4).tolist(), " 2q:", np.round(np.diag(A2), 4).tolist())
