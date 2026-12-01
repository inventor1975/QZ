# E1 — first calibration of the QZ judge's exact predictions against REAL quantum hardware (Logik2, 2026-11-28).
# GHZ (⟨XXX⟩=+1, ⟨XYY⟩=⟨YXY⟩=⟨YYX⟩=−1), Hardy ((|00>+|01>+|10>)/√3: three zeros and 1/12), CHSH (win (2+√2)/4 each setting).
# Predictions are the judge's exact values (calib/hardy_bb84.py, pm_ghz_*, LITERATURE.md). Interval: Hoeffding, 99%, N shots.
# Usage: python3 ibm_e1.py sim | ibm      (ibm uses the saved account of ZTL/dilemmas/quantum_hardware.py; credentials not read here)
import sys, json, math
from qiskit import QuantumCircuit
SHOTS = 4096; EPS = math.sqrt(math.log(2 / 0.01) / (2 * SHOTS))
def meas(qc, q, basis, c):
    if basis == "X": qc.h(q)
    if basis == "Y": qc.sdg(q); qc.h(q)
    qc.measure(q, c)
def ghz(setting):
    qc = QuantumCircuit(3, 3); qc.h(0); qc.cx(0, 1); qc.cx(1, 2)
    for q, b in enumerate(setting): meas(qc, q, b, q)
    return qc
def hardy(setting):
    qc = QuantumCircuit(2, 2); qc.ry(2 * math.acos(math.sqrt(2 / 3)), 0); qc.x(0); qc.ch(0, 1); qc.x(0)
    for q, b in enumerate(setting): meas(qc, q, b, q)
    return qc
def chsh(ta, tb):
    qc = QuantumCircuit(2, 2); qc.h(0); qc.cx(0, 1); qc.ry(-ta, 0); qc.ry(-tb, 1); qc.measure([0, 1], [0, 1]); return qc
bit = lambda s, q: int(s[-1 - q])
cases = []
for st, want in [("XXX", 1), ("XYY", -1), ("YXY", -1), ("YYX", -1)]:
    cases.append(("GHZ <" + st + ">", ghz(st), "exp", want, lambda s: (-1) ** sum(bit(s, q) for q in range(3))))
for st, ev, want, name in [("ZX", (0, 1), 0, "P(z1+,x2-)"), ("XZ", (1, 0), 0, "P(x1-,z2+)"), ("ZZ", (1, 1), 0, "P(z1-,z2-)"), ("XX", (1, 1), 1 / 12, "P(x1-,x2-)")]:
    cases.append(("Hardy " + name, hardy(st), "prob", want, (lambda ev: lambda s: int(bit(s, 0) == ev[0] and bit(s, 1) == ev[1]))(ev)))
A = [0, math.pi / 2]; B = [math.pi / 4, -math.pi / 4]
for x in (0, 1):
    for y in (0, 1):
        cases.append((f"CHSH win x={x},y={y}", chsh(A[x], B[y]), "prob", (2 + math.sqrt(2)) / 4,
                      (lambda x, y: lambda s: int((bit(s, 0) ^ bit(s, 1)) == (x & y)))(x, y)))
def score(counts, kind, f):
    n = sum(counts.values()); m = sum(c * f(s) for s, c in counts.items()) / n
    return m, n
def report(all_counts, label):
    rows = []
    for (name, _, kind, want, f), counts in zip(cases, all_counts):
        m, n = score(counts, kind, f)
        eps = 2 * EPS if kind == "exp" else EPS        # an expectation in [-1,1] has twice the range
        rows.append({"case": name, "predicted": round(want, 6), "measured": round(m, 4), "interval": [round(m - eps, 4), round(m + eps, 4)],
                     "agrees": abs(m - want) <= eps, "shots": n})
    print(json.dumps({"backend": label, "rows": rows}, indent=1))
    print(f"{sum(r['agrees'] for r in rows)} / {len(rows)} agree within the 99% Hoeffding interval (±{EPS:.4f}, expectations ±{2*EPS:.4f})")
if __name__ == "__main__":
    if sys.argv[1] == "sim":
        from qiskit_aer import AerSimulator
        from qiskit import transpile
        sim = AerSimulator(); res = sim.run(transpile([c[1] for c in cases], sim), shots=SHOTS, seed_simulator=7).result()
        report([res.get_counts(i) for i in range(len(cases))], "AerSimulator (ideal)")
    else:
        from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
        from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
        inst = sys.argv[sys.argv.index('--instance') + 1] if '--instance' in sys.argv else None   # a name or a CRN (L1: open-instance)
        service = QiskitRuntimeService(instance=inst) if inst else QiskitRuntimeService(); backend = service.least_busy(operational=True, simulator=False)
        pm = generate_preset_pass_manager(optimization_level=1, backend=backend)
        job = SamplerV2(mode=backend).run([pm.run(c[1]) for c in cases], shots=SHOTS)
        print("backend", backend.name, "job", job.job_id(), file=sys.stderr)
        res = job.result()
        report([r.data.c.get_counts() for r in res], backend.name + " job " + job.job_id())
