# E1b — second hardware pass (Logik2, 2026-11-28). Same 12 circuits as ibm_e1.py, 20000 shots each, ALL on one fixed
# physical layout, plus readout-calibration circuits (8 three-qubit + 4 two-qubit basis states) on that same layout.
# Aims: (1) certify Hardy's statistical inequality (E1 gap 0.034 vs ±0.051 at 4096 shots; at 20000 the joint ±0.023);
# (2) measure how much of the hardware deficit is READOUT error (an independent noise model, not a fit to the targets).
# Raw counts are saved (ibm_e1b_counts.json) so nothing is re-run to re-analyse. Credentials are not read here.
# Usage: python3 ibm_e1b.py sim | ibm [--instance NAME]
import sys, json, math
from qiskit import QuantumCircuit
import ibm_e1 as E
SHOTS = 20000
def basis_state(n, k):
    qc = QuantumCircuit(n, n)
    for q in range(n):
        if (k >> q) & 1: qc.x(q)
    qc.measure(range(n), range(n)); return qc
cal3 = [basis_state(3, k) for k in range(8)]; cal2 = [basis_state(2, k) for k in range(4)]
circs = [c[1] for c in E.cases] + cal3 + cal2
if __name__ == "__main__":
    if sys.argv[1] == "sim":
        from qiskit_aer import AerSimulator
        from qiskit import transpile
        sim = AerSimulator(); res = sim.run(transpile(circs, sim), shots=SHOTS, seed_simulator=11).result()
        counts = [res.get_counts(i) for i in range(len(circs))]; label = "AerSimulator (ideal)"; layout = None
    else:
        from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
        from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
        inst = sys.argv[sys.argv.index('--instance') + 1] if '--instance' in sys.argv else None
        service = QiskitRuntimeService(instance=inst) if inst else QiskitRuntimeService()
        backend = service.backend("ibm_fez") if "--fez" in sys.argv else service.least_busy(operational=True, simulator=False)
        pm0 = generate_preset_pass_manager(optimization_level=3, backend=backend)
        t = pm0.run(E.cases[0][1])                                   # pick a good 3-qubit line once, by the GHZ circuit
        lay = t.layout.initial_index_layout(filter_ancillas=True)[:3]
        pm3 = generate_preset_pass_manager(optimization_level=1, backend=backend, initial_layout=lay)
        pm2 = generate_preset_pass_manager(optimization_level=1, backend=backend, initial_layout=lay[:2])
        isa = [(pm3 if c.num_qubits == 3 else pm2).run(c) for c in circs]
        job = SamplerV2(mode=backend).run(isa, shots=SHOTS)
        label = backend.name + " job " + job.job_id(); layout = lay
        print("backend", label, "layout", lay, file=sys.stderr)
        res = job.result(); counts = [r.data.c.get_counts() for r in res]
    json.dump({"backend": label, "layout": layout, "shots": SHOTS, "names": [c[0] for c in E.cases] +
               [f"cal3 {k:03b}" for k in range(8)] + [f"cal2 {k:02b}" for k in range(4)], "counts": counts},
              open("ibm_e1b_counts.json", "w"))
    print("saved", len(counts), "count tables:", label)
