# Peres–Mermin square on real hardware (Logik2, 2026-11-28) — the hardware side of T2 (KS = refutation of the stable
# reading). Square:  XI  IX  XX  /  IY  YI  YY  /  XY  YX  ZZ.  Rows and columns 1, 2 multiply to +I, column 3 to −I.
# chi = <R1>+<R2>+<R3>+<C1>+<C2>−<C3>; every stable (non-contextual) reading gives chi <= 4; quantum mechanics gives 6
# for EVERY state (state-independent).
# TRAP AVOIDED: reading a whole context off ONE joint-basis measurement makes each product +-1 by algebra, so chi = 6
# would be a tautology, not a measurement. Here each observable has ONE fixed procedure, the same in every context
# (as in Kirchmair et al., Nature 460 (2009) 494): a Hadamard-test parity measurement onto an ancilla
# (H, controlled-Paulis, H, measure, reset), applied three times in sequence. Noise can then lower chi, and it does.
# Not closed: the compatibility loophole (the procedures are only approximately ideal QND measurements).
# Usage: python3 ibm_pm.py sim | fake | ibm [--instance NAME]
import sys, json, math
from qiskit import QuantumCircuit
SQ = [["XI", "IX", "XX"], ["IY", "YI", "YY"], ["XY", "YX", "ZZ"]]
CTX = [("R1", SQ[0], 1), ("R2", SQ[1], 1), ("R3", SQ[2], 1),
       ("C1", [r[0] for r in SQ], 1), ("C2", [r[1] for r in SQ], 1), ("C3", [r[2] for r in SQ], -1)]
STATES = {"00": lambda qc: None, "prod": lambda qc: (qc.ry(1.1, 0), qc.ry(2.3, 1), qc.rz(0.7, 1))}
SHOTS = 20000
def circuit(obs, prep):
    qc = QuantumCircuit(3, 3)                 # qubits 0, 1 = data, 2 = ancilla
    prep(qc)
    for k, P in enumerate(obs):
        qc.h(2)
        for q, p in enumerate(P):             # P[0] acts on data qubit 0, P[1] on data qubit 1
            if p == "X": qc.cx(2, q)
            if p == "Y": qc.cy(2, q)
            if p == "Z": qc.cz(2, q)
        qc.h(2); qc.measure(2, k); qc.reset(2)
    return qc
cases = [(s, name, sign, circuit(obs, prep)) for s, prep in STATES.items() for name, obs, sign in CTX]
def product(counts):                          # <product of the three outcomes>, outcome bit 0 -> +1
    n = sum(counts.values()); return sum(c * (-1) ** s.count("1") for s, c in counts.items()) / n
def analyse(counts, label):
    D = 0.01; out = {"backend": label, "shots": SHOTS, "states": {}}
    for s in STATES:
        vals = {name: sign * product(c) for (st, name, sign, _), c in zip(cases, counts) if st == s}
        chi = sum(vals.values()); t = math.sqrt(math.log(2 / D) / 2 * 6 * 4 / SHOTS)   # Hoeffding, sum of 6 independent +-1 means
        out["states"][s] = {"terms": {k: round(v, 4) for k, v in vals.items()}, "chi": round(chi, 4), "pm99": round(t, 4),
                            "certified_gt_4": chi - t > 4}
        print(f"state {s:5s} chi = {chi:.4f} ± {t:.4f} (99%)  stable bound 4 -> {'CERTIFIED' if chi - t > 4 else 'not certified'}   terms {out['states'][s]['terms']}")
    return out
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode in ("sim", "fake"):
        from qiskit_aer import AerSimulator
        from qiskit import transpile
        if mode == "sim": be = AerSimulator(); label = "AerSimulator (ideal)"
        else:
            from qiskit_ibm_runtime.fake_provider import FakeFez
            be = AerSimulator.from_backend(FakeFez()); label = "FakeFez noise model"
        res = be.run(transpile([c[3] for c in cases], be, optimization_level=1), shots=SHOTS, seed_simulator=5).result()
        counts = [res.get_counts(i) for i in range(len(cases))]
    else:
        from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
        from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
        inst = sys.argv[sys.argv.index('--instance') + 1] if '--instance' in sys.argv else None
        service = QiskitRuntimeService(instance=inst) if inst else QiskitRuntimeService()
        be = service.backend("ibm_fez")
        t = generate_preset_pass_manager(optimization_level=3, backend=be).run(cases[0][3])
        lay = t.layout.initial_index_layout(filter_ancillas=True)[:3]
        pm = generate_preset_pass_manager(optimization_level=1, backend=be, initial_layout=lay)
        job = SamplerV2(mode=be).run([pm.run(c[3]) for c in cases], shots=SHOTS)
        label = f"ibm_fez job {job.job_id()} layout {lay}"; print(label, file=sys.stderr)
        counts = [r.data.c.get_counts() for r in job.result()]
    out = analyse(counts, label); out["counts"] = counts
    json.dump(out, open(f"ibm_pm_{mode}.json", "w"), indent=1)
