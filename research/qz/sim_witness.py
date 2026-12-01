# -*- coding: utf-8 -*-
"""QZ witness on the SIMULATOR (2026-11-27, written with AI): one question read twice.

ZTL's canon for Z: "a dirty parameter - not ours; its owner may change it between two reads, so each occurrence is read
on its own". QZ's layer 2 (QZ4.lean): the stable reading - one value at every occurrence - holds where the state splits
along the question, i.e. where the question is compatible with what is known. Here the two meet in a circuit:

  the question  z  = "qubit 1 is up along Z"  is read, something happens, and z is read AGAIN.

  A  nothing in between                          the two reads agree always
  B  a COMPATIBLE question read in between       (x on qubit 2)   agree always       - stable
  C  an INCOMPATIBLE question read in between    (x on qubit 1)   agree half the time - dirty
  D  the same as C, twice in between                               agree half the time

So "p <-> p" for p = z holds in every run of A and B, and fails in about half the runs of C: the law ZTL withholds at
the mark (Z <-> Z is not earned) is withheld by the qubit in exactly the case where the question was made dirty.
This is a SIMULATOR (qiskit Aer, ideal, 8192 shots, fixed seed): it shows the circuits say what quantum mechanics
says, nothing about a device. On hardware:  python3 research/qz/sim_witness.py --ibm   (the curator's saved account, his word
2026-11-27 17:52: "если надо железо делай, это бесплатно");  --ibm-result JOB  reads a finished job.

MEASURED 2026-11-27 (Aer, 8192 shots, seed 20261127): the two reads of z agree in
  A 8192 of 8192 (1.000)   B 8192 of 8192 (1.000)   C 4122 of 8192 (0.503)   D 4081 of 8192 (0.498)
MEASURED 2026-11-27 18:07 on a REAL DEVICE (ibm_kingston, 156 qubits, job dc4qlianj2vs73dki5g0, 4096 shots, one run):
  A 4076 of 4096 (0.995)   B 4081 of 4096 (0.996)   C 2085 of 4096 (0.509)   D 2078 of 4096 (0.507)
  gap between the least stable case and the most dirty one: 0.486. The device is noisy (A and B are not 1.000); the
  claim is the gap.     python3 research/qz/sim_witness.py --ibm --instance NAME_OR_CRN
MEASURED 2026-11-27 18:10, the curator's own run, the same device (job dc4qn0lhdvas73bq68d0, 4096 shots):
  A 4078 of 4096 (0.996)   B 4079 of 4096 (0.996)   C 2082 of 4096 (0.508)   D 2083 of 4096 (0.509)   gap 0.487.
  Two runs, one device: the numbers repeat to the third decimal.
"""
import sys
from qiskit import QuantumCircuit

SHOTS = 8192

def circuits():
    def base(): return QuantumCircuit(2, 3)
    def read_x(qc, q, c):
        qc.h(q); qc.measure(q, c); qc.h(q)
    A = base(); A.measure(0, 0); A.measure(0, 2)
    B = base(); B.measure(0, 0); read_x(B, 1, 1); B.measure(0, 2)
    C = base(); C.measure(0, 0); read_x(C, 0, 1); C.measure(0, 2)
    D = base(); D.measure(0, 0); read_x(D, 0, 1); read_x(D, 0, 1); D.measure(0, 2)
    return [("A  nothing in between", A), ("B  compatible question in between (x on qubit 2)", B),
            ("C  incompatible question in between (x on qubit 1)", C), ("D  incompatible question twice", D)]

def agree(counts):
    """bit strings are c2 c1 c0: the share of shots where the second read of z equals the first"""
    same = sum(n for bits, n in counts.items() if bits[0] == bits[2])
    return same, sum(counts.values())

def run_sim():
    from qiskit_aer import AerSimulator
    sim = AerSimulator(seed_simulator=20261127)
    out = []
    for name, qc in circuits():
        counts = sim.run(qc, shots=SHOTS).result().get_counts()
        s, n = agree(counts); out.append((name, s, n))
        print(f"  {name:52s} the two reads of z agree: {s:5d} of {n}  ({s / n:.3f})")
    return out

def report(rows, label):
    for name, s, n in rows:
        print(f"  {name:52s} the two reads of z agree: {s:5d} of {n}  ({s / n:.3f})")
    print(f"  [{label}]")

def run_ibm(shots=4096, job_id=None, instance=None):
    """one job with the four circuits on the least busy real device (the saved account); --ibm-result JOB reads a job"""
    from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2
    from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager
    service = QiskitRuntimeService(instance=instance) if instance else QiskitRuntimeService()
    cs = circuits()
    if job_id:
        job = service.job(job_id); backend_name = job.backend().name
    else:
        backend = service.least_busy(operational=True, simulator=False); backend_name = backend.name
        pm = generate_preset_pass_manager(optimization_level=1, backend=backend)
        job = SamplerV2(mode=backend).run([pm.run(qc) for _, qc in cs], shots=shots)
        print(f"submitted to {backend_name}: job {job.job_id()}", flush=True)
    res = job.result()
    rows = []
    for k, (name, _) in enumerate(cs):
        s, n = agree(res[k].data.c.get_counts()); rows.append((name, s, n))
    report(rows, f"REAL DEVICE {backend_name}, job {job.job_id()}")
    return rows

if __name__ == "__main__":
    if "--ibm" in sys.argv or "--ibm-result" in sys.argv:
        jid = sys.argv[sys.argv.index("--ibm-result") + 1] if "--ibm-result" in sys.argv else None
        print("QZ witness, real device: one question read twice")
        inst = sys.argv[sys.argv.index("--instance") + 1] if "--instance" in sys.argv else None   # a name or a CRN
        r = run_ibm(job_id=jid, instance=inst)
        a, b, c, d = (s / n for _, s, n in r)
        # a device is noisy: the claim is the GAP between the stable and the dirty cases, not the ideal numbers
        print(f"  stable cases A, B: {a:.3f}, {b:.3f}; dirty cases C, D: {c:.3f}, {d:.3f}; gap (least stable - most dirty): {min(a, b) - max(c, d):.3f}")
        sys.exit(0)
    print("QZ witness, simulator: one question read twice")
    r = run_sim()
    a, b, c, d = (s / n for _, s, n in r)
    assert a == 1.0 and b == 1.0 and 0.47 < c < 0.53 and 0.47 < d < 0.53, r
    print("  stable where compatible (A, B: 1.000); dirty where incompatible (C, D: about one half).")
