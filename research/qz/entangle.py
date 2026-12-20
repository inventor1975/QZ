# -*- coding: utf-8 -*-
"""entangle — is a two-qubit state ENTANGLED, from published coefficients with their errors (2026-12-17, Logic1;
written with AI).

WHY (Logik2's entry of 2026-12-09, the LHC line): a collider publishes the spin state of a pair as coefficients - the
polarisations B_i = <s_i (x) 1>, B'_j = <1 (x) s_j> and the correlations C_ij = <s_i (x) s_j> - each with an error and
a covariance. Whether the pair is entangled was computed outside QZ. Here it is QZ's own layer.

HOW, and why it is exact. The state is rho = (1/4) * sum over the 16 Pauli products P of c_P * P, with c_II = 1 and
c_P the published average of P. For a SEPARABLE state the partial transpose rho^TB is positive (Peres 1996), so for
EVERY vector v
        F(rho) = v' rho^TB v = sum_P w_P * c_P  >=  0,        w_P = (1/4) * v' P^TB v.
F is LINEAR in the coefficients, with exact rational weights when v is rational. So "F < 0" is a linear functional of
published estimates below a bound - exactly what functional.estimates_interval reads (a declared error rule, the
covariance or the worst case, rounded outward). The verdict ENTANGLED is given only when the whole interval of F lies
below 0, and only for a vector named beforehand (see THE LEVEL below).

TWO PARTS, kept apart: the SEARCH for v is not trusted (the eigenvector of the point estimate by numpy, rounded to
rationals; the four Bell vectors; a vector the document names) - ANY v gives a true inequality, a bad one only shows
nothing. The CHECK is the exact weights and the interval.

THE LEVEL (2026-12-20): the inequality is true for any v, but the interval holds its confidence only for a v chosen
WITHOUT the data. So "ENTANGLED AT c" is said only for the vector the document names (`witness`); what the search
finds from the same estimates is reported (`found_from_data`) with the words that no level holds for it.

WHAT IS NOT SAID: NOT SHOWN is not "separable" - a wider error, or a better vector, may still show it; that the
published numbers are a state at all (rho >= 0) is not checked; nothing here is a Bell inequality - entanglement does
not refute local hidden variables, and where the outcomes are RECONSTRUCTED through quantum mechanics (`obtained`:
`reconstructed`) the verdict is conditional on that premise and says so.
"""
from fractions import Fraction as Fr
import functional
from functional import Refused

MUTANT_NO_TRANSPOSE = False   # TEST-ONLY sabotage: the partial transpose is forgotten (then F >= 0 for EVERY state)

# a complex rational is a pair (re, im)
def _mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def _add(a, b): return (a[0] + b[0], a[1] + b[1])
_0, _1, _i, _mi, _m1 = (Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(0), Fr(-1)), (Fr(-1), Fr(0))
PAULI = {"I": [[_1, _0], [_0, _1]], "X": [[_0, _1], [_1, _0]], "Y": [[_0, _mi], [_i, _0]], "Z": [[_1, _0], [_0, _m1]]}
LABELS = [a + b for a in "IXYZ" for b in "IXYZ"]
BELL = {"singlet (|01> - |10>)": [0, 1, -1, 0], "triplet (|01> + |10>)": [0, 1, 1, 0],
        "(|00> + |11>)": [1, 0, 0, 1], "(|00> - |11>)": [1, 0, 0, -1]}


def weights(v):
    """{P: w_P} with F = sum w_P * c_P = v' rho^TB v; exact. (A (x) B)^TB = A (x) B^T, and only Y changes sign."""
    out = {}
    for p in LABELS:
        A, B = PAULI[p[0]], PAULI[p[1]]
        s = _0
        for r in range(4):
            for c in range(4):
                m = _mul(A[r // 2][c // 2], B[r % 2][c % 2])
                s = _add(s, _mul(_mul((v[r][0], -v[r][1]), m), v[c]))
        if s[1] != 0: raise AssertionError("a Hermitian form came out complex")
        w = s[0] / 4
        if p[1] == "Y" and not MUTANT_NO_TRANSPOSE: w = -w
        out[p] = w
    return out


def _vec(x, what):
    if not isinstance(x, list) or len(x) != 4: raise Refused(f"{what}: a vector of the two qubits has 4 components (|00>, |01>, |10>, |11>)")
    out = []
    for c in x:
        c = c if isinstance(c, list) else [c, 0]
        if len(c) != 2 or any(isinstance(t, bool) or not isinstance(t, (int, str, Fr)) for t in c):
            raise Refused(f"{what}: a component is a rational, or [re, im] of rationals, written as text: {c!r}")
        try: out.append((Fr(str(c[0])), Fr(str(c[1]))))
        except (ValueError, ZeroDivisionError): raise Refused(f"{what}: not a number: {c!r}")
    if all(c == _0 for c in out): raise Refused(f"{what}: the zero vector says nothing")
    return out


def _searched(point):
    """the eigenvector of the lowest eigenvalue of the point estimate's partial transpose, rounded to thousandths; or None"""
    try: import numpy as np
    except Exception: return None
    P = {"I": np.eye(2), "X": np.array([[0, 1], [1, 0]]), "Y": np.array([[0, -1j], [1j, 0]]), "Z": np.diag([1, -1])}
    rho = sum(float(point[p]) * np.kron(P[p[0]], P[p[1]].T) for p in LABELS) / 4
    val, vec = np.linalg.eigh(rho)
    if val[0] >= 0: return None
    v = vec[:, 0] / max(abs(vec[:, 0]))
    return [(Fr(round(float(z.real) * 1000), 1000), Fr(round(float(z.imag) * 1000), 1000)) for z in v]


def layer(doc, conf=None):
    """doc: {"estimates": [{"term": "XX", "value": "-0.48", "sigma": "0.03", "ground": ...}, ...], "rule": "gaussian" |
    "chebyshev", "covariance": [[...]] (optional), "witness": [4 components] (optional)}; a term is a Pauli product of
    the two qubits, the first letter for the first. -> the report (a dict), or {"verdict": "REFUSED", "note": why}."""
    try:
        if not isinstance(doc, dict) or not isinstance(doc.get("estimates"), list): raise Refused("`entanglement` is {'estimates': [...], 'rule': ...}")
        conf = conf if conf is not None else "0.99"
        have = {}
        for k, e in enumerate(doc["estimates"]):
            t = str(e.get("term") if isinstance(e, dict) else "").strip()
            if t not in LABELS or t == "II":
                raise Refused(f"estimates[{k}]: a term is a Pauli product of the two qubits, like XX, ZI or IY: {t!r}")
            have[t] = e
        cands = []
        if doc.get("witness") is not None: cands.append(("the document's vector", _vec(doc["witness"], "`witness`")))
        else:
            if len(have) == 15:
                point = {"II": Fr(1)}
                try:
                    for t, e in have.items(): point[t] = Fr(str(e.get("value")).strip())
                except (ValueError, ZeroDivisionError): point = None
                v = _searched(point) if point else None
                if v and any(c != _0 for c in v): cands.append(("the lowest eigenvector of the point estimate's partial transpose, rounded", v))
            cands += [(n, [(Fr(c), Fr(0)) for c in vec]) for n, vec in BELL.items()]
        best, skipped = None, []
        for name, v in cands:
            w = weights(v)
            terms = [(w["II"], [])] + [(w[p], [p]) for p in LABELS if p != "II" and w[p] != 0]
            need = [p for p in LABELS if p != "II" and w[p] != 0 and p not in have]
            if need: skipped.append({"vector": name, "needs": need}); continue
            out, lo, hi, _t = functional.estimates_interval(terms, doc, conf, None)
            if best is None or hi < best[2]: best = (name, v, hi, lo, out, w)
        if best is None:
            raise Refused("no vector tried can be read from these estimates: " + "; ".join(f"{s_['vector']} needs {s_['needs']}" for s_ in skipped))
        name, v, hi, lo, out, w = best
        show = lambda c: str(c[0]) if c[1] == 0 else f"{c[0]}{'+' if c[1] > 0 else '-'}{abs(c[1])}i"
        out["witness"] = {"vector": [show(c) for c in v], "found": name,
                          "weights": {p: str(w[p]) for p in LABELS if w[p] != 0},
                          "why": "for a separable state the partial transpose is positive (Peres 1996), so F = v' rho^TB v >= 0 for "
                                 "every vector v; F is linear in the published coefficients, with these exact weights"}
        # THE LEVEL IS EARNED ONLY BY A VECTOR NAMED BEFORE THE DATA (2026-12-20, MEASURED on a separable state, |00><00|
        # with Gaussian noise 0.05 on its fifteen coefficients, covariance stated, 0.99, 1859 trials: the vector searched
        # from the same estimates said ENTANGLED AT 0.99 in 212 of them, a vector fixed beforehand in 4). The interval
        # holds its confidence for one functional chosen without looking; a vector picked by the estimates (the lowest
        # eigenvector), or the best of several tried, is chosen by the noise as well. So without `witness` the judge
        # says what it found and that no level holds for it; the remedy is said too.
        named = doc.get("witness") is not None
        if hi < 0 and not named:
            out["found_from_data"] = {"vector": [show(c) for c in v], "by": name,
                                      "witness": [str(c[0]) if c[1] == 0 else [str(c[0]), str(c[1])] for c in v],
                                      "to_earn_a_level": "give `witness` (written here as the document takes it) and judge estimates it was not chosen from"}
            out["verdict"] = (f"NOT SHOWN AT {conf}: a vector found from these same estimates puts the witness's interval below 0, but a "
                              "vector chosen by the data earns no level (name it as `witness` and judge data it has not seen); "
                              "this is not a verdict of separability")
        else:
            out["verdict"] = (f"ENTANGLED AT {conf}" if hi < 0 else
                              f"NOT SHOWN AT {conf}: the interval of the witness reaches 0 (this is not a verdict of separability)")
        out["not_said"] = ("that the numbers are a state (rho >= 0) is not checked; entanglement is not a Bell violation - it refutes no "
                           "local hidden variables")
        if skipped: out["not_tried"] = skipped
        return out
    except Refused as e:
        return {"verdict": "REFUSED", "note": str(e)}
    except ValueError as e:
        return {"verdict": "REFUSED", "note": str(e)}
