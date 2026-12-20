# -*- coding: utf-8 -*-
"""functional — a layer for LINEAR FUNCTIONALS of the questions' outcomes (2026-11-28, queue item M; written with AI).

WHY. The judge's layers are propositional: what is true, false or undetermined in the lattice. A whole kind of
quantum claim is not a proposition but an INEQUALITY between averages: "this combination of correlations is at most
8 for any assignment of definite values, and it is 25/3 in every quantum state" (Yu and Oh's 13 rays; CHSH's 2 against
2·sqrt 2). On Yu-Oh's set the lattice says "true" and the set has classical colourings: the propositional layers see
nothing there (QZ FINDINGS F2). Both sides of such a claim are exact, and this layer computes them.

THE DOCUMENT names the combination in one more field beside the claim:

    "functional": "a + b - 1/2 a*b"        a sum of terms; a term is a number (rational, or with r2 / r3 / r6) times a
                                           product of row names; a name stands for the ±1 OBSERVABLE of its question:
                                           +1 where the row's statement holds, −1 where it fails (A = 2P − 1)

WHAT IS COMPUTED, each exactly (the judge's own field: the rationals, Q(sqrt 2) or Q(sqrt 2, sqrt 3)):

  classical   the least and the greatest value over ALL assignments of ±1 to the named questions - every question
              has one value whatever it is asked with (non-contextual). A settled row keeps its value (verified
              +1, refuted −1). By the Walsh-Hadamard transform: every assignment is counted, none sampled.
  quantum     the operator O = Σ c · Π A. A product is an observable only when its questions can be asked together
              (their projections commute): otherwise the functional is REFUSED, not averaged. Over the states of the
              knowledge K (the meet of the settled answers):
                 O is one number on K            ->  that value, exact, in EVERY state of the knowledge
                 else                            ->  exact enclosures of its least and greatest value on K
              and, exactly, by the signature of O − c on K (Sylvester's law over an ordered field; no eigenvalue is
              computed): whether O exceeds the classical maximum in every state of K, in some, or in none; and the
              same below the classical minimum.
  verdict     three-valued, as the judge's: ABOVE THE CLASSICAL MAXIMUM IN EVERY STATE / IN SOME STATES (which one is
              not settled by the document) / WITHIN THE CLASSICAL RANGE IN EVERY STATE; likewise BELOW THE MINIMUM.

A CONSTRAINT ON THE CLASSICAL SIDE (2026-11-28). After the word `given` the field may carry a formula of the same
questions, in the judge's own syntax:

    "functional": "a + b + c given ~(a & b) & ~(b & c)"

Then only the assignments that satisfy it are counted (a question is true where it shows +1) - "these two are never
both true" is how an exclusivity enters. The constraint may name further questions of the document: the assignments
then range over them too (Yu and Oh's own argument binds four rays through the other nine). Without it NO relation between the questions is assumed. The report says how
many assignments remain and - so that the two sides are compared fairly - whether the constraint itself is true in
the lattice on the knowledge: a classical side bound by something the quantum side does not satisfy is said aloud.
If no assignment satisfies the constraint there is no classical value at all, and that is the verdict.

QUESTIONS ASKED ONE AFTER ANOTHER (2026-11-29). A row may say WHEN its question is asked: "at": 1, "at": 2 (a
number; the picture is Heisenberg's - the question at a later moment is written as its own subspace). A product of
questions that cannot be asked together is still REFUSED - unless each carries a moment: then the product is the
correlation of the recorded outcomes, the earlier measured first and the state updated by its outcome (Lüders). Its
operator is the time-ordered Jordan product ½{A, ½{B, C}} (for two ±1 questions ½(AB + BA)); where the factors commute
it is the plain product, so nothing else changes. That is how a Leggett-Garg inequality is written:
    "functional": "q1*q2 + q2*q3 - q1*q3"      classically at most 1; at steps of pi/3, 3/2 in every state.

STANDING. As every lattice layer, this one rests on the declarations of the questions it used (the functional's and
the settled rows'): without a witness (`observable_ground`) it stands on credit.

MANY QUBITS (2026-11-28). Where every question is a Pauli string and the system is wider than the dense path, the
quantum side is computed on the strings (stabilizer.py, no matrices): the operator is a sum of signed strings, and on
the knowledge a string either averages to zero (it anticommutes with something settled), or is ±1 (it is in the
settled group), or still depends on the state. So in ONE settled state (GHZ and the like) the value is exact on any
number of qubits - Mermin's 2^(n−1) against the classical 2^(n/2); where the value depends on the state only a true,
not tight bound is given, and the verdict may be "NOT SETTLED BY THE BOUND" (the dense path would say "in some
states"). The classical side counts every assignment up to MAX_ATOMS open questions (2^24 with numpy).

WHAT IS NOT HERE, said aloud. Nothing of this layer is a theorem of the kernel yet: it is exact arithmetic, checked in
test_qz_judge.py against an independent computation (numpy eigenvalues, brute-force enumeration) and against the
published values (CHSH 2 and 2·sqrt 2; Yu-Oh 8 and 25/3; Mermin 2^(n/2) and 2^(n−1)). Certified by the Lean kernel
(qz_fcert.py, ZTL/lean/QZ20.lean) is one case only: nothing settled, rational data, one value in every state. The
many-qubit path is measured against the dense one, not proved. Ordinary (question-less) atoms are not taken. The
classical side has no constraint between the questions except the functional itself and what stands after `given`.
"""
import re
from fractions import Fraction as Fr
import stabilizer
try: import numpy as _np
except ImportError: _np = None

MAX_ATOMS = 24 if _np is not None else 18   # OPEN questions on the classical side, rational coefficients: 2^24 assignments,
                       # all counted (Walsh-Hadamard on 64-bit integers; MEASURED 2026-11-28: 2^20 0.05 s, 2^24 1.05 s, 128 MB)
MAX_ATOMS_EXACT = 16   # ... with coefficients outside the rationals (exact numbers, one by one)
FORCE_STABILIZER = False                     # TEST-ONLY: the many-qubit path on small systems too
MUTANT = {}            # TEST-ONLY sabotage: "classical" skips half of the assignments; "sign" reads A as 1 − 2P;
                       # "given" forgets the constraint; "wide_keep" (many qubits) keeps strings that average to zero;
                       # "order" nests a sequential product against time


class Refused(Exception):
    pass


def parse(text, number):
    """ "a + b - 1/2 a*b" -> [(coefficient, [names])]; `number` reads a coefficient"""
    t = str(text).strip()
    if not t: raise Refused("an empty functional")
    toks = re.findall(r"\s*([+\-*]|[A-Za-z_][A-Za-z_0-9]*|[0-9./]+(?:r[236])?|.)", t)
    terms, i, first = [], 0, True
    is_name = lambda x: re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", x) and not re.fullmatch(r"r[236]", x)
    is_num = lambda x: re.fullmatch(r"(?:[0-9./]+(?:r[236])?|r[236])", x)
    while i < len(toks):
        sign = 1
        if toks[i] in "+-":
            sign = -1 if toks[i] == "-" else 1; i += 1
        elif not first: raise Refused(f"'{toks[i]}': a term must begin with + or -")
        first = False
        if i >= len(toks): raise Refused("a sign with no term after it")
        coef, names = None, []
        if is_num(toks[i]):
            try: coef = number(toks[i])
            except (ValueError, ZeroDivisionError) as e: raise Refused(f"'{toks[i]}' is not a number: {e}")
            i += 1
            if i < len(toks) and toks[i] == "*":
                i += 1
                if i >= len(toks) or not is_name(toks[i]): raise Refused("'*' with no question after it")
        while i < len(toks) and is_name(toks[i]):
            names.append(toks[i]); i += 1
            if i < len(toks) and toks[i] == "*":
                i += 1
                if i >= len(toks) or not is_name(toks[i]): raise Refused("'*' with no question after it")
        if coef is None and not names: raise Refused(f"'{toks[i] if i < len(toks) else ''}': not a term of a functional")
        terms.append(((coef if coef is not None else Fr(1)) * sign, names))
    return terms


# ---- exact linear algebra over the judge's ordered fields -----------------------------------------------------
def _mm(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def _tr(A): return [list(c) for c in zip(*A)]
def _eye(n): return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def _solve(A, B):
    """X with A·X = B, A square and invertible (a Gram matrix of a basis)"""
    n = len(A); M = [list(r) + list(b) for r, b in zip(A, B)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]; d = M[c][c]; M[c] = [x / d for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [r[n:] for r in M]


def projector(basis, n):
    """the orthogonal projection on the span of the rows of `basis` (independent rows): Bᵀ (B Bᵀ)⁻¹ B"""
    if not basis: return [[Fr(0)] * n for _ in range(n)]
    B = [list(r) for r in basis]
    return _mm(_tr(B), _solve(_mm(B, _tr(B)), B))


def inertia(A):
    """the signature (positive, negative, zero) of a symmetric matrix over an ordered field, by congruences"""
    A = [list(r) for r in A]; act = list(range(len(A))); pos = neg = zero = 0
    while act:
        i = next((i for i in act if A[i][i] != 0), None)
        if i is None:
            pair = next(((i, j) for i in act for j in act if i < j and A[i][j] != 0), None)
            if pair is None: zero += len(act); break
            i, j = pair                                    # both diagonals are zero: add row/column j to i -> 2·A[i][j]
            for k in act: A[i][k] = A[i][k] + A[j][k]
            for k in act: A[k][i] = A[k][i] + A[k][j]
        d = A[i][i]
        if d > 0: pos += 1
        else: neg += 1
        rest = [j for j in act if j != i]
        for j in rest:
            if A[j][i] != 0:
                f = A[j][i] / d
                for k in rest: A[j][k] = A[j][k] - f * A[i][k]
        act = rest
    return pos, neg, zero


def _dec(lo, hi, digits=9):
    s = 10 ** digits; dn, up = (lo * s).__floor__(), (hi * s).__ceil__()
    d = lambda k: ("-" if k < 0 else "") + f"{abs(k) // s}.{abs(k) % s:0{digits}d}"
    return [d(dn), d(up)]


def _upper(x):
    """a rational not below |x|"""
    if isinstance(x, (int, Fr)): return abs(Fr(x))
    lo, hi = x.approx(12); return max(abs(lo), abs(hi))


def truth_of(f, env):
    """a formula as an ordinary Boolean function of its atoms (the kernel's connectives); env: atom -> True/False"""
    if f is True or f is False: return f
    if isinstance(f, str): return env(f)
    if f[0] == "not": return not truth_of(f[1], env)
    x, y = truth_of(f[1], env), truth_of(f[2], env)
    return {"and": x and y, "or": x or y, "imp": (not x) or y, "xor": x != y, "xnor": x == y,
            "nand": not (x and y), "nor": not (x or y)}[f[0]]


def when(row):
    """the moment a row's question is asked (`at`: a number), or None for a question with no moment"""
    t = str(row.get("at") if row.get("at") is not None else "").strip()
    if not t: return None
    try: return Fr(t)
    except (ValueError, ZeroDivisionError): raise Refused(f"'at': {t!r} is not a moment (write a number: 1, 2, 3/2)")


def _order(ns, rows):
    """the factors of a product in the order they are asked: those with no moment first, then by `at`"""
    return sorted(ns, key=lambda a: (when(rows[a]) is not None, when(rows[a]) or 0), reverse=bool(MUTANT.get("order")))


def _may_follow(a, b, rows):
    """two questions that cannot be asked together may still stand in one product when they are asked at DIFFERENT moments"""
    ta, tb = when(rows[a]), when(rows[b])
    if ta is None or tb is None:
        raise Refused(f"the product {a}*{b}: the two questions cannot be asked together, so their product is not an "
                      f"observable and has no average - unless the rows say WHEN each is asked (`at`): then it is read "
                      f"as the correlation of the two recorded outcomes, the earlier measured first")
    if ta == tb:
        raise Refused(f"the product {a}*{b}: the two questions cannot be asked together, and both are asked at the moment {ta}")


def _classical(terms, cnames, rows, phi):
    """every assignment of ±1 to the questions (a settled one keeps its value), counted by the Walsh-Hadamard
    transform; with a constraint only those that satisfy it. -> (values kept, N, fixed) - values as exact numbers.
    Rational coefficients go through 64-bit integers (numpy) when they fit: MEASURED 2026-11-28, 2^24 assignments 1.05 s."""
    done = lambda a: rows[a].get("status") in ("verified", "refuted")
    free = [a for a in cnames if not done(a)]; idx = {a: i for i, a in enumerate(free)}
    fixed = {a: (1 if rows[a]["status"] == "verified" else -1) for a in cnames if done(a)}
    coef = {}
    for c, ns in terms:
        m = 0
        for a in ns:
            if a in fixed: c = c * fixed[a]
            else: m ^= 1 << idx[a]                                   # A·A = 1: an even power drops out
        coef[m] = coef.get(m, Fr(0)) + c
    n = len(free); N = 1 << n
    rational = all(isinstance(c, (int, Fr)) for c in coef.values())
    if n > (MAX_ATOMS if rational else MAX_ATOMS_EXACT):
        raise Refused(f"{n} open questions in one functional" + ("" if rational else " with coefficients outside the rationals")
                      + f": at most {MAX_ATOMS if rational else MAX_ATOMS_EXACT} (every assignment is counted, none sampled)")
    E = 1
    if rational:
        import math
        for c in coef.values(): E = E * Fr(c).denominator // math.gcd(E, Fr(c).denominator)
    f = None
    if rational and _np is not None and sum(abs(int(c * E)) for c in coef.values()) < 2 ** 62:
        f = _np.zeros(N, dtype=_np.int64)
        for m, c in coef.items(): f[m] = int(c * E)
        h = 1
        while h < N:                                                 # f[s] <- Σ_m coef[m]·(−1)^|s & m|
            f = f.reshape(-1, 2, h); f = _np.stack([f[:, 0, :] + f[:, 1, :], f[:, 0, :] - f[:, 1, :]], axis=1).reshape(-1); h *= 2
    else:
        f = [coef.get(m, Fr(0)) for m in range(N)]; h = 1
        while h < N:
            for i in range(0, N, 2 * h):
                for j in range(i, i + h):
                    x, y = f[j], f[j + h]; f[j], f[j + h] = x + y, x - y
            h *= 2
    keep = None
    if MUTANT.get("classical"): keep = [k < max(1, N // 2) for k in range(N)]
    if phi is not None:                                              # only the assignments that satisfy the constraint
        full = (1 << N) - 1; col = {}
        for a, i in idx.items():                                     # bit k of the column: the question is TRUE (+1) under k,
            m = (1 << (1 << i)) - 1; size = 1 << (i + 1)             # that is, bit i of k is 0
            while size < N: m |= m << size; size <<= 1
            col[a] = m
        def tt(g):
            if g is True: return full
            if g is False: return 0
            if isinstance(g, str): return col[g] if g in col else (full if fixed[g] == 1 else 0)
            if g[0] == "not": return full ^ tt(g[1])
            x, y = tt(g[1]), tt(g[2])
            return {"and": x & y, "or": x | y, "imp": (full ^ x) | y, "xor": x ^ y, "xnor": full ^ x ^ y,
                    "nand": full ^ (x & y), "nor": full ^ (x | y)}[g[0]]
        ok_ = full if MUTANT.get("given") else tt(phi)
        bits = [(ok_ >> k) & 1 == 1 for k in range(N)] if N <= 4096 else None
        if bits is None:
            raw = ok_.to_bytes((N + 7) // 8, "little")
            bits = (_np.unpackbits(_np.frombuffer(raw, dtype=_np.uint8), bitorder="little")[:N].astype(bool) if _np is not None
                    else [(ok_ >> k) & 1 == 1 for k in range(N)])
        keep = bits if keep is None else [a and b for a, b in zip(keep, bits)]
    if keep is None:
        vals = f
    elif _np is not None and not isinstance(f, list):
        vals = f[_np.asarray(keep, dtype=bool)]
    else:
        vals = [v for v, k in zip(f, keep) if k]
    count = len(vals)
    if count == 0: return None, None, N, 0, fixed
    if isinstance(vals, list): return max(vals), min(vals), N, count, fixed
    return Fr(int(vals.max()), E), Fr(int(vals.min()), E), N, count, fixed


def _wide(terms, names, cnames, rows, obs, width, phi, atoms_of):
    """the quantum side on MANY QUBITS, every question a Pauli string (stabilizer.py; no matrices).
    A product of commuting strings is a signed string, so the operator is a sum Σ c_g·g. On the knowledge K (the common
    +1 eigenspace of the settled strings' group S): a string that anticommutes with an element of S averages to zero
    in every state of K; a string of ±S is the number ±1 there; any other acts on K as a traceless ±1 operator. So O
    is ONE NUMBER on K exactly when the strings outside ±S cancel class by class (modulo S); else its value depends on
    the state, and here only the bound |O − λ| ≤ Σ|c| over the remaining classes is given - true, not tight."""
    strings = {a: stabilizer.parse(obs[a][1])[0] for a in obs}
    sg = (lambda p: stabilizer.neg(p)) if MUTANT.get("sign") else (lambda p: p)
    done = lambda a: rows[a].get("status") in ("verified", "refuted")
    K = stabilizer.Group(width)
    for a in rows:
        if a in obs and done(a): K.add(strings[a] if rows[a]["status"] == "verified" else stabilizer.neg(strings[a]))
    if K.zero: raise Refused("the settled answers cannot hold together: no state gives all of them")
    seq = []
    for _, ns in terms:
        for i, a in enumerate(ns):
            for b in ns[i + 1:]:
                if a != b and not stabilizer.commute(strings[a], strings[b]):
                    _may_follow(a, b, rows)
                    if "*".join(ns) not in seq: seq.append("*".join(ns))
    lam, rest = Fr(0), {}
    for c, ns in terms:
        g = (0, 0, 0)                                                # the time-ordered Jordan product ½{A, ½{B, ...}} of strings:
        for a in reversed(_order(ns, rows)):                         # the product where they commute, ZERO where they anticommute
            if g is not None: g = stabilizer.mul(sg(strings[a]), g) if stabilizer.commute(strings[a], g) else None
        if g is None: continue
        if not K.commutes(g) and not MUTANT.get("wide_keep"): continue   # averages to zero in every state of the knowledge
        r = K.reduce(g); k0 = bin(r[0] & r[1]).count("1") % 4        # the Hermitian string of this class has phase i^(number of Y)
        if (r[2] - k0) % 4 not in (0, 2): raise Refused("a phase i in a product of commuting Hermitian strings: not possible")
        sign = 1 if (r[2] - k0) % 4 == 0 else -1
        if r[0] == 0 and r[1] == 0: lam = lam + c * sign
        else: rest[(r[0], r[1])] = rest.get((r[0], r[1]), Fr(0)) + c * sign
    rest = {k: v for k, v in rest.items() if v != 0}
    given_lat = None
    if phi is not None:
        ga = sorted(atoms_of(phi))
        st = stabilizer.layers(width, strings, [(a, rows[a]["status"] == "verified") for a in rows if a in obs and done(a)],
                               [phi], ga, [], [], False)
        given_lat = st["lat"] if "stop" not in st else "not computed (the constraint joins questions that do not commute)"
    return lam, rest, 2 ** (width - K.rank), given_lat, seq


def from_data(terms, data, conf, cmax, cmin, exact, scalar_of):
    """THE SAME FUNCTIONAL FROM COUNTS (2026-11-29, queue item S; the curator: "нет точного, делаем вероятностный").
    data: the experiments - {"measures": [names], "counts": {"010": n, ...}, "procedure": "joint" | "sequential",
    "ground": a witness}; a character of a counted string is the outcome of the question at that place of `measures`,
    0 = the statement held (+1), 1 = it failed (−1). A term is estimated from ONE experiment that measures all its
    questions; the terms of one experiment are added shot by shot into one bounded quantity, and Hoeffding's bound is
    taken on that (stats.py; the experiments hold together at the stated confidence - the union bound).
    scalar_of(names) -> +1 / −1 when the product of these questions is that number BY ALGEBRA, else None.
    No exact value is earned from counts; an inequality with a margin wider than the interval is."""
    import stats, itertools
    if isinstance(data, dict): return from_estimates(terms, data, conf, cmax, cmin, exact, scalar_of)
    if not isinstance(data, list) or not data: raise Refused("`data` must be a list of experiments, or {'estimates': [...]}")
    delta = stats.confidence(conf); exps = []
    for k, e in enumerate(data):
        if not isinstance(e, dict) or not isinstance(e.get("measures"), list) or not isinstance(e.get("counts"), dict):
            raise Refused(f"data[{k}]: an experiment is {{'measures': [names], 'counts': {{'01': n, ...}}}}")
        ms = [str(a) for a in e["measures"]]
        if len(set(ms)) != len(ms) or not ms or len(ms) > 12: raise Refused(f"data[{k}]: 1 to 12 different questions in `measures`")
        cs = {}
        for b, c in e["counts"].items():
            if len(str(b)) != len(ms) or set(str(b)) - set("01") or not isinstance(c, int) or isinstance(c, bool) or c < 0:
                raise Refused(f"data[{k}]: the count {b!r}: {c!r} - a string of {len(ms)} characters 0/1 and a whole number of runs")
            cs[str(b)] = c
        n = sum(cs.values())
        if n == 0: raise Refused(f"data[{k}]: no runs")
        exps.append({"measures": ms, "counts": cs, "n": n, "procedure": str(e.get("procedure") or "joint").strip(),
                     "ground": str(e.get("ground") or "").strip()})
    const, per, missing, tauto, used_terms = Fr(0), {}, [], [], []
    for c, ns in terms:
        odd = sorted(a for a in set(ns) if ns.count(a) % 2)                # A·A = 1
        if not odd: const += c; continue
        k = next((k for k, e in enumerate(exps) if all(a in e["measures"] for a in odd)), None)
        if k is None: missing.append("*".join(ns)); continue
        per.setdefault(k, []).append((c, odd)); used_terms.append({"term": "*".join(ns), "experiment": k})
        sc = scalar_of(ns)
        if sc is not None and len(odd) >= 2 and exps[k]["procedure"] != "sequential": tauto.append("*".join(ns))
    if missing: raise Refused(f"no experiment in `data` measures together the questions of {missing}")
    est, eps, shown = const, Fr(0), []
    for k, ts in per.items():
        e = exps[k]; ms = e["measures"]
        val = lambda bits: sum((c * (-1) ** sum(bits[ms.index(a)] == "1" for a in odd) for c, odd in ts), Fr(0))
        allv = [val("".join(b)) for b in itertools.product("01", repeat=len(ms))]
        span = max(allv) - min(allv)
        mean = sum((val(b) * n_ for b, n_ in e["counts"].items()), Fr(0)) / e["n"]
        h = span * stats.sqrt_upper(stats.ln_upper(Fr(2 * len(per)) / delta) / (2 * e["n"]))
        est += mean; eps += h
        shown.append({"experiment": k, "measures": ms, "runs": e["n"], "mean": _dec(mean, mean)[0], "half_width": _dec(h, h)[1]})
    lo, hi = est - eps, est + eps
    out = {"confidence": str(conf), "experiments": shown, "terms": used_terms, "estimate": _dec(est, est)[0],
           "interval": [_dec(lo, lo)[0], _dec(hi, hi)[1]],
           "rule": "Hoeffding's bound on each experiment's shot-by-shot sum, rounded outward; together at this confidence (union bound)",
           "assumes": "the runs are independent and alike; a counted string is read as `measures` says",
           "exact": "no exact value is earned from counts - only that the true value lies in the interval, at this confidence"}
    at = f" AT {conf}"
    if tauto:
        out["tautology"] = {"terms": tauto,
                            "why": "by algebra the product of these questions is ±1: read off ONE joint measurement of them it is that "
                                   "number in every run, whatever the state and whatever the noise - such counts test nothing. Each "
                                   "question must be measured by a procedure that does not depend on what it is measured with "
                                   "(`procedure`: `sequential`)"}
        out["verdict"] = "NOT SHOWN: " + ", ".join(tauto) + " are tautologies of a joint reading"
    elif lo > cmax: out["verdict"] = "ABOVE THE CLASSICAL MAXIMUM" + at
    elif hi < cmin: out["verdict"] = "BELOW THE CLASSICAL MINIMUM" + at
    else: out["verdict"] = "NOT SHOWN" + at + ": the interval reaches into the classical range"
    bare = [s_["experiment"] for s_ in shown if not exps[s_["experiment"]]["ground"]]
    out["standing"] = "documented" if not bare else f"on credit: the experiments {bare} name no ground (the job, the log)"
    if exact is not None:
        inside = lo <= exact <= hi
        out["against_exact"] = {"exact": str(exact), "inside": inside,
                                "says": ("the counts agree with the exact value of the declared questions in the settled state" if inside else
                                         "the exact value lies OUTSIDE the interval: the declared questions, the state, or the device is not as written")}
    return out


MUTANT_ESTIMATES_INDEPENDENT = False   # TEST-ONLY sabotage: errors without a covariance are silently taken as independent


def estimates_interval(terms, data, conf, scalar_of):
    """THE SAME FUNCTIONAL FROM PUBLISHED ESTIMATES (2026-12-17; Logik2, 12-09: unfolded collider results are averages
    with errors and a covariance, not shot-by-shot counts; writing them as counts would forge the ground).
    data: {"estimates": [{"term": "a*b", "value": "0.31", "sigma": "0.02", "ground": a witness}, ...],
           "rule": "gaussian" | "chebyshev",  "covariance": [[...]] (optional; the order of `estimates`)}.
    An estimate is read as the average of the product of its questions. The functional is a linear combination c·t
    of them, so its standard deviation is sqrt(c' S c) with the covariance S; WITHOUT a covariance nothing is assumed
    about how the errors hang together and the worst case is taken: sum |c_i|·sigma_i (it holds for every
    correlation). The interval is k sigmas wide by the DECLARED rule (stats.k_sigma) - there is no default: a
    Gaussian error is a premise about the publication, said by the document, not by the judge.
    Numbers are written as text, as published; the two authorities for an error are not mixed (sigma OR covariance)."""
    import stats
    def num(x, what):
        if isinstance(x, bool) or not isinstance(x, (str, int)): raise Refused(f"{what}: a number is written as text, as published: {x!r}")
        try: return Fr(str(x).strip())
        except (ValueError, ZeroDivisionError): raise Refused(f"{what}: not a number: {x!r}")
    ests = data.get("estimates")
    if not isinstance(ests, list) or not ests or len(ests) > 64: raise Refused("`data.estimates` is a list of 1 to 64 estimates")
    rule = str(data.get("rule") or "").strip()
    if rule not in ("gaussian", "chebyshev"):
        raise Refused("`data.rule` must say how an error is read: `gaussian` (the publication's errors are normal - a premise) "
                      "or `chebyshev` (no premise about the distribution; wider)")
    delta = stats.confidence(conf); cov = data.get("covariance"); keys, vals, sigs, grounds, procs, through = [], [], [], [], [], []
    for k, e in enumerate(ests):
        if not isinstance(e, dict) or not isinstance(e.get("term"), str):
            raise Refused(f"estimates[{k}]: an estimate is {{'term': 'a*b', 'value': '0.31', 'sigma': '0.02'}}")
        ns = [t.strip() for t in e["term"].split("*")]
        key = tuple(sorted(a for a in set(ns) if ns.count(a) % 2))
        if not key or "" in key: raise Refused(f"estimates[{k}]: the term {e['term']!r} names no question")
        if key in keys: raise Refused(f"estimates[{k}]: {e['term']!r} is estimated twice")
        keys.append(key); vals.append(num(e.get("value"), f"estimates[{k}].value"))
        if (cov is None) == (e.get("sigma") is None):
            raise Refused(f"estimates[{k}]: an error comes from ONE authority - `sigma` on every estimate, or `data.covariance`, not both and not neither")
        if cov is None:
            sg = num(e["sigma"], f"estimates[{k}].sigma")
            if sg <= 0: raise Refused(f"estimates[{k}]: sigma must be above 0 - an exact value is a row of the document, not data")
            sigs.append(sg)
        grounds.append(str(e.get("ground") or data.get("ground") or "").strip()); procs.append(str(e.get("procedure") or "joint").strip())
        ob = str(e.get("obtained") or data.get("obtained") or "measured").strip()
        if ob not in ("measured", "reconstructed"): raise Refused(f"estimates[{k}]: `obtained` is `measured` or `reconstructed`: {ob!r}")
        th = str(e.get("through") or data.get("through") or "").strip()
        if ob == "reconstructed" and not th:
            raise Refused(f"estimates[{k}]: a reconstructed outcome names what it is reconstructed `through` - the premise that turns what was "
                          "recorded into this average")
        through.append(th if ob == "reconstructed" else "")
    if cov is not None:
        n = len(ests)
        if not isinstance(cov, list) or len(cov) != n or any(not isinstance(r, list) or len(r) != n for r in cov):
            raise Refused(f"`data.covariance` is a {n} by {n} table, in the order of `estimates`")
        cov = [[num(x, f"covariance[{i}][{j}]") for j, x in enumerate(r)] for i, r in enumerate(cov)]
        if any(cov[i][j] != cov[j][i] for i in range(n) for j in range(i)): raise Refused("`data.covariance` is not symmetric")
        if any(cov[i][i] <= 0 for i in range(n)): raise Refused("`data.covariance`: a variance on the diagonal must be above 0")
        if not stats.positive_semidefinite(cov): raise Refused("`data.covariance` is not a covariance: it gives some combination a negative variance")
    const, coef, missing, tauto, used_terms = Fr(0), {}, [], [], []
    for c, ns in terms:
        odd = tuple(sorted(a for a in set(ns) if ns.count(a) % 2))
        if not odd: const += c; continue
        if odd not in keys: missing.append("*".join(ns)); continue
        i = keys.index(odd); coef[i] = coef.get(i, Fr(0)) + c; used_terms.append({"term": "*".join(ns), "estimate": i})
        if scalar_of is not None and scalar_of(ns) is not None and len(odd) >= 2 and procs[i] != "sequential": tauto.append("*".join(ns))
    if missing: raise Refused(f"no estimate in `data` is of the terms {missing}")
    used = sorted(i for i in coef if coef[i] != 0)
    est = const + sum((coef[i] * vals[i] for i in used), Fr(0))
    if cov is None:
        sd = sum((abs(coef[i]) * sigs[i] for i in used), Fr(0))
        if MUTANT_ESTIMATES_INDEPENDENT: sd = stats.sqrt_upper(sum(((coef[i] * sigs[i]) ** 2 for i in used), Fr(0)))
        how = "no covariance given: the worst case over every correlation, sum |c|*sigma"
    else:
        var = sum((coef[i] * coef[j] * cov[i][j] for i in used for j in used), Fr(0))
        sd = stats.sqrt_upper(var); how = "sqrt(c' S c) with the covariance given"
    k = stats.k_sigma(rule, delta); h = k * sd; lo, hi = est - h, est + h
    out = {"confidence": str(conf), "terms": used_terms,
           "estimates": [{"estimate": i, "term": "*".join(keys[i]), "value": str(vals[i]), "coefficient": str(coef[i])} for i in used],
           "estimate": _dec(est, est)[0], "sigma": _dec(sd, sd)[1], "sigmas": _dec(k, k)[1], "interval": [_dec(lo, lo)[0], _dec(hi, hi)[1]],
           "rule": (f"{rule}: " + ("P(|X - E| >= k*sigma) <= exp(-k^2/2) for a normal X - a bound on the normal quantile, wider than the table's"
                                  if rule == "gaussian" else "P(|X - E| >= k*sigma) <= 1/k^2 for any distribution with that sigma")
                    + f"; the functional's sigma: {how}; rounded outward"),
           "assumes": ("each estimate is the average of the product of its questions, unbiased, with the stated error"
                       + ("; the errors are JOINTLY normal (each normal on its own is not enough: the sum need not be normal then)"
                          if rule == "gaussian" else "")),
           "exact": "no exact value is earned from estimates - only that the true value lies in the interval, at this confidence"}
    bare = [i for i in used if not grounds[i]]
    prem = sorted({through[i] for i in used if through[i]})
    out["standing"] = "documented" if not bare else f"on credit: the estimates {bare} name no ground (the publication, the record)"
    if prem:
        # AN OUTCOME THAT WAS NOT MEASURED BUT RECONSTRUCTED (Logik2, 12-09: at a collider the spin is inferred from decay
        # angles through quantum mechanics itself): the number is then a statement about the premise AND the state. It is
        # said in the standing, and a verdict drawn from it holds only with that premise - which is a row of its own.
        out["reconstructed_through"] = prem
        out["standing"] += "; CONDITIONAL: the outcomes are reconstructed, not measured - the verdict holds only with the premise(s) " + \
                           "; ".join(repr(t) for t in prem) + ", to be carried as a row with its own ground"
    return out, lo, hi, tauto


def from_estimates(terms, data, conf, cmax, cmin, exact, scalar_of):
    """the functional from published estimates against the classical range (see estimates_interval)"""
    out, lo, hi, tauto = estimates_interval(terms, data, conf, scalar_of)
    at = f" AT {conf}"
    if tauto:
        out["tautology"] = {"terms": tauto,
                            "why": "by algebra the product of these questions is ±1: an average of it read off one joint measurement is "
                                   "that number whatever the state - such an estimate tests nothing (`procedure`: `sequential`)"}
        out["verdict"] = "NOT SHOWN: " + ", ".join(tauto) + " are tautologies of a joint reading"
    elif lo > cmax: out["verdict"] = "ABOVE THE CLASSICAL MAXIMUM" + at
    elif hi < cmin: out["verdict"] = "BELOW THE CLASSICAL MINIMUM" + at
    else: out["verdict"] = "NOT SHOWN" + at + ": the interval reaches into the classical range"
    if exact is not None:
        inside = lo <= exact <= hi
        out["against_exact"] = {"exact": str(exact), "inside": inside,
                                "says": ("the estimates agree with the exact value of the declared questions in the settled state" if inside else
                                         "the exact value lies OUTSIDE the interval: the declared questions, the state, or the source is not as written")}
    return out


def layer(text, rows, lattice, number, formalize=None, atoms_of=None, max_dim=16, data=None, conf=None):
    """-> the report of the functional (a dict), or {"verdict": "REFUSED", "note": why}.
    rows: name -> row; lattice: questions -> the judge's Lattice (raises ValueError by form); number: a coefficient;
    formalize, atoms_of: the kernel's reader of a formula and its atoms (for the part after `given`); max_dim: the
    dense path's limit - beyond it, questions that are all Pauli strings go by the stabilizer formalism"""
    whole = str(text); text, _, given = whole.partition(" given ")
    try:
        terms = parse(text, number)
        phi = None
        if given.strip():
            if formalize is None: raise Refused("a constraint is given, and no reader of formulas was passed")
            try: phi = formalize(given)
            except Exception as e: raise Refused(f"the constraint after `given` is not a formula: {e}")
        names = sorted({a for _, ns in terms for a in ns})
        if not names: raise Refused("no question is named: a functional of nothing")
        # the classical side ranges over the functional's questions AND those the constraint names beside them
        cnames = names + (sorted(a for a in atoms_of(phi) if a not in names) if phi is not None else [])
        missing = [a for a in cnames if a not in rows]
        if missing: raise Refused(f"no row for {missing}")
        obs = {}
        for a, x in rows.items():
            if (x.get("observable") or "").strip(): obs[a] = ("pauli", x["observable"])
            elif (x.get("subspace") or "").strip(): obs[a] = ("subspace", x["subspace"])
        plain = [a for a in cnames if a not in obs]
        if plain: raise Refused(f"{plain} name no question (observable or subspace): this layer takes questions only")
        done = lambda a: rows[a].get("status") in ("verified", "refuted")
        wide = None
        if all(kind == "pauli" for kind, _ in obs.values()):
            try: widths = {stabilizer.parse(spec)[1] for _, spec in obs.values()}
            except ValueError: widths = set()
            if len(widths) == 1 and (2 ** min(widths) > max_dim or FORCE_STABILIZER): wide = min(widths)
        say_scalar = lambda k: "every state of the knowledge" if k > 1 else "the one state the document settles"
        if wide is not None:
            lam, rest, kdim, given_lat, seq = _wide(terms, names, cnames, rows, obs, wide, phi, atoms_of)
            strings_w = {a: stabilizer.parse(obs[a][1])[0] for a in obs}
            space = 2 ** wide; method = "stabilizer formalism (stabilizer.py): no matrices"
        else:
            try: L = lattice(obs)
            except ValueError as e: raise Refused(str(e))
            S = L.S; n = S.n; I = _eye(n)
            know = L.settled(rows, rows)
            if know == (): raise Refused("the settled answers cannot hold together: no state gives all of them")
            P = {a: projector(L.atom[a], n) for a in names}
            sgn = -1 if MUTANT.get("sign") else 1
            A = {a: [[sgn * (2 * P[a][i][j] - I[i][j]) for j in range(n)] for i in range(n)] for a in names}
            # every product must be an observable: its questions can be asked together - or one after another (`at`)
            seq = []
            for _, ns in terms:
                for i, a in enumerate(ns):
                    for b in ns[i + 1:]:
                        if a != b and _mm(P[a], P[b]) != _mm(P[b], P[a]):
                            _may_follow(a, b, rows)
                            if "*".join(ns) not in seq: seq.append("*".join(ns))
            kdim = len(know) // 2; space = L.dim; method = None; given_lat = None
            if phi is not None:
                v_ = L.value(phi)
                given_lat = "true" if S.leq(know, v_) else "false" if S.leq(know, S.comp(v_)) else "undetermined"
        # ---- classical
        cmax, cmin, N, allowed, fixed = _classical(terms, cnames, rows, phi)
        if allowed == 0:
            return {"text": whole, "questions": names, "verdict": "NO CLASSICAL ASSIGNMENT",
                    "classical": {"assignments": N, "allowed": 0, "given": given.strip()},
                    "note": "no assignment of definite values satisfies the constraint: there is no classical value to compare with"}
        out = {"text": whole, "questions": names,
               "reading": "each name is the ±1 observable of its question: +1 where the statement holds",
               "classical": {"min": str(cmin), "max": str(cmax), "assignments": N,
                             "kept": {a: v for a, v in sorted(fixed.items())},
                             "ground": "every assignment of one value per question, counted (Walsh-Hadamard)"},
               "knowledge_dimension": kdim, "space_dimension": space}
        if method: out["method"] = method
        if seq:
            out["sequential"] = {"terms": seq,
                                 "reading": "these products join questions asked at different moments: each is the average of the "
                                            "product of the RECORDED outcomes, the earlier measured first and the state updated by "
                                            "it (Lüders); a term is its own experiment - only its own questions are measured. On the "
                                            "classical side every question has one value whenever it is asked: that is TWO "
                                            "assumptions together - a definite value at every moment (macrorealism) and a measurement "
                                            "that does not disturb what is measured later. A violation refutes the two together and "
                                            "does not say which"}
        if phi is not None:
            out["classical"].update(allowed=allowed, given=given.strip(), given_in_the_lattice=given_lat)
            if given_lat != "true":
                out["classical"]["warning"] = (f"the constraint is {given_lat} in the lattice on the knowledge: the classical side is "
                                               f"bound by something the quantum side does not satisfy")
        # ---- quantum
        loose = False
        if wide is not None:
            if not rest:
                out["quantum"] = {"value": str(lam), "in": say_scalar(kdim)}
                up = "every" if lam > cmax else "none"; down = "every" if lam < cmin else "none"
            else:
                B_ = sum((abs(v) if isinstance(v, (int, Fr)) else _upper(v) for v in rest.values()), Fr(0)); loose = True
                lo_, hi_ = (lam - B_, lam + B_) if isinstance(lam, (int, Fr)) else (lam.approx(12)[0] - B_, lam.approx(12)[1] + B_)
                out["quantum"] = {"min_within": _dec(lo_, lo_), "max_within": _dec(hi_, hi_), "in": "the states of the knowledge",
                                  "bound": "true, not tight: the value depends on the state, and on many qubits only "
                                           "|O − λ| ≤ Σ|c| over the classes of strings outside the knowledge's group is computed"}
                out["quantum"]["min_within"] = [out["quantum"]["min_within"][0], "?"]; out["quantum"]["max_within"] = ["?", out["quantum"]["max_within"][1]]
                up = "every" if lo_ > cmax else "none" if hi_ <= cmax else "not settled"
                down = "every" if hi_ < cmin else "none" if lo_ >= cmin else "not settled"
        else:
            O = [[Fr(0)] * n for _ in range(n)]
            for c, ns in terms:
                T = I                                                  # the time-ordered Jordan product ½{A, ½{B, ...}}: the
                for a in reversed(_order(ns, rows)):                   # plain product where the factors commute
                    X, Y = _mm(A[a], T), _mm(T, A[a])
                    T = X if X == Y else [[(X[i][j] + Y[i][j]) / 2 for j in range(n)] for i in range(n)]
                O = [[O[i][j] + c * T[i][j] for j in range(n)] for i in range(n)]
            B = [list(r) for r in know]; k = len(B)
            G = _mm(_mm(B, O), _tr(B)); M = _mm(B, _tr(B))
            lam = G[0][0] / M[0][0]
            scalar = all(G[i][j] == lam * M[i][j] for i in range(k) for j in range(k))
            shifted = lambda c: [[G[i][j] - c * M[i][j] for j in range(k)] for i in range(k)]
            def how(c, above):                                         # O > c (above) or O < c in every / some / no state of K
                pos, neg, _ = inertia(shifted(c)); m = pos if above else neg
                return "every" if m == k else "some" if m else "none"
            if scalar:
                out["quantum"] = {"value": str(lam), "in": say_scalar(kdim)}
            else:
                bound = sum((_upper(c) for c, _ in terms), Fr(0)) + 1  # |O| ≤ Σ|c|: every product of ±1 observables has norm 1
                def edge(top):                                         # the greatest (least) value of O on K, enclosed
                    lo, hi = -bound, bound
                    for _ in range(64):
                        if hi - lo < Fr(1, 10 ** 10): break
                        mid = (lo + hi) / 2; pos, neg, _ = inertia(shifted(mid))
                        if top: lo, hi = (mid, hi) if pos else (lo, mid)   # some state above mid?
                        else: lo, hi = (lo, mid) if neg else (mid, hi)     # some state below mid?
                    return _dec(lo, hi)
                out["quantum"] = {"min_within": edge(False), "max_within": edge(True), "in": "the states of the knowledge"}
            up, down = how(cmax, True), how(cmin, False)
        if "value" in out["quantum"] and any(t in out["quantum"]["value"] for t in ("r2", "r3", "r6")):
            out["quantum"]["within"] = _dec(*lam.approx(12))
        out["above_classical_max"], out["below_classical_min"] = up, down
        if data is not None:                                          # the second mode: the same functional from counts
            if wide is not None:
                def scalar_of(ns):
                    g_ = (0, 0, 0)
                    for a_ in reversed(_order(ns, rows)):
                        if g_ is not None: g_ = stabilizer.mul(strings_w[a_], g_) if stabilizer.commute(strings_w[a_], g_) else None
                    return None if g_ is None or g_[0] or g_[1] else (1 if g_[2] == 0 else -1 if g_[2] == 2 else None)
            else:
                def scalar_of(ns):
                    T_ = I
                    for a_ in reversed(_order(ns, rows)):
                        X_, Y_ = _mm(A[a_], T_), _mm(T_, A[a_])
                        T_ = X_ if X_ == Y_ else [[(X_[i][j] + Y_[i][j]) / 2 for j in range(n)] for i in range(n)]
                    return 1 if T_ == I else -1 if T_ == [[-x for x in r_] for r_ in I] else None
            ex_ = lam if "value" in out["quantum"] else None
            out["data"] = from_data(terms, data, conf if conf is not None else "0.99", cmax, cmin, ex_, scalar_of)
        say = []
        if up in ("every", "some"): say.append("ABOVE THE CLASSICAL MAXIMUM IN " + ("EVERY STATE" if up == "every" else "SOME STATES"))
        if down in ("every", "some"): say.append("BELOW THE CLASSICAL MINIMUM IN " + ("EVERY STATE" if down == "every" else "SOME STATES"))
        if "not settled" in (up, down):
            out["verdict"] = "; ".join(say + ["NOT SETTLED BY THE BOUND"])
            out["note"] = "many qubits and a value that depends on the state: the bound computed does not decide the comparison"
        else:
            out["verdict"] = "; ".join(say) if say else "WITHIN THE CLASSICAL RANGE IN EVERY STATE"
            if "SOME" in out["verdict"]: out["note"] = "which state is not settled by the document: the knowledge has states on both sides"
        if not any(done(a) for a in obs):                             # no state is settled: one verdict for all?
            out["state_independent"] = "SOME" not in out["verdict"] and "NOT SETTLED" not in out["verdict"]
        used = sorted(set(cnames) | {a for a in obs if done(a)})
        bare = [a for a in used if not (rows[a].get("observable_ground") or "").strip()]
        out["declarations"] = {"used": used, "not_grounded": bare}
        out["standing"] = "grounded" if not bare else f"on credit: the observables of {bare} are declared, not grounded"
        return out
    except Refused as e:
        return {"text": whole, "verdict": "REFUSED", "note": str(e)}
