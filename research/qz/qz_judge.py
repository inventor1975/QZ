# -*- coding: utf-8 -*-
"""qz_judge - the QZ judge: one document in, three layers out (2026-11-27, the curator: "Да, собирай"). With AI.

A ZFL document whose rows may name their question:  "observable": "ZI"  (a Pauli string, one letter per qubit, an
optional sign; the atom says "this observable shows +1"). The ZTL judge is run as it is (zfl.run, the kernel
untouched); the exact lattice of the declared questions is built beside it; and the report says, layer by layer,
what holds and on what ground:

  strict       the kernel's EARNED / REFUTED. Holds in every lattice with an order-reversing negation (QZ3.lean).
  stable       the kernel's "... IF STABLE". Holds where what the claim's own settled atoms say SPLITS along the claim's
               dirty atoms (QZ4.lean, stable_sound_under); the condition is computed here on exact subspaces, and
               where it fails the stable verdict is withdrawn.
  lattice      what quantum logic itself says of the claim given everything the document settles: true (the knowledge
               lies inside the claim's subspace), false (inside its complement), or undetermined. This is what the
               lattice adds to the judge - GIVEN the declared observables: a wrong declaration gives a wrong lattice.
  probability  exact (Born) when the document settles one state; else a range from the rows' degrees - the kernel's
               range inside one context, the order-only range across contexts (QZ5.lean: never wrong; wide).

THE DATA AGAINST THE STATE (2026-11-29). A row that carries data - a `degree`, or `counts` turned into one - says in which
interval the probability of its question lies. Where what the document settles fixes that probability exactly (one state;
a knowledge inside the question or its complement; a wider knowledge on which it is still one number) and the interval
EXCLUDES it, the claim is not judged: a declared degree that cannot hold makes the document INCONSISTENT; counts hold at
their confidence only, so there the verdict is `CONFLICT AT 0.99` (the preparation, a declared observable or the counts
are wrong - the judge cannot say which). The rows are named in `conflict`. Not compared: documents with moments (`at`) -
except by `history_counts` (counts on claims about a record, below).

EVOLUTION BETWEEN MOMENTS (2026-12-17). Rows with `at` are questions asked one after another; what happens BETWEEN them
is written as `evolution`: [{"after": 1, "unitary": "1/2r2 1/2r2; 1/2r2 -1/2r2", "ground": "the-splitter"}] - after
moment 1 the state went through that unitary (rows separated by ';', the numbers of `subspace`). The judge reads every
question asked LATER than a step pulled back through it (U†S), last step first; a question asked AT the moment `after`
is asked before the step. The report names what was pulled back (`history.evolution`). U†U = 1 is checked exactly: an
absorber or a loss is one more level of the space and a unitary on it, not a non-unitary step. A step with no `ground`
puts the verdict on credit. The certificate is qz_ecert (rational steps; not beside a mixture). Not yet: many qubits
(the stabilizer path), a step that is not unitary (a channel).

A MIXED STATE (2026-12-17) is written as an ensemble: `state`: {"mixture": [{"weight": "1/2", "vector": "1 0"},
{"weight": "1/2", "vector": "0 1"}], "ground": "the-source"}. The judge reads the document once per component and puts
the answers together: the lattice verdict is the verdict on the SUPPORT of the state (independent of the weights and
of the way the state is written as a mixture), the probability is the weighted sum. Refused: weights not positive or
not summing to 1; a mixture beside settled questions, degrees, counts, runs, a functional or counted record claims
(not read yet). The certificate is qz_mcert. Not yet: a state given as a matrix, a part of a larger system (the partial
trace).

THE DECLARATION IS A GROUND TOO (the curator, 2026-11-27: "важно грунт иметь верным"). "This row's question is the
observable ZI" is a claim about the apparatus. A row may name its witness:  "observable_ground": "calibration-7"
(one word, as any ground). Whatever the report takes from the lattice - the lattice verdict, a stable verdict kept or
withdrawn, a probability - rests on the declarations of the rows it used; if one of them has no ground the report
says `standing: on credit` and names the rows. The kernel's strict verdict does not use the declarations and is
never lowered by them. A declaration cannot whitewash: no field turns "on credit" into "grounded" except the witness.

The claim is read in the lattice by the kernel's own definitions (QZ3.qe): -> as ~p | q, xor (written `^` or `⊕`; the word is not the kernel's syntax) as (p & ~q) | (~p & q),
<-> as (p & q) | (~p & ~q). AN IMPLICATION ACROSS CONTEXTS: ~p | q has no modus ponens where p and q cannot be asked
together (it can be the whole space while the state is in p and not in q). Where that matters - the Sasaki hook
~p | (p & q), which keeps modus ponens, gives another subspace for this claim - the report carries
`lattice.sasaki` (its verdict and probability) and `lattice.warning`; the verdict line stays the kernel's reading.
(<-> needs no second reading: measured on 4000 random pairs of subspaces, (p & q) | (~p & ~q) IS the Sasaki
biconditional.) Complex amplitudes (Y) are handled exactly: C^n is carried as R^2n.
A question need not be a Pauli string. A row may instead give the SUBSPACE in which its statement is true:
    "subspace": "3 0 4 0; 0 3 0 4"       vectors separated by ';', components by spaces, exact (integers or p/q);
                                          a complex component is written re:im, e.g. 1:1 for 1 + i
                                          the square root of 2 is written r2: r2, -1+r2, 1/2+1/4r2 (exact, Q(sqrt 2));
                                          that covers directions at multiples of pi/8 (tan(pi/8) = -1+r2)
                                          the square roots of 3 and 6 are r3 and r6: 2-r3, 1/4r2+1/4r6 (exact,
                                          Q(sqrt 2, sqrt 3)); directions at multiples of pi/12 (tan(pi/12) = 2-r3)
in the basis the document uses throughout; the dimension is the length of the vectors, any number up to MAX_DIM (a
three-level system is dimension 3). Pauli rows and subspace rows may be mixed when the dimensions agree (n qubits
are dimension 2^n, in the order |0..0>, |0..01>, ...). The witness field is the same `observable_ground`.
ORDINARY STATEMENTS MIX IN. An atom that names no question is taken as an ordinary (classical) statement: it can be
asked together with anything. A settled one is put into the claim as true or false; a dirty one is tried both ways,
and the lattice says "true" only if the claim is true both ways ("false" likewise). So one claim may join "the
invoice is paid" with "the qubit is up along Z". A claim with NO atom that names a question gets the kernel's verdict
only - there the QZ judge IS the ZTL judge (measured on the kernel's own test documents: conservative_probe.py).
At most MAX_PLAIN dirty ordinary atoms in one claim. A document whose questions do not
describe one system (different dimensions, more than MAX_DIM, a malformed vector) is REFUSED, by form.
TIME (2026-11-29). A row may say WHEN its question is asked:  "at": 1, "at": 2. Such rows are measurements made one
after another; a claim about them is read as a claim about the RECORD of their outcomes, the state updated after each
(histories.py: `qz.history`, the verdict TRUE / FALSE IN EVERY RECORD or its exact probability given what is recorded).
Rows without a moment are then the preparation. In a functional, a product of questions asked at different moments
is the correlation of their recorded outcomes (functional.py) - a Leggett-Garg inequality is written that way.
AN INEQUALITY BETWEEN AVERAGES (2026-11-28). A document may carry, beside its claim, a field
    "functional": "a + b - 1/2 a*b"      (names of rows; each stands for the ±1 observable of its question)
and the report then has `qz.functional`: the classical range over all assignments of definite values, the quantum
value on the states the document allows, and which side of the classical bounds it lies on - see functional.py.
MORE THAN FOUR QUBITS (2026-11-28). When every question is a Pauli string and the system is wider than MAX_DIM, the
layers are computed on the strings themselves (stabilizer.py - the stabilizer formalism, polynomial in the number of
qubits; `lattice.method` says so). There the claim's questions must commute with one another (their common
eigenspaces carry the claim); a claim that joins non-commuting questions on more than four qubits is REFUSED.

    python3 research/qz/test_qz_judge.py
"""
import sys, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import zfl
from ztljudge import formalize
from subspace import Space, R2, R23, number
import stabilizer, functional, histories, stats
import re
from born_probe import born
from qz_guard import atoms, interval_of, order_range, pauli

MAX_PLAIN = 10
MAX_DIM = 16                                       # the DENSE path: four qubits; exact arithmetic, the cost grows fast
FORCE_STABILIZER = False                           # TEST-ONLY: the stabilizer path on small systems too (the census)
P1 = {"I": [[1, 0], [0, 1]], "X": [[0, 1], [1, 0]], "Z": [[1, 0], [0, -1]], "Y": [[0, -1j], [1j, 0]]}

def matrix(obs):
    """the Pauli string as a real 2N x 2N matrix (a + ib -> [[a, -b], [b, a]]), with its sign"""
    sign = -1 if obs.strip().startswith("-") else 1
    m = [[1]]
    for ch in pauli(obs):
        p = P1[ch]; n = len(m)
        m = [[m[i // 2][j // 2] * p[i % 2][j % 2] for j in range(2 * n)] for i in range(2 * n)]
    n = len(m)
    re = [[int((sign * m[i][j]).real) for j in range(n)] for i in range(n)]
    im = [[int((sign * m[i][j]).imag) for j in range(n)] for i in range(n)]
    return [re[i] + [-x for x in im[i]] for i in range(n)] + [im[i] + re[i] for i in range(n)]

def vectors(text):
    """ "3 0 4 0; 0 3 0 4" -> a list of complex vectors as (re, im) lists of Fractions"""
    out = []
    for part in text.split(";"):
        comps = part.replace(",", " ").split()
        if not comps: continue
        re_, im_ = [], []
        for c in comps:
            a, _, b = c.partition(":")
            num = number                         # a rational; with r2: Q(sqrt 2); with r3 or r6: Q(sqrt 2, sqrt 3)
            try: re_.append(num(a)); im_.append(num(b) if b else Fr(0))
            except ZeroDivisionError: raise ValueError(f"'{c}': a fraction with a zero denominator")
            except ValueError:                   # Python's own "Invalid literal for Fraction" told a reader nothing
                raise ValueError(f"'{c}': not a number this judge reads - a rational (3, -1/2), with the roots r2, r3, r6 "
                                 f"(1/2r2, -1+r2); an imaginary part after a colon (1:1). Other roots (r5, ...) are not supported")
        out.append((re_, im_))
    if not out: raise ValueError("an empty subspace: give at least one vector")
    if len({len(v[0]) for v in out}) != 1: raise ValueError("vectors of different lengths in one subspace")
    return out

class Lattice:
    def __init__(self, questions, also=()):
        """questions: name -> ("pauli", string) or ("subspace", text); also: other texts whose numbers live in the same
        field (the unitaries of `evolution`)"""
        dims = set()
        for kind, spec in questions.values():
            dims.add(2 ** len(pauli(spec)) if kind == "pauli" else len(vectors(spec)[0][0]))
        if len(dims) != 1: raise ValueError(f"questions of different dimensions: {sorted(dims)}")
        self.dim = dims.pop()
        if self.dim > MAX_DIM: raise ValueError(f"dimension {self.dim}: at most {MAX_DIM}")
        # the field: the rationals, or Q(sqrt 2) as soon as one question is written with r2 (exact either way)
        # the field: the rationals; Q(sqrt 2) as soon as one question is written with r2; Q(sqrt 2, sqrt 3) with r3 or
        # r6 (exact every way)
        subs = [spec for kind, spec in questions.values() if kind == "subspace"] + list(also)
        self.root3 = any("r3" in x or "r6" in x for x in subs); self.root2 = any("r2" in x for x in subs)
        n = 2 * self.dim; self.S = Space(n, R23.of if self.root3 else R2.of if self.root2 else Fr)
        eye = [[int(i == j) for j in range(n)] for i in range(n)]
        self.atom = {}
        for a, (kind, spec) in questions.items():
            if kind == "pauli":
                self.atom[a] = self.S.null([[x - e for x, e in zip(r, er)] for r, er in zip(matrix(spec), eye)])
            else:                                 # C^n as R^2n: v = a + ib is (a, b), and i v is (-b, a)
                rows = []
                for re_, im_ in vectors(spec):
                    rows.append(list(re_) + list(im_)); rows.append([-x for x in im_] + list(re_))
                if not any(x != 0 for r_ in rows for x in r_):
                    raise ValueError(f"row {a!r}: its subspace is {{0}} - only the zero vector is written; no state answers yes to it")
                self.atom[a] = self.S.rref(rows)
    def value(self, phi, hook=False):
        """hook: read p -> q as the Sasaki hook ~p | (p & q) instead of the kernel's ~p | q (see _run_once)"""
        S = self.S
        if phi is True: return S.full
        if phi is False: return ()
        if isinstance(phi, str): return self.atom[phi]
        op = phi[0]
        if op == "not": return S.comp(self.value(phi[1], hook))
        x, y = self.value(phi[1], hook), self.value(phi[2], hook)
        if op == "and": return S.meet(x, y)
        if op == "or": return S.join(x, y)
        if op == "imp": return S.join(S.comp(x), S.meet(x, y) if hook else y)
        if op == "xor": return S.join(S.meet(x, S.comp(y)), S.meet(S.comp(x), y))
        if op == "xnor": return S.join(S.meet(x, y), S.meet(S.comp(x), S.comp(y)))
        if op == "nand": return S.comp(S.meet(x, y))
        if op == "nor": return S.comp(S.join(x, y))
        raise ValueError(f"no lattice reading for {op!r}")
    def settled(self, rows, names):
        """what the settled rows among `names` say together: the meet of their literals"""
        S = self.S; s = S.full
        for a in names:
            st = rows[a].get("status")
            if a in self.atom and st in ("verified", "refuted"):
                s = S.meet(s, self.atom[a] if st == "verified" else S.comp(self.atom[a]))
        return s
    def splits(self, s, xs):
        xs = list(xs)
        if len(xs) <= 4: return any(self.S.splits(s, list(p)) for p in itertools.permutations(xs))
        return self.S.splits(s, xs)

STABLE_CAP = 22        # dirty atoms of a claim read by the stable-only route: one truth table of 2^22 bits
MUTANT_STABLE = False  # TEST-ONLY sabotage: the route reads xor as or


def stable_only(doc, r):
    """THE ROUTE AROUND THE KERNEL'S CAP, FOR THE STABLE READING ONLY (2026-11-28, calibration K5).
    The kernel refuses a formula in which more than 10 atoms occur more than once (E_TOOBIG): its exact guarantee
    branches on each of them. Every Kochen-Specker set is over that (the smallest has 18 rays), so none reached the
    lattice layers. The STABLE reading - every atom has one value wherever it occurs - needs no branching: it is the
    claim as an ordinary Boolean function of its dirty atoms, here computed whole as one truth table.
    Taken only for a PLAIN document: the kernel's only objection is that cap, every atom of the claim has a row,
    every row is verified / refuted / unverified with nothing else on it that the kernel reads (no degree, no
    defined row, no expiry), and at most STABLE_CAP dirty atoms. -> a report in the kernel's shape that says which
    reading was computed, or None (the refusal stands).
    What the label means here: "EARNED IF STABLE" = true under every one-value-per-atom assignment. The kernel's own
    verdict could be STRONGER (plain EARNED) - that was not computed - never weaker. "UNSETTLED" = true under some
    assignments and false under others: where the kernel would say OPEN or ON CREDIT (the route does not tell which).
    test_qz_judge.py compares this reading with the kernel's on documents under the cap (MEASURED 2026-11-28: 1500
    random plain documents, six dispositions of the kernel, 0 different; sabotaged, 175 differ)."""
    errs = [i for i in r.get("issues") or [] if i.get("level") == "error"]
    if not errs or any(i.get("code") != "E_TOOBIG" or "occur more than once" not in (i.get("hint") or "") for i in errs):
        return None
    rows = doc.get("rows") or []
    if not all(isinstance(x, dict) and isinstance(x.get("name"), str) for x in rows): return None
    by = {x["name"]: x for x in rows}
    if len(by) != len(rows): return None
    allowed = {"name", "means", "status", "ground", "observable", "subspace", "observable_ground"}
    for x in rows:
        if x.get("status") not in ("verified", "refuted", "unverified"): return None
        if any((str(v).strip() if v is not None else "") for k, v in x.items() if k not in allowed): return None
    try:
        phi = formalize(doc.get("claim") or ""); names = sorted(atoms(phi))
    except Exception: return None
    if not all(isinstance(a, str) and a in by for a in names): return None
    dirty = [a for a in names if by[a]["status"] == "unverified"]
    if len(dirty) > STABLE_CAP: return None
    N = 1 << len(dirty); full = (1 << N) - 1; col = {}
    for i, a in enumerate(dirty):                         # the truth table's column of atom i: bit k set iff bit i of k
        m = ((1 << (1 << i)) - 1) << (1 << i); size = 1 << (i + 1)
        while size < N: m |= m << size; size <<= 1
        col[a] = m
    def tt(f):
        if isinstance(f, str): return col[f] if f in col else (full if by[f]["status"] == "verified" else 0)
        op = f[0]
        if op == "not": return full ^ tt(f[1])
        a, b = tt(f[1]), tt(f[2])
        if op == "and": return a & b
        if op == "or": return a | b
        if op == "imp": return (full ^ a) | b
        if op == "xor": return (a | b) if MUTANT_STABLE else a ^ b
        if op == "xnor": return full ^ a ^ b
        if op == "nand": return full ^ (a & b)
        if op == "nor": return full ^ (a | b)
        raise ValueError(op)
    try: v = tt(phi)
    except ValueError: return None
    disp = "EARNED IF STABLE" if v == full else "REFUTED IF STABLE" if v == 0 else "UNSETTLED"
    said = (f"the STABLE reading only: {errs[0]['hint'].split(':')[0]} - over the kernel's cap; the exact guarantee was "
            f"not computed (the kernel's own verdict could be stronger, not weaker)")
    return {"ok": True, "issues": [dict(i, level="warn") for i in r.get("issues") or []],
            "report": {"judge": {"disposition": disp, "reading": "stable only"}, "kernel_refused": errs, "stable_only": said}}


MUTANT_EVOLUTION_ORDER = False    # TEST-ONLY sabotage: a question is pulled back through the steps in the wrong order
MUTANT_EVOLUTION_TRANSPOSE = False   # TEST-ONLY sabotage: pulled back with conj(U) in place of U† (invisible on symmetric U)
MAX_STEPS = 8

def _evolution(doc, rows):
    """EVOLUTION BETWEEN MOMENTS (2026-12-17; the shape agreed with Logic2). `evolution`: [{"after": a moment, "unitary":
    "row; row; ..." in the numbers of `subspace`, "ground": the witness}] - after that moment the state went through U.
    Nothing new is computed: a question asked LATER than the step, with subspace S, is read as U†S (the Heisenberg
    picture; the image of a subspace under a unitary is a subspace, exactly), and the record layer goes on as before.
    With the steps U1 (after a) and U2 (after b > a) a question asked after both is read as U1†U2†S: the whole evolution
    is U2·U1, and it is undone last step first. A question asked AT the moment `after` is asked before the step.
    Checked by form: U†U = I exactly (an absorber is not a non-unitary step: it is one more level of the declared space
    and a unitary on it), the size, one step per moment. A step with no ground is on credit, as an observable is.
    -> None (no evolution) or (a lattice maker, the report); raises ValueError (the note of a refusal)."""
    ev = doc.get("evolution")
    if ev is None: return None
    if not isinstance(ev, list) or not ev or len(ev) > MAX_STEPS or not all(isinstance(x, dict) for x in ev):
        raise ValueError(f"`evolution`: a list of 1 to {MAX_STEPS} steps {{\"after\": a moment, \"unitary\": \"row; row\", \"ground\": the witness}}")
    steps = []
    for i, x in enumerate(ev, 1):
        try: t = functional.when({"at": x.get("after")})
        except functional.Refused: t = None
        if t is None: raise ValueError(f"`evolution`, step {i}: `after` is not a moment (write a number: 1, 2, 3/2)")
        u = x.get("unitary")
        if not isinstance(u, str) or not u.strip(): raise ValueError(f"`evolution`, step {i}: no `unitary` (rows separated by ';')")
        try: m = vectors(u)
        except ValueError as e: raise ValueError(f"`evolution`, step {i}: {e}")
        if len(m) != len(m[0][0]): raise ValueError(f"`evolution`, step {i}: the unitary has {len(m)} row(s) of {len(m[0][0])} numbers: not square")
        steps.append((t, u, m, str(x.get("ground") or "").strip()))
    if len({t for t, _, _, _ in steps}) != len(steps):
        raise ValueError("`evolution`: two steps after the same moment - their order is not said; write them as one unitary or give them different moments")
    steps.sort(key=lambda z: z[0])
    timed = {a: functional.when(x) for a, x in rows.items()}
    if not any(t is not None for t in timed.values()):
        raise ValueError("`evolution` is declared and no row has a moment (`at`): there is no question asked after a step")
    def make(questions):
        L = Lattice(questions, also=[u for _, u, _, _ in steps]); S = L.S; n = L.dim; num = S.num
        mats = []
        for i, (t, u, m, _) in enumerate(steps, 1):
            if len(m) != n: raise ValueError(f"`evolution`, step {i}: a unitary of size {len(m)} in a space of dimension {n}")
            re_ = [[num(x) for x in r[0]] for r in m]; im_ = [[num(x) for x in r[1]] for r in m]
            for a in range(n):                                   # U†U = I, exactly: sum_k conj(U[k][a]) * U[k][b]
                for b in range(n):
                    rr = sum((re_[k][a] * re_[k][b] + im_[k][a] * im_[k][b] for k in range(n)), num(0))
                    ii = sum((re_[k][a] * im_[k][b] - im_[k][a] * re_[k][b] for k in range(n)), num(0))
                    if rr != num(int(a == b)) or ii != num(0):
                        raise ValueError(f"`evolution`, step {i}: the matrix is not unitary (U†U differs from 1 at row {a + 1}, column {b + 1}). "
                                         f"An absorber or a loss is not a non-unitary step: declare one more level and a unitary on it")
            mats.append((t, re_, im_))
        def back(v, re_, im_):                                   # U†v: w[a] = sum_k conj(U[k][a]) * v[k]
            vr, vi = v[:n], v[n:]
            if MUTANT_EVOLUTION_TRANSPOSE: re_ = [list(c) for c in zip(*re_)]; im_ = [list(c) for c in zip(*im_)]
            wr = [sum((re_[k][a] * vr[k] + im_[k][a] * vi[k] for k in range(n)), num(0)) for a in range(n)]
            wi = [sum((re_[k][a] * vi[k] - im_[k][a] * vr[k] for k in range(n)), num(0)) for a in range(n)]
            return wr + wi
        for a in list(L.atom):
            t = timed.get(a)
            if t is None: continue
            through = [z for z in mats if z[0] < t]              # asked AT the moment `after`: before the step
            for _, re_, im_ in (through if MUTANT_EVOLUTION_ORDER else reversed(through)):   # the last step is undone first
                L.atom[a] = S.rref([back(list(v), re_, im_) for v in L.atom[a]])
        return L
    bare = [str(t) for t, _, _, g in steps if not g]
    info = {"steps": [{"after": str(t), "ground": g or None} for t, _, _, g in steps],
            "pulled_back": {a: [str(z[0]) for z in steps if z[0] < t] for a, t in sorted(timed.items())
                            if t is not None and any(z[0] < t for z in steps)},
            "not_grounded": bare,
            "reading": "a question asked later than a step is read pulled back through it (U†S): the record is judged on "
                       "these subspaces, not on the ones written in the rows"}
    return make, info

MUTANT_HISTORY_NO_UNION = False   # TEST-ONLY sabotage: every counted record claim gets the whole confidence to itself


def _history_counts(doc):
    """COUNTS ON CLAIMS ABOUT A RECORD (2026-12-17; Logik2's entry of 12-02: survey order effects - "yes to A, then no
    to B" was counted in n interviews, and the judge compared nothing: counts lived on rows of ONE moment only).
    "history_counts": [{"claim": "a & ~b", "counts": "20/447", "ground": a witness}, ...] - each claim is a statement
    about the record of the document's measurements; it was seen to hold k times in n runs of that sequence.
    Each claim is judged by the WHOLE judge as the document's claim would be (nothing is recomputed here), and its
    sequential probability - exact in one state, an enclosure on a wider knowledge - is set against the interval of
    the counts (Hoeffding, rounded outward; the claims hold together at the confidence - the union bound).
    -> {"confidence", "claims": [...], "verdict": "CONFLICT AT c" | "AGREES AT c" | "NOT COMPARED", ...}. The
    document's own verdict is not touched: this is a layer beside it."""
    hc = doc.get("history_counts")
    try:
        if not isinstance(hc, list) or not hc or len(hc) > 32: raise ValueError("`history_counts` is a list of 1 to 32 counted claims")
        conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip(); delta = stats.confidence(conf)
        base = {k: v for k, v in doc.items() if k not in ("history_counts", "functional", "data", "entanglement")}
        share = delta if MUTANT_HISTORY_NO_UNION else delta / len(hc)
        out, bad, seen, bare = [], [], 0, []
        for i, e in enumerate(hc):
            if not isinstance(e, dict) or not isinstance(e.get("claim"), str) or not e["claim"].strip():
                raise ValueError(f"history_counts[{i}]: a counted claim is {{'claim': 'a & ~b', 'counts': 'k/n'}}")
            m_ = re.fullmatch(r"(\d+)\s*/\s*(\d+)", str(e.get("counts") if e.get("counts") is not None else "").strip())
            if not m_ or int(m_.group(2)) == 0 or int(m_.group(1)) > int(m_.group(2)):
                raise ValueError(f"history_counts[{i}]: counts {e.get('counts')!r} are not 'k/n' with 0 <= k <= n and n > 0")
            k_, n_ = int(m_.group(1)), int(m_.group(2)); lo, hi = stats.interval(k_, n_, share)
            S9 = 10 ** 9; d9 = lambda v: f"{v // S9}.{v % S9:09d}"
            ent = {"claim": e["claim"].strip(), "counts": f"{k_}/{n_}", "interval": [d9((lo * S9).__floor__()), d9((hi * S9).__ceil__())]}
            if not str(e.get("ground") or "").strip(): bare.append(i)
            r = _run_once(dict(base, claim=e["claim"]))
            qq = (r.get("report") or {}).get("qz") if r.get("ok") else None
            if not isinstance(qq, dict):
                raise ValueError(f"history_counts[{i}]: the claim {e['claim']!r} is refused by the judge: "
                                 + "; ".join(str(x.get("hint") or x) for x in (r.get("issues") or [])[:2]))
            if "history" not in qq:
                raise ValueError(f"history_counts[{i}]: {e['claim']!r} is not a claim about a record (no measurement with a moment in it): "
                                 "counts of one moment are written on the row")
            pr = qq.get("probability") or {}
            if pr.get("exact") is not None:
                p = number(pr["exact"]); ent["exact"] = pr["exact"]
                if isinstance(p, Fr): apart = p < lo or p > hi
                else:
                    apart = False
                    for digits in (12, 30, 60):
                        p_lo, p_hi = p.approx(digits)
                        if p_hi < lo or p_lo > hi: apart = True
                        if apart or (lo <= p_lo and p_hi <= hi): break
                ent["inside"] = not apart; seen += 1
            elif pr.get("within") is not None:
                w_lo, w_hi = Fr(pr["within"][0]), Fr(pr["within"][1]); ent["within"] = pr["within"]
                apart = w_hi < lo or w_lo > hi                       # no state of the knowledge gives a value in the interval
                ent["inside"] = None if not apart else False; seen += 1
                if not apart: ent["says"] = "the two ranges meet: some state of the knowledge agrees with the counts - nothing is contradicted, nothing confirmed"
            else:
                ent["not_compared"] = str(qq.get("verdict")); apart = False
            if apart: bad.append(ent["claim"])
            out.append(ent)
        res = {"confidence": conf, "claims": out,
               "rule": f"Hoeffding's bound, rounded outward; the {len(hc)} interval(s) hold together at this confidence (union bound)",
               "assumes": "the runs are independent and alike, each a run of the whole sequence as the document writes it",
               "standing": "documented" if not bare else f"on credit: the counted claims {bare} name no ground (the survey, the log)"}
        if bad:
            res["verdict"] = f"CONFLICT AT {conf}"
            res["note"] = ("the counts exclude the sequential probability of " + ", ".join(repr(c) for c in bad) + ": the preparation, a declared "
                           "question, the order of the measurements, the reading of a question as a projection, or the counts are wrong - "
                           "the judge cannot say which")
        elif seen and all(c.get("inside") is True for c in out): res["verdict"] = f"AGREES AT {conf}"
        elif seen: res["verdict"] = f"NOT CONTRADICTED AT {conf}"
        else: res["verdict"] = "NOT COMPARED: no counted claim has a sequential probability in this document"
        return res
    except ValueError as e:
        return {"verdict": "REFUSED", "note": str(e)}


def _counts_door(doc):
    """COUNTS -> DEGREES (2026-11-29, queue item S; the curator: "нет точного, делаем вероятностный").
    A row may carry what was counted:  "counts": "16812/20000"  - the statement was seen to hold k times in n runs. No
    exact value is earned from that, an INTERVAL is: with the document's `confidence` (0.99 if none is written) the
    true frequency lies within ±ε of k/n (stats.py: Hoeffding, rounded outward; with several counted rows the
    intervals hold TOGETHER at that confidence - the union bound). The interval becomes the row's `degree`, and from
    there the kernel's own calculus of degrees judges the claim against `need` (zdegree) - nothing new is trusted.
    -> (the document with the degrees written in, what was done) or (doc, None) when no row carries counts."""
    rows = doc.get("rows")
    counted = [x for x in rows or [] if isinstance(x, dict) and str(x.get("counts") if x.get("counts") is not None else "").strip()] if isinstance(rows, list) else []
    if not counted: return doc, None
    conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip(); delta = stats.confidence(conf)
    info, out_rows = {}, []
    for x in rows:
        c = str(x.get("counts") if isinstance(x, dict) and x.get("counts") is not None else "").strip()
        if not c: out_rows.append(x); continue
        if str(x.get("degree") or "").strip(): raise ValueError(f"row {x.get('name')!r}: both counts and a degree - two sources for one number")
        m_ = re.fullmatch(r"(\d+)\s*/\s*(\d+)", c)
        if not m_ or int(m_.group(2)) == 0 or int(m_.group(1)) > int(m_.group(2)):
            raise ValueError(f"row {x.get('name')!r}: counts {c!r} are not 'k/n' with 0 <= k <= n and n > 0")
        k_, n_ = int(m_.group(1)), int(m_.group(2)); lo, hi = stats.interval(k_, n_, delta / len(counted))
        S9 = 10 ** 9; dn, up = (lo * S9).__floor__(), (hi * S9).__ceil__()
        d9 = lambda v: f"{v // S9}.{v % S9:09d}"
        out_rows.append(dict(x, degree=f"[{d9(dn)},{d9(up)}]"))
        info[x.get("name")] = {"counts": f"{k_}/{n_}", "frequency": str(Fr(k_, n_)), "interval": [d9(dn), d9(up)]}
    return dict(doc, rows=out_rows), {
        "confidence": conf, "rows": info,
        "rule": f"Hoeffding's bound, rounded outward; the {len(counted)} interval(s) hold together at this confidence (union bound)",
        "assumes": "the runs are independent and alike - an assumption about the apparatus",
        "exact": "no exact value is earned from counts: n runs give the frequency within ±ε at this confidence, never as a point"}


QZ_CELLS = ("observable", "subspace", "observable_ground", "counts", "record")    # the row fields that are this judge's own


def _form(doc):
    """THE FORM OF THE QUANTUM FIELDS, before anything is computed (2026-11-29, Logic2's probes). First round:
    `"observable": 3` ended in Python's AttributeError instead of a refusal; `"observable_ground": "cal 7"` passed and
    made the standing "grounded", while the kernel refuses a ground with a space. Second round (fuzzing): a row's
    `name` given as a list crashed the counts' door, which runs before the kernel reads the form.
    THE RULE IS THE KERNEL'S OWN (zfl.coerce): a number in a cell is text written without quotes and is read as text;
    null and false are an empty cell; `true`, a list or an object are not text. Here that is checked for this judge's
    own cells; the kernel's cells are the kernel's to refuse (E_FORM_TYPE) - `_run_once` then hands every layer rows
    whose cells are text. -> None or the issue."""
    if doc.get("rows") is not None and not isinstance(doc.get("rows"), list):
        return {"level": "error", "code": "E_QZ_FORM", "where": "rows",
                "hint": f"`rows` is a list of rows; here it is {type(doc.get('rows')).__name__}"}
    for n_, x in enumerate(doc.get("rows") or []):
        if not isinstance(x, dict): continue
        who = repr(x.get("name")) if isinstance(x.get("name"), str) else f"number {n_ + 1}"
        for k in QZ_CELLS:
            v = x.get(k)
            if v is True or isinstance(v, (list, tuple, dict)):
                return {"level": "error", "code": "E_QZ_FORM", "where": f"rows / {who} / {k}",
                        "hint": f"`{k}` is written as text; here it is {type(v).__name__}: {v!r}"}
        g = x.get("observable_ground")
        if g not in (None, False) and len(str(g).split()) > 1:
            return {"level": "error", "code": "E_QZ_FORM", "where": f"rows / {who} / observable_ground",
                    "hint": f"a ground is one word (no spaces), as the kernel asks of every ground: {g!r}"}
    return None


def _door(doc):
    """THE ONE DOOR OF THIS JUDGE: the form of its own cells, then CELLS ARE TEXT, by the kernel's own rule (zfl.coerce).
    Every layer - the lattice, the records, the functional, the plan of checks - reads `.strip()` on the cells of the
    rows; a document written by a model has numbers without quotes ("degree": 0.9, "at": 1). Only the rows are taken
    through the kernel's door here: the document's own fields (functional, confidence, data) stay as they are.
    (2026-11-29: the first version did this inside `_run_once` only, and the functional layer, which reads the rows of
    the document as given, raised on a number in a cell - found by the fuzzing within the hour.) -> (document, refusal)"""
    if not isinstance(doc, dict): return doc, None
    bad_form = _form(doc)
    if bad_form: return doc, {"ok": False, "issues": [bad_form]}
    if isinstance(doc.get("rows"), list):
        cells = zfl.coerce({"rows": doc["rows"]})
        if cells.get("_type_errors"):                                  # `true` in a text cell: the kernel's refusal, said here
            w_, h_ = cells["_type_errors"][0]
            return doc, {"ok": False, "issues": [{"level": "error", "code": "E_FORM_TYPE", "where": w_, "hint": h_}]}
        doc = dict(doc, rows=cells["rows"])
    return doc, None


def _run_once(doc):
    doc, refusal = _door(doc)
    if refusal: return refusal
    try: doc, stat = _counts_door(doc)
    except ValueError as e:
        return {"ok": False, "issues": [{"level": "error", "code": "E_QZ_COUNTS", "where": "rows / counts", "hint": str(e)}]}
    r = _layers(doc)
    q = (r.get("report") or {}).get("qz") if r.get("ok") and isinstance(r.get("report"), dict) else None
    if stat and isinstance(q, dict):
        rep = r["report"]; need = str(doc.get("need") if doc.get("need") is not None else "").strip()
        rng = (q.get("probability") or {}).get("range") or (rep.get("degree") or {}).get("interval")
        st = dict(stat, range=rng, need=need or None); q["statistics"] = st
        by = {x.get("name"): x for x in doc.get("rows") or [] if isinstance(x, dict)}
        try: names_ = set(atoms(formalize(doc.get("claim") or "")))
        except Exception: names_ = set()
        mine = [a for a in stat["rows"] if a in names_]
        if mine and need and rng and q.get("verdict") not in ("EARNED", "REFUTED", "INCONSISTENT", "REFUSED") and not q.get("conflict"):
            lo, hi, nd = Fr(rng[0]), Fr(rng[1]), Fr(need)
            told = [a for a in mine if by[a].get("status") != "verified" or not str(by[a].get("ground") or "").strip()]
            at = f" AT {stat['confidence']}"
            st["verdict"] = ("REFUTED" + at if hi < nd else "OPEN" + at if lo < nd else ("ON CREDIT" if told else "EARNED") + at)
            if told and lo >= nd: st["on_credit"] = f"the counts of {told} are told, not documented (a verified row with its ground - the job, the log)"
            q["verdict"] = st["verdict"]
            q["note"] = ((q.get("note") + "; ") if q.get("note") else "") + (
                f"the claim rests on counts: its degree lies in [{rng[0]}, {rng[1]}] at confidence {stat['confidence']}, against the need {need}")
    return r


def _data_conflict(doc, rows, obs, exact_of):
    """THE DATA AGAINST THE STATE (2026-11-29, found by Logic2's probe: with z settled, a row x carrying `degree 0.9` or
    `counts 100/100` was answered "OPEN (probability 1/2)" - the exact Born value and the data's range side by side, the
    range EXCLUDING the value, and not a word about it). A row that carries data (a degree, or counts turned into one)
    says in which interval the probability of its question lies; where what the document settles fixes that probability
    EXACTLY - one state, or a knowledge that lies inside the question or inside its complement - the two are compared.
    exact_of(a) -> the exact probability of row a's question on the knowledge, or None when it is not one number there.
    -> None, or (verdict, note, the list of conflicts). A declared degree that cannot hold is an INCONSISTENT document;
    counts hold only at their confidence, so there it is a CONFLICT AT that confidence - the preparation, a declared
    observable or the counts are wrong, and the judge cannot say which."""
    found = []
    settled = sorted(a for a, x in rows.items() if a in obs and x.get("status") in ("verified", "refuted"))
    conf = str(doc.get("confidence") if doc.get("confidence") is not None else "0.99").strip()
    for a in sorted(obs):
        x = rows[a]
        if not str(x.get("degree") or "").strip(): continue
        try: lo, hi = interval_of(x)
        except Exception: continue                                  # a malformed degree: the kernel has already said so
        p = exact_of(a)
        if p is None: continue
        if isinstance(p, Fr): out_ = p < lo or p > hi
        else:                                                         # a number with roots: by exact enclosures, never by a float
            out_ = False
            for digits in (12, 30, 60):
                p_lo, p_hi = p.approx(digits)
                if p_hi < lo or p_lo > hi: out_ = True
                if out_ or (lo <= p_lo and p_hi <= hi): break
        if out_:
            counted = str(x.get("counts") if x.get("counts") is not None else "").strip()
            found.append({"row": a, "kind": "counts" if counted else "degree", "data": [str(lo), str(hi)],
                          **({"counts": counted, "confidence": conf} if counted else {}), "born": str(p), "settled_rows": settled})
    if not found: return None
    say = []
    for f in found:
        if f["kind"] == "counts":
            say.append(f"the counts of row {f['row']!r} ({f['counts']}: its frequency lies in [{f['data'][0]}, {f['data'][1]}] at "
                       f"confidence {f['confidence']}) against the exact probability {f['born']}")
        else:
            say.append(f"the degree of row {f['row']!r} ([{f['data'][0]}, {f['data'][1]}]) against the exact probability {f['born']}")
    hard = any(f["kind"] == "degree" for f in found)
    # A ROUNDED MEASURED POINT (Logic2, 2026-11-29: degree 0.971 against the exact 1/2 + 1/3·r2 = 0.97140… is refused - by
    # the letter rightly, a point is an exact number - while a reader from hardware nearly always writes a rounded
    # point). The verdict stays; the note says how far the point is and how a measured value is written.
    near = []
    for f in found:
        if f["kind"] != "degree" or f["data"][0] != f["data"][1]: continue
        pt = Fr(f["data"][0]); ex = number(f["born"])
        lo_, hi_ = (ex, ex) if isinstance(ex, Fr) else ex.approx(12)
        gap = max(abs(pt - lo_), abs(pt - hi_))
        if gap <= Fr(1, 100):
            raw = str(rows[f["row"]].get("degree") or "").strip()
            eg = ""                                              # the example is the point's OWN rounding, not fitted to the exact value
            if re.fullmatch(r"\d*\.\d+", raw):
                h_ = Fr(1, 2 * 10 ** len(raw.split(".")[1]))
                lo_s = str(float(pt - h_)); hi_s = str(float(pt + h_))
                eg = f" - for a value rounded to {len(raw.split('.')[1])} decimals that is [{lo_s},{hi_s}]"
            near.append(f"the point {raw or f['data'][0]} of row {f['row']!r} lies within {float(gap):.2g} of the exact value. A point is read "
                        f"as an exact number; a MEASURED value is written as the interval of its error{eg}")
    note = ("the data disagree with what the document settles (rows " + ", ".join(repr(a) for a in settled) + "): " + "; ".join(say)
            + (". A declared degree that cannot hold: the document is inconsistent" if hard else
               ". The preparation, a declared observable or the counts are wrong - the judge cannot say which")
            + ". The claim is not judged" + ("" if not near else ". NOTE: " + "; ".join(near)))
    return ("INCONSISTENT" if hard else f"CONFLICT AT {conf}"), note, found


def _layers(doc):
    r = zfl.run(doc)
    if not r.get("ok"):
        r = stable_only(doc, r) or r
    if not r.get("ok"): return r
    rep = r.get("report")
    if not isinstance(rep, dict): return r                          # nothing to add to
    kernel = (rep.get("judge") or {}).get("disposition", "")
    # EVERY document of the language passes: where the lattice has nothing to say, the kernel's report stands untouched
    plain = {"kernel": kernel, "strict": None, "stable": None, "lattice": None, "probability": None, "verdict": kernel}
    claim = doc.get("claim")
    rows = {x["name"]: x for x in doc.get("rows") or [] if isinstance(x, dict) and isinstance(x.get("name"), str)}
    # A ROW THAT HOLDS TO A DEGREE IS NOT A SETTLED ANSWER (2026-11-29): the kernel reads its degree; the lattice must
    # not take it as certain - for every layer below it is an open question
    rows = {a: (dict(x, status="unverified") if str(x.get("degree") or "").strip() and x.get("status") == "verified" else x)
            for a, x in rows.items()}
    if not isinstance(claim, str) or not claim.strip():
        rep["qz"] = dict(plain, note="no claim: the kernel's report only"); return r
    try:
        phi = formalize(claim); claim_atoms = sorted(atoms(phi))
        if not all(isinstance(a, str) for a in claim_atoms): raise ValueError("not atoms")
    except Exception:
        rep["qz"] = dict(plain, note="the claim is not a propositional formula over named atoms: the kernel's report only")
        return r
    obs = {}
    for a, x in rows.items():
        if (x.get("observable") or "").strip(): obs[a] = ("pauli", x["observable"])
        elif (x.get("subspace") or "").strip(): obs[a] = ("subspace", x["subspace"])
    out = {"kernel": kernel, "strict": None, "stable": None, "lattice": None, "probability": None}
    if rep.get("stable_only"): out["kernel_reading"] = rep["stable_only"]
    blank = sorted(a for a, x in rows.items() for k in ("observable", "subspace") if k in x and isinstance(x[k], str) and not x[k].strip())
    if blank:                                                         # an empty field is more likely a slip than a decision
        out["warnings"] = [f"row {a!r}: its `observable` / `subspace` is empty - the row is read as an ordinary statement, not as a question"
                           for a in blank]
    rep["qz"] = out
    if kernel in ("EARNED", "REFUTED"):
        out["strict"] = {"verdict": kernel, "ground": "holds in every lattice with an order-reversing negation (QZ3)"}
    plain_atoms = [a for a in claim_atoms if a not in obs]            # ordinary statements: compatible with everything
    claim_atoms = [a for a in claim_atoms if a in obs]                # from here on: the atoms that name a question
    if not claim_atoms:
        out["verdict"] = kernel; out["note"] = f"no question (observable or subspace) named for {plain_atoms}: the kernel's verdict only"
        return r
    settled_plain = {a: rows[a].get("status") == "verified" for a in plain_atoms
                     if a in rows and rows[a].get("status") in ("verified", "refuted")}
    dirty_plain = [a for a in plain_atoms if a not in settled_plain]
    if len(dirty_plain) > MAX_PLAIN:
        out["verdict"] = "REFUSED"; out["note"] = f"{len(dirty_plain)} dirty ordinary atoms in one claim: at most {MAX_PLAIN}"
        return r
    def put(f, env):                                                  # ordinary atoms replaced by their values
        if isinstance(f, str): return env.get(f, f)
        return (f[0],) + tuple(put(g, env) for g in f[1:])
    cases = [put(phi, dict(settled_plain, **dict(zip(dirty_plain, bits))))
             for bits in itertools.product((True, False), repeat=len(dirty_plain))]
    if plain_atoms: out["ordinary_atoms"] = {"settled": sorted(settled_plain), "tried_both_ways": dirty_plain}
    # QUESTIONS ASKED ONE AFTER ANOTHER (rows with `at`): the claim is about a RECORD of outcomes (histories.py)
    try: timed = [a for a in obs if functional.when(rows[a]) is not None]
    except functional.Refused as e:
        out["verdict"] = "REFUSED"; out["note"] = str(e); return r
    try: evo = _evolution(doc, rows)
    except ValueError as e:
        out["verdict"] = "REFUSED"; out["note"] = str(e); return r
    if evo and not timed:
        out["verdict"] = "REFUSED"; out["note"] = "`evolution` is declared and no QUESTION has a moment (`at`): there is nothing asked after a step"; return r
    if timed:
        hs = histories.layer(rows, obs, cases, claim_atoms, evo[0] if evo else Lattice)
        if evo and "stop" not in hs: hs["evolution"] = evo[1]
        if "stop" in hs:
            out["verdict"], out["note"] = hs["stop"]; return r
        out["history"] = hs; lat = hs["verdict"]; prob = hs["probability"]
        out["probability"] = {k_: v_ for k_, v_ in prob.items() if k_ != "depends"} or None
        out["note"] = ("the claim is about questions asked one after another: it is read as a record of outcomes "
                       "(`history`), not in the lattice of one moment")
        if lat == "joins runs":                                      # no record holds the claim's measurements: said, not judged as one
            out["verdict"] = "NO ONE RECORD: THE CLAIM JOINS RUNS"; out["note"] = hs["note"]; out["probability"] = None
            used = sorted(set(claim_atoms) | set(timed))
            bare = [a for a in used if not (rows[a].get("observable_ground") or "").strip()]
            out["declarations"] = {"used": used, "not_grounded": bare}
            out["standing"] = "grounded" if not bare else f"on credit: the observables of {bare} are declared, not grounded"
            return r
        if out["strict"]: v = out["strict"]["verdict"]
        elif lat == "true": v = "TRUE IN EVERY RECORD"
        elif lat == "false": v = "FALSE IN EVERY RECORD"
        else: v = "OPEN" + (f" (probability {prob['exact']})" if prob.get("exact") else "")
        out["verdict"] = v
        used = sorted(set(claim_atoms) | {a for a, x in rows.items() if a in obs and x.get("status") in ("verified", "refuted")} | set(timed))
        bare = [a for a in used if not (rows[a].get("observable_ground") or "").strip()]
        out["declarations"] = {"used": used, "not_grounded": bare}
        out["standing"] = ("grounded in the kernel" if out["strict"] else "grounded" if not bare else
                           f"on credit: the observables of {bare} are declared, not grounded")
        if evo and evo[1]["not_grounded"] and not out["strict"]:
            say = f"the evolution after the moment(s) {evo[1]['not_grounded']} is declared, not grounded"
            out["standing"] = f"on credit: {say}" if out["standing"] == "grounded" else out["standing"] + f"; {say}"
        # ERASED RECORDS: what the claim is worth at the END of the run, by the kernel's own stamps (zredeem)
        if hs.get("erased"):
            from zredeem import stamp as _stamp, ceiling as _ceiling
            from ztljudge import judge as _kjudge
            gone = hs["erased"]; held = [a for a in timed if a not in gone]
            mark = {a: ("Z" if a in gone else {"verified": "T", "refuted": "F"}.get(rows[a].get("status"), "Z")) for a in timed}
            for a in plain_atoms: mark[a] = {"verified": "T", "refuted": "F"}.get(rows.get(a, {}).get("status"), "Z")
            rep_ = set(held) | set(plain_atoms)
            try:
                cl = _ceiling(claim, mark, rep_); kd = _kjudge(claim, mark)
                hs["witness"] = {"at_the_end": {"held": held, "erased": {a: dict(v_, stamp=_stamp(a, mark, rep_)) for a, v_ in gone.items()}},
                                 "kernel": kd["disposition"], "weak_links": sorted(kd.get("unverified") or []),
                                 "ceiling_frozen": cl.get("ceiling_frozen"),
                                 "kept_though_erased": sorted(a for a in gone if rows[a].get("status") in ("verified", "refuted")),
                                 "says": ("at the end of the run the records of " + ", ".join(f"{a} (erased by {v_['by']} at {v_['at']})" for a, v_ in gone.items())
                                          + " no longer exist: no act can witness them, so a conclusion that runs through them "
                                            "cannot be earned there - facts expire with their record")}
            except Exception as e:                                   # the kernel's instruments refuse the claim's form: said, not hidden
                hs["witness"] = {"note": f"the kernel's stamps could not be computed for this claim: {e}"}
        # a record gives every question one value: the kernel's stable reading must agree with the record layer
        bad = []
        if kernel.startswith("EARNED") and lat != "true": bad.append(f"the kernel says {kernel}, the record layer says {lat}")
        if kernel.startswith("REFUTED") and lat != "false": bad.append(f"the kernel says {kernel}, the record layer says {lat}")
        if prob.get("exact") is not None:
            p_ = number(prob["exact"])
            if (lat == "true") != (p_ == 1) or (lat == "false") != (p_ == 0): bad.append("the record verdict and its probability disagree")
        if bad: out["CONTRADICTION"] = bad
        return r
    # MANY QUBITS, PAULI QUESTIONS ONLY: the stabilizer formalism (stabilizer.py) - no matrices
    wide = None
    if all(kind == "pauli" for kind, _ in obs.values()):
        try: widths = {stabilizer.parse(spec)[1] for _, spec in obs.values()}
        except ValueError: widths = set()                              # a malformed string: the dense path says so
        if len(widths) == 1 and (2 ** min(widths) > MAX_DIM or FORCE_STABILIZER): wide = min(widths)
    if wide is not None:
        strings = {a: stabilizer.parse(spec)[0] for a, (_, spec) in obs.items()}
        yes = lambda a: rows[a].get("status") == "verified"
        done = lambda a: rows[a].get("status") in ("verified", "refuted")
        dirty = [a for a in claim_atoms if not done(a)]
        st = stabilizer.layers(wide, strings, [(a, yes(a)) for a in rows if a in obs and done(a)], cases, claim_atoms,
                               [(a, yes(a)) for a in claim_atoms if done(a)], dirty, "IF STABLE" in kernel)
        if "stop" in st:
            out["verdict"], out["note"] = st["stop"]; return r
        def exact_wide(a):
            """the probability of the row's own question on the knowledge, where it is ONE number in every state of it:
            ± the string is in the knowledge's group -> 1 or 0; the string anticommutes with an element g of the group ->
            1/2 (for gψ = ψ and gP = −Pg: ⟨ψ|P|ψ⟩ = ⟨ψ|Pg|ψ⟩ = −⟨ψ|gP|ψ⟩ = −⟨ψ|P|ψ⟩, so the average of P is 0 - ARGUED
            here, MEASURED against the dense path in test_qz_judge.py); commuting and outside the group -> it depends"""
            K = stabilizer.Group(wide)
            for b in rows:
                if b in obs and done(b): K.add(strings[b] if yes(b) else stabilizer.neg(strings[b]))
            if K.zero: return None
            if not K.commutes(strings[a]): return Fr(1, 2)
            sg = K.sign_of(strings[a])
            return None if sg is None else Fr(1 if sg == 1 else 0)
        clash = _data_conflict(doc, rows, obs, exact_wide)
        if clash:
            out["verdict"], out["note"], out["conflict"] = clash; return r
        lat = st["lat"]
        out["lattice"] = {"verdict": lat, "given": "the declared observables", "method": "stabilizer formalism (stabilizer.py)",
                          "knowledge_dimension": st["knowledge_dimension"], "claim_dimension": st["claim_dimension"],
                          "space_dimension": 2 ** wide, "qubits": wide}
        # the same two notes as on the dense path below (questions that cannot be asked together; an implication across
        # contexts read as the Sasaki hook): two Pauli strings can be asked together exactly when they commute
        apart = [(a, b) for i_, a in enumerate(claim_atoms) for b in claim_atoms[i_ + 1:] if not stabilizer.commute(strings[a], strings[b])]
        if apart:
            out["lattice"]["contexts"] = ("the claim joins questions that cannot be asked together (" + ", ".join(f"{a} with {b}" for a, b in apart[:4])
                                          + ("" if len(apart) <= 4 else ", ...") + "): its verdict and its probability are those of ONE subspace in "
                                          "the state, not of the outcomes of measurements made one after another - for those give the rows moments (`at`)")
        if st.get("hook"):
            hk = st["hook"]["lat"]
            out["lattice"]["sasaki"] = {"verdict": hk, "claim_dimension": st["hook"]["claim_dimension"]}
            if st["hook"]["probs"] is not None:
                ps = st["hook"]["probs"]
                out["lattice"]["sasaki"]["probability" if len(ps) == 1 else "probability_range"] = (
                    str(ps[0]) if len(ps) == 1 else [str(min(ps)), str(max(ps))])
            out["lattice"]["warning"] = ("the claim's -> joins questions that cannot be asked together: read as ~p | q (the "
                                         "kernel's reading, the verdict here) it gives no modus ponens; read as the Sasaki "
                                         f"hook ~p | (p & q), which does, the lattice says '{hk}'")
        if "IF STABLE" in kernel:
            ok = st["splits"]
            out["stable"] = {"kernel": kernel, "splits": ok, "dirty_atoms": dirty,
                             "verdict": (kernel.replace(" IF STABLE", "") + " IN CONTEXT") if ok else "WITHDRAWN",
                             "ground": ("what the claim's settled atoms say splits along its dirty atoms (QZ4, stable_sound_under)"
                                        if ok else "no splitting: the claim joins questions that cannot be asked together; "
                                                   "the lattice may refute a stable verdict here")}
        prob = {}
        if st["probs"] is not None and len(cases) > 1:
            prob["exact_range"] = [str(min(st["probs"])), str(max(st["probs"]))]
            prob["ground"] = (f"Born rule in the one state the document settles, over the {len(cases)} cases of the "
                              f"open ordinary atoms {dirty_plain}: the least and the greatest")
        if st["probs"] is not None and len(cases) == 1:
            prob["exact"] = str(st["probs"][0]); prob["ground"] = "Born rule in the one state the document settles"
        if [a for a in claim_atoms if (rows[a].get("degree") or "").strip()] and "degree" in rep:
            if not apart:
                prob["range"] = rep["degree"].get("interval"); prob["range_kind"] = "kernel (one context)"
            else:                                                      # as on the dense path: the order-only range across contexts
                lo, hi = order_range(phi, {a: interval_of(rows[a]) if a in rows else (Fr(0), Fr(1)) for a in atoms(phi)})
                prob["range"] = [str(lo), str(hi)]; prob["range_kind"] = "order only (across contexts; QZ5)"
                prob["kernel_range_withdrawn"] = rep["degree"].get("interval")
    else:
        try:
            L = Lattice(obs); values = [L.value(c) for c in cases]
        except ValueError as e:                        # refused by form: the questions do not describe one system,
            out["verdict"] = "REFUSED"; out["note"] = str(e)   # or the claim uses a connective the lattice cannot read
            return r
        S = L.S
        know = L.settled(rows, rows)                                   # everything the document settles
        if know == ():
            out["verdict"] = "INCONSISTENT"
            out["note"] = "the settled answers cannot hold together: no state gives all of them"
            return r
        def exact_dense(a):
            """the probability of the row's own question on the knowledge, where it is ONE number in every state of it:
            B·P·Bᵀ = λ·B·Bᵀ for the rows B of the knowledge (so ⟨ψ|P|ψ⟩ = λ·⟨ψ|ψ⟩ for every ψ = Bᵀc); else None"""
            if S.leq(know, L.atom[a]): return Fr(1)
            if S.leq(know, S.comp(L.atom[a])): return Fr(0)
            if len(know) == 2: return born(L.atom[a], know[0])
            B = [list(v) for v in know]; k = len(B)
            M = functional._mm(B, functional._tr(B))
            X = functional._mm(functional._mm(B, functional.projector(L.atom[a], S.n)), functional._tr(B))
            d_ = next((i for i in range(k) if M[i][i] != 0), None)
            if d_ is None: return None
            lam = X[d_][d_] / M[d_][d_]
            return lam if all(X[i][j] == lam * M[i][j] for i in range(k) for j in range(k)) else None
        clash = _data_conflict(doc, rows, obs, exact_dense)
        if clash:
            out["verdict"], out["note"], out["conflict"] = clash; return r
        x = values[0]
        lat = ("true" if all(S.leq(know, y) for y in values) else
               "false" if all(S.leq(know, S.comp(y)) for y in values) else "undetermined")
        out["lattice"] = {"verdict": lat, "given": "the declared observables",
                          "knowledge_dimension": len(know) // 2, "claim_dimension": len(x) // 2, "space_dimension": L.dim}
        # QUESTIONS THAT CANNOT BE ASKED TOGETHER, joined in one claim with no moments (2026-11-29, Logic2's probe: z settled,
        # `z <-> x` is FALSE with probability 0 - right for the subspace, and easily read as "z and x never agree", while
        # measured one after another they agree half the time). Said beside the verdict.
        apart = [(a, b) for i_, a in enumerate(claim_atoms) for b in claim_atoms[i_ + 1:]
                 if S.meet(L.atom[a], S.join(L.atom[b], S.comp(L.atom[b]))) != S.join(S.meet(L.atom[a], L.atom[b]), S.meet(L.atom[a], S.comp(L.atom[b])))]
        if apart:
            out["lattice"]["contexts"] = ("the claim joins questions that cannot be asked together (" + ", ".join(f"{a} with {b}" for a, b in apart[:4])
                                          + ("" if len(apart) <= 4 else ", ...") + "): its verdict and its probability are those of ONE subspace in "
                                          "the state, not of the outcomes of measurements made one after another - for those give the rows moments (`at`)")
        # AN IMPLICATION ACROSS CONTEXTS (2026-11-28, calibration K7). The kernel reads p -> q as ~p | q (QZ3.qe), and
        # so does the verdict above. Where p and q cannot be asked together that reading has NO modus ponens: ~p | q
        # can be the whole space while the state is in p and not in q. The Sasaki hook ~p | (p & q) keeps modus
        # ponens (and is the same subspace when p and q are compatible). Where the two readings differ on this
        # claim, the second is reported beside the first - the verdict line is not changed, the reader is warned.
        hooked = [L.value(c, hook=True) for c in cases]
        if hooked != values:
            hk = ("true" if all(S.leq(know, y) for y in hooked) else
                  "false" if all(S.leq(know, S.comp(y)) for y in hooked) else "undetermined")
            out["lattice"]["sasaki"] = {"verdict": hk, "claim_dimension": len(hooked[0]) // 2}
            if len(know) == 2:
                ps = [born(y, know[0]) for y in hooked]
                out["lattice"]["sasaki"]["probability" if len(ps) == 1 else "probability_range"] = (
                    str(ps[0]) if len(ps) == 1 else [str(min(ps)), str(max(ps))])
            out["lattice"]["warning"] = ("the claim's -> joins questions that cannot be asked together: read as ~p | q (the "
                                         "kernel's reading, the verdict here) it gives no modus ponens; read as the Sasaki "
                                         f"hook ~p | (p & q), which does, the lattice says '{hk}'")
        if "IF STABLE" in kernel:
            dirty = [a for a in claim_atoms if rows[a].get("status") not in ("verified", "refuted")]
            t = L.settled(rows, claim_atoms)
            ok = L.splits(t, [L.atom[a] for a in dirty])
            out["stable"] = {"kernel": kernel, "splits": ok, "dirty_atoms": dirty,
                             "verdict": (kernel.replace(" IF STABLE", "") + " IN CONTEXT") if ok else "WITHDRAWN",
                             "ground": ("what the claim's settled atoms say splits along its dirty atoms (QZ4, stable_sound_under)"
                                        if ok else "no splitting: the claim joins questions that cannot be asked together; "
                                                   "the lattice may refute a stable verdict here")}
        # probability
        prob = {}
        if len(know) == 2 and len(values) > 1:                         # one state, ordinary atoms left open (2026-11-28):
            ps = [born(y, know[0]) for y in values]                    # each case has its exact Born value - the range over them
            prob["exact_range"] = [str(min(ps)), str(max(ps))]
            prob["ground"] = (f"Born rule in the one state the document settles, over the {len(values)} cases of the "
                              f"open ordinary atoms {dirty_plain}: the least and the greatest")
        if len(know) == 2 and len(values) == 1:                        # one complex ray, no ordinary atom left open
            prob["exact"] = str(born(x, know[0])); prob["ground"] = "Born rule in the one state the document settles"
            roots = [k for k in ("r2", "r3", "r6") if k in prob["exact"]]
            if roots:                                                    # a decimal enclosure beside the exact value
                lo_, hi_ = number(prob["exact"]).approx(12)               # exact bounds; printed outward to 9 digits
                dn, up = (lo_ * 10 ** 9).__floor__(), (hi_ * 10 ** 9).__ceil__()
                dec = lambda k: ("-" if k < 0 else "") + f"{abs(k) // 10 ** 9}.{abs(k) % 10 ** 9:09d}"
                prob["within"] = [dec(dn), dec(up)]
                for k in roots: prob[k] = f"the square root of {k[1]}"
        deg_atoms = [a for a in claim_atoms if (rows[a].get("degree") or "").strip()]
        if deg_atoms and "degree" in rep:
            one = all(S.meet(L.atom[a], S.join(L.atom[b], S.comp(L.atom[b]))) ==
                      S.join(S.meet(L.atom[a], L.atom[b]), S.meet(L.atom[a], S.comp(L.atom[b])))
                      for a in claim_atoms for b in claim_atoms)
            if one:
                prob["range"] = rep["degree"].get("interval"); prob["range_kind"] = "kernel (one context)"
            else:
                # every atom of the claim has an interval - the ordinary ones too (2026-11-28: a claim with a degree, an
                # ordinary atom and two questions that cannot be asked together crashed here, KeyError)
                lo, hi = order_range(phi, {a: interval_of(rows[a]) if a in rows else (Fr(0), Fr(1)) for a in atoms(phi)})
                prob["range"] = [str(lo), str(hi)]; prob["range_kind"] = "order only (across contexts; QZ5)"
                prob["kernel_range_withdrawn"] = rep["degree"].get("interval")
    out["probability"] = prob or None
    # the declarations the lattice part rests on: the claim's atoms and every settled row
    used = sorted(set(claim_atoms) | {a for a, x in rows.items() if a in obs and x.get("status") in ("verified", "refuted")})
    bare = [a for a in used if not (rows[a].get("observable_ground") or "").strip()]
    out["declarations"] = {"used": used, "not_grounded": bare}
    # one line
    if out["strict"]: v = out["strict"]["verdict"]
    elif out["stable"] and out["stable"]["splits"]: v = out["stable"]["verdict"]
    elif lat == "true": v = "TRUE IN THE LATTICE"
    elif lat == "false": v = "FALSE IN THE LATTICE"
    else: v = "OPEN" + (f" (probability {prob['exact']})" if prob.get("exact") else "")
    # THE VERDICT LINE CARRIES THE WARNING OF AN IMPLICATION ACROSS CONTEXTS (2026-11-29, Logic2's probe: z settled, `z -> x`
    # read TRUE IN THE LATTICE on the line a reader takes away, the Sasaki reading "false" only inside `lattice`)
    sas_ = (out.get("lattice") or {}).get("sasaki")
    if sas_ and not out["strict"] and not (out["stable"] and out["stable"]["splits"]) and sas_["verdict"] != lat:
        v += f" (-> READ AS ~p | q; AS THE SASAKI HOOK: {sas_['verdict'].upper()})"
    out["verdict"] = v
    out["standing"] = ("grounded in the kernel" if out["strict"] else
                       "grounded" if not bare else
                       f"on credit: the observables of {bare} are declared, not grounded")
    # the layers must not contradict one another (QZ3, QZ4): if they do, the document or this code is wrong
    bad = []
    if kernel == "EARNED" and lat != "true": bad.append("EARNED but not true in the lattice")
    if kernel == "REFUTED" and lat != "false": bad.append("REFUTED but not false in the lattice")
    if out["stable"] and out["stable"]["splits"]:
        want = "true" if kernel.startswith("EARNED") else "false"
        if lat != want: bad.append(f"stable verdict in context but the lattice says {lat}")
    if prob.get("exact") is not None:
        p = number(prob["exact"])
        if (lat == "true") != (p == 1) or (lat == "false") != (p == 0): bad.append("lattice verdict and probability disagree")
    if prob.get("exact_range") is not None:
        lo, hi = (number(v) for v in prob["exact_range"])
        if (lat == "true") != (lo == 1) or (lat == "false") != (hi == 0): bad.append("lattice verdict and probability range disagree")
    if bad: out["CONTRADICTION"] = bad
    return r

MUTANT_MIXTURE_WEIGHTS = False    # TEST-ONLY sabotage: every component of a mixture is counted with the same weight
MAX_MIX = 8

def _mixture(doc, r):
    """A MIXED STATE AS AN ENSEMBLE (2026-12-17; the shape agreed with Logic2). `state`: {"mixture": [{"weight": "1/3",
    "vector": "1 0"}, ...], "ground": the witness} - the system was prepared in one of these vectors, with these
    chances. An ensemble is a state by construction (nothing to check for positivity). Nothing new is computed: the
    document is judged once per component, the component standing as the preparation, and the answers are put together:
      the lattice verdict - true when every component says true, false when every one says false, else undetermined.
        That is the verdict on the SUPPORT of the state (the span of the vectors): it does not depend on the weights,
        and it is the same for every way of writing the same state as a mixture;
      the probability - the weighted sum of the components' exact probabilities (linear in the state).
    The weights are data about the preparation, with a ground of their own: without it the answer is on credit.
    Refused by form: a weight that is zero or negative (a vector of weight zero would widen the span and is no part of
    the state), weights that do not sum to 1; and, until a document asks for them: settled questions beside a mixture
    (which is meant - the state given the answer, or a contradiction?), degrees or counts on rows, a functional,
    counted claims about a record, runs. Writes into r's report in place."""
    q = (r.get("report") or {}).get("qz") if r.get("ok") and isinstance(r.get("report"), dict) else None
    if not isinstance(q, dict) or "verdict" not in q or q.get("verdict") == "REFUSED": return
    def refuse(note):
        for k_ in ("lattice", "probability", "history", "conflict", "epochs", "until"): q.pop(k_, None)
        q["lattice"] = None; q["probability"] = None; q["verdict"] = "REFUSED"; q["note"] = note; q.pop("standing", None)
    st = doc["state"]
    mix = st.get("mixture") if isinstance(st, dict) else None
    if not isinstance(mix, list) or not mix or len(mix) > MAX_MIX or not all(isinstance(x, dict) for x in mix):
        return refuse(f"`state`: {{\"mixture\": [1 to {MAX_MIX} of {{\"weight\": \"1/3\", \"vector\": \"1 0\"}}], \"ground\": the witness}}")
    ws = []
    for i, x in enumerate(mix, 1):
        try: w = Fr(str(x.get("weight")).strip())
        except (ValueError, ZeroDivisionError): return refuse(f"`state`, component {i}: the weight {x.get('weight')!r} is not a rational number (1/3, 0.25)")
        if w <= 0: return refuse(f"`state`, component {i}: the weight {w} is not positive - a component of weight zero is no part of the "
                                 f"state (its vector would only widen the span), and a negative weight is no chance")
        v = x.get("vector")
        if not isinstance(v, str) or not v.strip() or ";" in v: return refuse(f"`state`, component {i}: `vector` is ONE vector (\"1 0\", \"1/2r2 0:1/2r2\")")
        ws.append((w, v.strip()))
    if sum(w for w, _ in ws) != 1: return refuse(f"`state`: the weights sum to {sum(w for w, _ in ws)}, not to 1")
    rows = [x for x in doc.get("rows") or [] if isinstance(x, dict)]
    asks = lambda x: any(isinstance(x.get(k_), str) and x[k_].strip() for k_ in ("observable", "subspace"))
    settled = [x.get("name") for x in rows if asks(x) and x.get("status") in ("verified", "refuted")]
    if settled: return refuse(f"a mixture beside settled questions {settled}: not read yet (the state GIVEN these answers, or a "
                              f"preparation that contradicts them - the document must say which; write the state the rows leave)")
    data = [x.get("name") for x in rows if asks(x) and any(str(x.get(k_) or "").strip() for k_ in ("degree", "counts", "run"))]
    if data: return refuse(f"a mixture beside rows with a degree, counts or runs {data}: not compared yet")
    for k_ in ("functional", "history_counts"):
        if doc.get(k_) is not None: return refuse(f"a mixture beside `{k_}`: not read yet by that layer")
    if q.get("strict"):                                   # the kernel's own verdict holds in every state: nothing to add
        q["mixture"] = {"components": len(ws), "note": "the kernel's verdict holds in every state: the mixture is not used"}; return
    names = {x.get("name") for x in rows}; g = str(st.get("ground") or "").strip() if isinstance(st, dict) else ""
    base = {k_: v_ for k_, v_ in doc.items() if k_ != "state"}; parts = []
    for i, (w, v) in enumerate(ws, 1):
        nm = next(n_ for n_ in (f"qzmix{i}" + "x" * k_ for k_ in range(99)) if n_ not in names)
        prep = {"name": nm, "means": f"component {i} of the declared mixture", "subspace": v, "status": "verified",
                "ground": g or "declared-mixture", "observable_ground": g or "declared-mixture"}
        ri = _run_epochs(dict(base, rows=rows + [prep]))
        qi = (ri.get("report") or {}).get("qz") if ri.get("ok") and isinstance(ri.get("report"), dict) else None
        if not isinstance(qi, dict): return refuse(f"`state`, component {i}: the document with this component as its preparation is refused: {ri.get('issues')}")
        if qi.get("verdict") in ("REFUSED", "INCONSISTENT") or qi.get("epochs") or qi.get("until"):
            return refuse(f"`state`, component {i} ({v}): " + (qi.get("note") or "a verdict that changes with an event (epochs): not read with a mixture yet"))
        lat = (qi.get("history") or {}).get("verdict") or (qi.get("lattice") or {}).get("verdict")
        if lat not in ("true", "false", "undetermined"):
            return refuse(f"`state`, component {i} ({v}): the answer {lat!r} is not a verdict about one state or one record: not read with a mixture yet")
        ex = (qi.get("probability") or {}).get("exact") or {"true": "1", "false": "0"}.get(lat)
        parts.append((w, v, lat, ex, qi))
    lats = {p_[2] for p_ in parts}
    lat = "true" if lats == {"true"} else "false" if lats == {"false"} else "undetermined"
    prob = None
    if all(p_[3] is not None for p_ in parts):
        tot = R23.of(Fr(0))
        for w, _, _, ex, _ in parts: tot = tot + R23.of(number(ex)) * R23.of(Fr(1, len(parts)) if MUTANT_MIXTURE_WEIGHTS else w)
        prob = str(tot)
    first = parts[0][4]; timed = bool(first.get("history"))
    verdicts = {p_[4]["verdict"] for p_ in parts}
    if len(verdicts) == 1 and lat != "undetermined": v_ = verdicts.pop()
    elif lat == "true": v_ = "TRUE IN EVERY RECORD" if timed else "TRUE IN THE LATTICE"
    elif lat == "false": v_ = "FALSE IN EVERY RECORD" if timed else "FALSE IN THE LATTICE"
    else: v_ = "OPEN" + (f" (probability {prob})" if prob is not None else "")
    for k_ in ("conflict",): q.pop(k_, None)
    q["verdict"] = v_
    q["lattice"] = {"verdict": lat, "given": "the support of the declared mixture (the span of its vectors)"}
    try:
        Ls = Lattice({i: ("subspace", v) for i, (_, v) in enumerate(ws)}); sup = ()
        for i in range(len(ws)): sup = Ls.S.join(sup, Ls.atom[i])
        q["lattice"].update(knowledge_dimension=len(sup) // 2, space_dimension=Ls.dim)
    except ValueError: pass
    q["probability"] = {"exact": prob} if prob is not None else None
    if timed: q["history"] = dict(first["history"], verdict=lat, probability=({"exact": prob} if prob is not None else {}),
                                  note="one component's record layer is shown; the verdict and the probability are the mixture's")
    cs = first.get("standing") or "grounded"
    say = "the mixture (its vectors and weights) is declared, not grounded"
    q["standing"] = cs if g else (f"on credit: {say}" if cs == "grounded" else f"{cs}; {say}")
    if first.get("declarations"):
        d_ = first["declarations"]                       # the component rows are the judge's own: not named
        q["declarations"] = {k_: [a for a in v2 if not str(a).startswith("qzmix")] for k_, v2 in d_.items() if isinstance(v2, list)}
    q["mixture"] = {"components": [{"weight": str(w), "vector": v, "verdict": l_, "probability": ex} for w, v, l_, ex, _ in parts],
                    "ground": g or None,
                    "reading": "judged once per component; the lattice verdict is the verdict on the SUPPORT of the state - the same for "
                               "every way of writing the same state as a mixture, and independent of the weights; the probability is "
                               "the weighted sum (linear in the state)"}
    q["note"] = ((q["note"] + "; ") if q.get("note") else "") + "the state is a declared mixture (`mixture`)"

def run(doc):
    """The QZ judge (see `_run_epochs`). On top of it, what a reader of the answer needs first (2026-11-29, Logic2's probe):
    the kernel's warning W_QZ_FIELD - one for every row that carries a quantum field, expected here - is folded into ONE
    line put AFTER the other issues, so that a refusal is not buried under them; and a functional that was refused is
    said in the top note, not only inside `functional` under a verdict that reads as if all were judged."""
    doc, refusal = _door(doc)
    if refusal: return refusal
    r = _run_epochs(doc)
    if isinstance(doc, dict) and doc.get("state") is not None: _mixture(doc, r)
    iss = r.get("issues")
    if isinstance(iss, list):
        mine = [i for i in iss if isinstance(i, dict) and i.get("code") == "W_QZ_FIELD"]
        if mine:
            r["issues"] = [i for i in iss if i not in mine] + [dict(mine[0], where="rows", hint=(
                f"{len(mine)} row(s) carry quantum fields (observable / subspace): the kernel does not read them - this judge does"))]
    q = (r.get("report") or {}).get("qz") if r.get("ok") and isinstance(r.get("report"), dict) else None
    f = q.get("functional") if isinstance(q, dict) else None
    if isinstance(f, dict) and f.get("verdict") == "REFUSED":
        q["note"] = ((q["note"] + "; ") if q.get("note") else "") + (
            f"THE FUNCTIONAL WAS REFUSED ({f.get('note')}): the verdict here is the claim's alone")
    return r


def _run_epochs(doc):
    """The QZ judge. EPOCHS (2026-11-28, step 1 - the temporality is ZTL's, no new physics): where the kernel reports an
    event after which rows expire (`expires_on`), every QZ layer is computed AGAIN with those rows read as unverified,
    and the report says what stands before the event and what after it: `qz.epochs`, and `qz.until` when the verdict
    does not outlive an event. The layers of the top level are the reading BEFORE any event, as the kernel's are."""
    r = _run_once(doc)
    rep = r.get("report") if r.get("ok") else None
    q = rep.get("qz") if isinstance(rep, dict) else None
    # A LINEAR FUNCTIONAL of the questions' outcomes (functional.py): an inequality between averages, both sides exact
    if isinstance(q, dict) and isinstance(doc.get("functional"), str) and doc["functional"].strip():
        rows_ = {x["name"]: x for x in doc.get("rows") or [] if isinstance(x, dict) and isinstance(x.get("name"), str)}
        try: evo_ = _evolution(doc, rows_)
        except ValueError as e: evo_ = str(e)
        if isinstance(evo_, str): q["functional"] = {"verdict": "REFUSED", "note": evo_}
        else:
            q["functional"] = functional.layer(doc["functional"], rows_, evo_[0] if evo_ else Lattice, number, formalize, atoms,
                                               MAX_DIM, doc.get("data"), doc.get("confidence"))
            if evo_ and isinstance(q["functional"], dict):
                q["functional"]["evolution"] = evo_[1]
                if evo_[1]["not_grounded"] and isinstance(q["functional"].get("standing"), str):
                    q["functional"]["standing"] += f"; the evolution after the moment(s) {evo_[1]['not_grounded']} is declared, not grounded"
    if isinstance(q, dict) and doc.get("history_counts") is not None:
        q["history_counts"] = _history_counts(doc)
    # IS A TWO-QUBIT STATE ENTANGLED, from published coefficients with their errors (entangle.py, 2026-12-17)
    if isinstance(q, dict) and doc.get("entanglement") is not None:
        import entangle
        q["entanglement"] = entangle.layer(doc["entanglement"], doc.get("confidence"))
    eps = rep.get("epoch") if isinstance(rep, dict) else None
    if not isinstance(q, dict) or not isinstance(eps, list) or not eps:
        return r
    out, until, bad = [], [], list(q.get("CONTRADICTION") or [])
    for e in eps:
        gone = set(e.get("expires") or [])
        rows2 = []
        for x in doc.get("rows") or []:
            if not isinstance(x, dict): rows2.append(x); continue
            y = {k: v for k, v in x.items() if k != "expires_on"}
            if y.get("name") in gone: y["status"] = "unverified"
            rows2.append(y)
        r2 = _run_once(dict(doc, rows=rows2))
        rep2 = r2.get("report") if r2.get("ok") else None
        q2 = (rep2 or {}).get("qz") if isinstance(rep2, dict) else None
        if not isinstance(q2, dict):
            out.append({"event": e.get("event"), "expires": sorted(gone), "after": None, "note": "not judged after the event"})
            continue
        after = {"verdict": q2.get("verdict"), "kernel": q2.get("kernel"),
                 "lattice": (q2.get("lattice") or {}).get("verdict"),
                 "stable": (q2.get("stable") or {}).get("verdict"),
                 "probability": q2.get("probability"), "standing": q2.get("standing")}
        ent = {"event": e.get("event"), "expires": sorted(gone), "kernel_after": e.get("after"), "after": after,
               "survives": after["verdict"] == q.get("verdict") and after["lattice"] == (q.get("lattice") or {}).get("verdict")}
        # A CLAIM THAT COMPARES NUMBERS (2026-12-17; the kernel's clock reads such claims since ZTL 775397d, its entry
        # carries "floor": "numeric"). The QZ layers have NO verdict for it (the kernel's report only), so "the same
        # verdict before and after" compared two empty words and said `survives: true` where the kernel's own epoch
        # said the claim falls to ON CREDIT (MEASURED 2026-12-08 by Logic2, again 2026-12-17). There the kernel's
        # reading is the only one: `survives` is the kernel's, and the entry says whose floor it is.
        numeric = e.get("floor") == "numeric" and not MUTANT_EPOCH_NUMERIC
        if numeric:
            ent["floor"] = "numeric"; ent["survives"] = bool(e.get("survives"))
        # the kernel's own epoch reading and the kernel judged again without the expired rows must be one verdict
        # (for a numeric entry the epoch's "verdict" is the numeric DISPOSITION, the judge's a letter: not compared)
        k_after = (e.get("after") or {}).get("verdict")
        k_again = ((rep2 or {}).get("judge") or {}).get("verdict")
        if not numeric and k_after is not None and k_again is not None and k_after != k_again:
            bad.append(f"after {e.get('event')}: the kernel's epoch says {k_after}, judged again without the expired rows it says {k_again}")
        if q2.get("CONTRADICTION"): bad.append(f"after {e.get('event')}: " + "; ".join(q2["CONTRADICTION"]))
        if not ent["survives"]: until.append(e.get("event"))
        out.append(ent)
    q["epochs"] = out
    if until:
        q["until"] = until
        if q.get("standing"): q["standing"] = q["standing"] + f" - until {', '.join(str(u) for u in until)}"
    if bad: q["CONTRADICTION"] = bad
    return r

SETTLED = ("EARNED", "REFUTED", "TRUE IN THE LATTICE", "FALSE IN THE LATTICE", "EARNED IN CONTEXT", "REFUTED IN CONTEXT",
           "TRUE IN EVERY RECORD", "FALSE IN EVERY RECORD")
MAX_NEXT = 8           # open questions looked at one by one
MAX_PLAN = 4           # ... and planned together (every way the answers may fall is judged)
MUTANT_NEXT = False    # TEST-ONLY sabotage: an answer that cannot come is counted as one that settles the claim
MUTANT_EPOCH_NUMERIC = False   # TEST-ONLY sabotage: a numeric claim beside a clock is read as before 2026-12-17


def next_checks(doc):
    """WHAT IS MISSING (2026-11-29, the curator: "отлично!"). For a document whose verdict is open: which ONE question,
    once its answer is recorded, settles the claim - whatever the answer, or only if it falls one way; and, for a few
    open questions, the cheapest order of asking that settles it whatever the answers show.
    It is a what-if on the document, the kernel's plan of checks (zplan) carried to the QZ layers: a row is set to
    verified, then to refuted, and the WHOLE judge is run again on each - so "settles" means exactly what the judge's
    verdict means. An answer that cannot come (the document would be INCONSISTENT) is no branch: the other answer is
    then already certain. The chance of each answer is the judge's own probability of the row, where it has one.
    SAID ALOUD: in a document of one moment, recording an answer means LEARNING it of the same state. For a question
    that cannot be asked together with what is already settled no measurement does that without disturbing - such a
    row is marked `disturbs`; to ask it and go on, write the measurements with their moments (`at`).
    -> {"verdict", "open": [...], "one": [...], "plan": {...}} or {"note": why nothing is offered}"""
    doc, refusal = _door(doc)                                        # the rows read below are the judge's: text cells
    if refusal: return {"note": "the document is refused: nothing to plan", "issues": refusal.get("issues")}
    base = run(doc)
    if not base.get("ok"): return {"note": "the document is refused: nothing to plan", "issues": base.get("issues")}
    q0 = base["report"].get("qz") or {}; v0 = q0.get("verdict", "")
    if v0 in SETTLED: return {"verdict": v0, "note": "the claim is settled: nothing is missing"}
    if v0 in ("INCONSISTENT", "REFUSED"): return {"verdict": v0, "note": q0.get("note") or "nothing to plan"}
    rows = [x for x in doc.get("rows") or [] if isinstance(x, dict)]
    is_q = lambda x: bool((x.get("observable") or "").strip() or (x.get("subspace") or "").strip())
    cand = [x["name"] for x in rows if x.get("status") == "unverified"]
    if not cand: return {"verdict": v0, "note": "no row is open: the document settles what it can"}
    if len(cand) > MAX_NEXT: return {"verdict": v0, "note": f"{len(cand)} open rows: at most {MAX_NEXT} are looked at"}
    def with_(fix):                                                  # the document with some rows' answers recorded
        rs = [dict(x, status=("verified" if fix[x["name"]] else "refuted"), ground=x.get("ground") or "what-if")
              if x.get("name") in fix else x for x in rows]
        return dict(doc, rows=rs)
    memo = {}
    def verdict(fix):
        key = tuple(sorted(fix.items()))
        if key not in memo:
            r_ = run(with_(fix)); q_ = (r_.get("report") or {}).get("qz") or {} if r_.get("ok") else {}
            memo[key] = q_.get("verdict", "REFUSED") if r_.get("ok") else "REFUSED"
        return memo[key]
    def kind(v): return "settled" if v in SETTLED else "impossible" if v == "INCONSISTENT" and not MUTANT_NEXT else \
                        "settled" if v == "INCONSISTENT" else "open"
    try: L0 = Lattice({x["name"]: (("pauli", x["observable"]) if (x.get("observable") or "").strip() else ("subspace", x["subspace"]))
                       for x in rows if is_q(x)})
    except ValueError: L0 = None
    timed_doc = any(str(x.get("at") if x.get("at") is not None else "").strip() for x in rows)
    def disturbs(a):                                                 # one moment: can the answer be learned beside what is settled?
        if L0 is None or timed_doc or a not in L0.atom: return False
        by = {x["name"]: x for x in rows}; done_ = [b for b in L0.atom if by[b].get("status") in ("verified", "refuted")]
        S_ = L0.S; k_ = L0.settled(by, done_); x_ = L0.atom[a]
        return S_.join(S_.meet(k_, x_), S_.meet(k_, S_.comp(x_))) != k_
    def chance(a):                                                   # the judge's own probability that the row holds
        r_ = run(dict(doc, claim=a)); p_ = ((r_.get("report") or {}).get("qz") or {}).get("probability") or {} if r_.get("ok") else {}
        return p_.get("exact")
    cost = {}
    for x in rows:
        if x.get("name") in cand:
            try: cost[x["name"]] = Fr(str(x.get("check_cost")).strip()) if str(x.get("check_cost") or "").strip() else Fr(1)
            except (ValueError, ZeroDivisionError): cost[x["name"]] = Fr(1)
    one = []
    for a in cand:
        vy, vn = verdict({a: True}), verdict({a: False}); ky, kn = kind(vy), kind(vn)
        if ky == "impossible" and kn == "impossible":                # neither answer can be recorded beside what is settled
            e = {"row": a, "if_it_holds": "cannot happen", "if_it_fails": "cannot happen", "settles": "cannot be learned", "cost": str(cost[a]),
                 "disturbs": "neither answer can stand beside what is settled: of this state the question has no recorded answer - "
                             "asking it is a new measurement (write it with a moment, `at`)"}
            ch = chance(a)
            if ch is not None: e["chance_it_holds"] = ch
            one.append(e); continue
        settles = ("whatever the answer" if ky != "open" and kn != "open" and "settled" in (ky, kn) else
                   "if it holds" if ky == "settled" else "if it fails" if kn == "settled" else "no")
        e = {"row": a, "if_it_holds": vy if ky != "impossible" else "cannot happen", "if_it_fails": vn if kn != "impossible" else "cannot happen",
             "settles": settles, "cost": str(cost[a])}
        if "impossible" in (ky, kn): e["already_certain"] = "it fails" if ky == "impossible" else "it holds"
        ch = chance(a)
        if ch is not None: e["chance_it_holds"] = ch
        if disturbs(a): e["disturbs"] = "it cannot be asked together with what is settled: learning it without disturbing the state is not possible"
        one.append(e)
    rank = {"whatever the answer": 0, "if it holds": 1, "if it fails": 1, "no": 2, "cannot be learned": 3}
    one.sort(key=lambda e: (rank[e["settles"]], Fr(e["cost"]), e["row"]))
    out = {"verdict": v0, "open": cand, "one": one,
           "missing": [e["row"] for e in one if e["settles"] == "whatever the answer"]}
    # OPEN FOR LACK OF KNOWLEDGE, OR BY CHANCE? Where the document settles ONE state and no recorded answer could settle
    # the claim, nothing is missing: the claim is open because the outcome is not determined, and its chance is exact.
    pr0 = q0.get("probability") or {}
    helps = any(e["settles"] in ("whatever the answer", "if it holds", "if it fails") for e in one)
    out["why_open"] = ("by chance: the document settles the state, and no recorded answer of an open row would settle the claim - "
                       f"its probability is {pr0['exact']}" if pr0.get("exact") is not None and not helps else
                       "for lack of knowledge: recording an open row's answer can settle it" if helps else
                       "no single open row settles it: see the plan, or the document does not hold the question that would")
    if len(cand) <= MAX_PLAN:                                        # the cheapest order that settles it whatever the answers show
        def best(fix):
            k_ = kind(verdict(fix)) if fix else "open"
            if k_ == "settled": return Fr(0), {"verdict": verdict(fix)}
            if k_ == "impossible": return None, None
            found = None
            for a in cand:
                if a in fix: continue
                subs = [best(dict(fix, **{a: b})) for b in (True, False)]
                kinds = [kind(verdict(dict(fix, **{a: b}))) for b in (True, False)]
                if any(k2 != "impossible" and s_[0] is None for k2, s_ in zip(kinds, subs)): continue
                live = [s_ for k2, s_ in zip(kinds, subs) if k2 != "impossible"]
                if not live: continue
                c_ = cost[a] + max(s_[0] for s_ in live)
                node = {"ask": a, "cost": str(cost[a]),
                        "if_it_holds": subs[0][1] if kinds[0] != "impossible" else "cannot happen",
                        "if_it_fails": subs[1][1] if kinds[1] != "impossible" else "cannot happen"}
                if found is None or (c_, a) < (found[0], found[1]["ask"]): found = (c_, node)
            return found if found else (None, None)
        c_, tree = best({})
        out["plan"] = ({"cost": str(c_), "order": tree, "reading": "the cheapest order of asking that settles the claim whatever the answers show"}
                       if tree else {"note": "no order of asking the open rows settles the claim whatever the answers show"})
    return out


def show(doc):
    r = run(doc)
    if not r.get("ok"): print("refused:", r.get("issues")); return r
    q = r["report"]["qz"]
    print(f"claim: {doc['claim']}")
    print(f"  verdict      {q['verdict']}")
    if q.get("standing"): print(f"  standing     {q['standing']}")
    print(f"  kernel       {q['kernel']}")
    if q.get("strict"): print(f"  strict       {q['strict']['verdict']} - {q['strict']['ground']}")
    if q.get("stable"): print(f"  stable       {q['stable']['verdict']} - {q['stable']['ground']}")
    if q.get("history"):
        h_ = q["history"]
        print(f"  record       {h_['verdict']} over {h_['records_possible']} possible records of {[a for _, a in h_['measurements']]}"
              + (f", recorded {h_['recorded']}" if h_["recorded"] else "") + (f" (run {h_['run']})" if h_.get("run") else "")
              if "measurements" in h_ else
              f"  runs         one at a time: " + ", ".join(f"{a_} {x_['verdict']}" + (f" ({x_['probability']})" if x_.get("probability") is not None else "")
                                                             + f" in run {x_['run']}" for a_, x_ in h_["alone"].items())
              + f"; together: {h_['together']['verdict']}")
    if q.get("lattice"): print(f"  lattice      {q['lattice']['verdict']} (knowledge: dimension {q['lattice']['knowledge_dimension']} of {q['lattice']['space_dimension']})")
    if (q.get("lattice") or {}).get("sasaki"):
        k = q["lattice"]["sasaki"]
        print(f"  -> as hook   {k['verdict']}" + (f", probability {k['probability']}" if "probability" in k else "")
              + " - WARNING: " + q["lattice"]["warning"])
    if q.get("probability"):
        p = q["probability"]
        if "exact" in p: print(f"  probability  {p['exact']} exactly - {p['ground']}")
        if "range" in p: print(f"  range        {p['range']} - {p['range_kind']}")
        if "exact_range" in p: print(f"  probability  between {p['exact_range'][0]} and {p['exact_range'][1]} exactly - {p['ground']}")
    for e in q.get("epochs") or []:
        a = e.get("after") or {}
        print(f"  after {e['event']} ({', '.join(e['expires'])} expire): {a.get('verdict')} | lattice {a.get('lattice')}"
              + (f" | stable {a['stable']}" if a.get("stable") else "") + f" | {a.get('standing')}")
    for k in ("note", "CONTRADICTION"):
        if q.get(k): print(f"  {k}: {q[k]}")
    fn = q.get("functional")
    if fn:
        print(f"functional: {fn['text']}")
        print(f"  verdict      {fn['verdict']}" + (f" - {fn['note']}" if fn.get("note") else ""))
        if fn.get("classical"):
            print(f"  classical    from {fn['classical']['min']} to {fn['classical']['max']} over {fn['classical']['assignments']} assignments")
            qv = fn["quantum"]
            print("  quantum      " + (f"{qv['value']} exactly, in {qv['in']}" if "value" in qv else
                                       f"least value within {qv['min_within']}, greatest within {qv['max_within']}, over {qv['in']}"))
            print(f"  standing     {fn['standing']}")
    return r


if __name__ == "__main__":
    # python3 research/qz/qz_judge.py DOC.json [DOC2.json ...] [--json]   - a ZFL document (rows, claim) per file
    import json
    args = [a for a in sys.argv[1:] if a not in ("--json", "--next")]
    if not args:
        print("usage: python3 qz_judge.py DOC.json [...] [--json] [--next]   (a ZFL document: rows with observable / subspace, a claim;\n"
              "       --next: which one open question, once answered, settles the claim)")
        sys.exit(2)
    for path in args:
        with open(path, encoding="utf-8") as fh: d = json.load(fh)
        if "--json" in sys.argv:
            rr = run(d); print(json.dumps((rr.get("report") or {}).get("qz") if rr.get("ok") else {"refused": rr.get("issues")}, ensure_ascii=False, indent=1, default=str))
        else:
            show(d)
        if "--next" in sys.argv:
            nx = next_checks(d)
            if "--json" in sys.argv: print(json.dumps(nx, ensure_ascii=False, indent=1, default=str))
            elif nx.get("note"): print(f"  missing: {nx['note']}")
            else:
                print("  missing: " + (", ".join(nx["missing"]) + " - each settles the claim whatever its answer" if nx["missing"]
                                       else "no single open question settles the claim whatever its answer"))
                print(f"  open {nx['why_open']}")
                for e in nx["one"]:
                    print(f"    {e['row']}: holds -> {e['if_it_holds']}; fails -> {e['if_it_fails']}"
                          + (f"; chance it holds {e['chance_it_holds']}" if "chance_it_holds" in e else "")
                          + ("; DISTURBS what is settled" if "disturbs" in e else ""))
