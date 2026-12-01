# -*- coding: utf-8 -*-
"""stabilizer — Pauli questions on many qubits without matrices (2026-11-28, queue item H; written with AI).

The dense path of the QZ judge (subspace.py) carries a question as an exact subspace of C^(2^n): four qubits is its
limit by cost. For questions that are all PAULI STRINGS most of the lattice can be computed on the strings themselves
(Gottesman's stabilizer formalism): a Pauli string is two bit-rows and a phase, and what a set of settled answers
says together is an abelian group of signed strings. The cost is polynomial in the number of qubits.

WHAT IS COMPUTED HERE, and why it is the lattice's own answer:

  the knowledge      the meet of the settled literals. Two anticommuting strings share no +1 eigenvector (if Pv = v
                     and Qv = v then v = PQv = −QPv = −v), and a group that holds −1 has none: the meet is the zero
                     subspace (the document is INCONSISTENT). Otherwise it is the common +1 eigenspace of an abelian
                     group S, of dimension 2^(n − rank).
  a claim whose      Mutually commuting strings have common eigenspaces E_σ, one per assignment σ of ±1 to independent
  questions commute  generators of their group; every lattice value built from them by ¬, ∧, ∨ is the span of the E_σ
                     on which the claim, read as an ordinary Boolean function of the signs, is true (the E_σ are an
                     orthogonal decomposition: intersection, sum and complement act on the index sets).
  knowledge ≤ value  E_σ is orthogonal to the knowledge exactly when their two groups disagree in sign on a common
                     element (if g ∈ G_σ and −g ∈ S the projectors multiply to zero; if there is no such g the trace
                     of the product is positive). So the knowledge lies inside the claim's value iff the claim is
                     true on every σ that agrees with S on the common elements; inside its complement iff false on
                     every such σ. When the knowledge is one state, the Born probability is the share of agreeing σ
                     on which the claim is true (each agreeing E_σ carries the same weight).
  splitting          the knowledge of the claim's settled atoms splits along a string x iff x commutes with its
                     whole group (else both pieces are zero); the pieces are the group with x and with −x added.

  literals that      a claim that joins questions which do NOT commute is first rewritten (`reduce_claim`): a conjunction
  exclude each       whose literals cannot hold together (two of them anticommute, or their group holds −1) is the zero
  other              subspace; a disjunction whose negated literals cannot hold together is the whole space (2026-11-29). If what is left commutes, it is judged as above. So "the code space meets neither e
                     nor ¬e" - a code DETECTS the error e - is judged on any number of qubits.

NOT COMPUTED HERE: a claim whose non-commuting questions are not settled that way ((z ∧ w) ∨ x on six qubits, x against
z: no conjunction and no disjunction of it holds two literals that exclude each other): its lattice value is not a
union of common eigenspaces. Up to four qubits the dense path judges it; beyond, the judge refuses
and says so. Subspace questions stay on the dense path.

STANDING, said aloud. The four statements above are ARGUED here, not machine-checked: no Lean theorem covers this
module, and the certificates of qz_cert.py stop at three qubits. What is MEASURED (test_qz_judge.py, section 18):
on random Pauli documents of 1-3 qubits every layer of the report equals the dense path's (2026-11-28: 347 equal,
74 refused here for a non-commuting claim, 0 different; with the signs forgotten - the test's sabotage - 24 differ).
Cost, MEASURED on GHZ documents: 100 qubits 0.004 s, 1000 qubits 0.35 s.
"""
import itertools
from fractions import Fraction as Fr

MAX_CTX = 16           # independent generators among one claim's questions: 2^16 sign assignments are tried
MUTANT = {}            # TEST-ONLY sabotage: "no_sign" forgets the signs the knowledge fixes on common elements
                       # "reduce_flip": literals that exclude each other give the WRONG constant (reduce_claim)


def parse(obs):
    """a signed Pauli string -> (x, z, k): the operator i^k · X^x · Z^z (bit q = letter q); Y = i·X·Z"""
    s = obs.strip(); sign = -1 if s.startswith("-") else 1
    s = s[1:] if s[:1] in ("+", "-") else s                             # capitals only, one sign at most (as qz_guard.pauli)
    if not s or set(s) - set("IXYZ"): raise ValueError(f"not a Pauli string: {obs!r}")
    x = z = k = 0
    for q, ch in enumerate(s):
        if ch in "XY": x |= 1 << q
        if ch in "ZY": z |= 1 << q
        if ch == "Y": k += 1
    return (x, z, (k + (2 if sign < 0 else 0)) % 4), len(s)


def _pc(v): return bin(v).count("1")
def mul(p, q): return (p[0] ^ q[0], p[1] ^ q[1], (p[2] + q[2] + 2 * _pc(p[1] & q[0])) % 4)
def commute(p, q): return (_pc(p[0] & q[1]) + _pc(p[1] & q[0])) % 2 == 0
def neg(p): return (p[0], p[1], (p[2] + 2) % 4)


class Group:
    """the common +1 eigenspace of commuting signed Pauli strings, by a reduced basis of their group; `zero`: the
    strings have no common +1 eigenvector"""
    def __init__(self, n):
        self.n, self.basis, self.zero = n, [], False          # basis: [(pivot bit of x | z << n, string)]
    def copy(self):
        g = Group(self.n); g.basis, g.zero = list(self.basis), self.zero; return g
    def _vec(self, p): return p[0] | (p[1] << self.n)
    def reduce(self, p):
        for piv, b in self.basis:
            if (self._vec(p) >> piv) & 1: p = mul(p, b)
        return p
    def commutes(self, p): return all(commute(p, b) for _, b in self.basis)
    def sign_of(self, p):
        """+1 / −1 if p / −p is in the group, None if neither (p must commute with the group)"""
        r = self.reduce(p)
        if self._vec(r): return None
        if r[2] not in (0, 2): raise ValueError("a phase i in a group of commuting Hermitian strings: not possible")
        return 1 if r[2] == 0 else -1
    def add(self, p):
        """meet with the +1 eigenspace of p; returns self"""
        if self.zero: return self
        if not self.commutes(p): self.zero = True; return self      # anticommuting: no common +1 eigenvector
        s = self.sign_of(p)
        if s == 1: return self
        if s == -1: self.zero = True; return self
        r = self.reduce(p); v = self._vec(r); piv = (v & -v).bit_length() - 1
        self.basis = [(q, mul(b, r) if (self._vec(b) >> piv) & 1 else b) for q, b in self.basis] + [(piv, r)]
        return self
    @property
    def rank(self): return len(self.basis)


def splits(T, xs):
    """subspace.Space.splits on groups: T = (T ∧ x) ∨ (T ∧ ¬x), and both pieces split along the rest"""
    if T.zero or not xs: return True
    x, rest = xs[0], xs[1:]
    if not T.commutes(x): return False                               # both pieces are zero, T is not
    if T.sign_of(x) is not None: return splits(T, rest)              # one piece is T, the other zero
    return splits(T.copy().add(x), rest) and splits(T.copy().add(neg(x)), rest)


class Context:
    """the common eigenspaces of mutually commuting strings: independent generators, each atom as ± a product"""
    def __init__(self, n, named):
        """named: [(name, string)], mutually commuting (checked by the caller)"""
        self.n = n; self.gens = []; self.atom = {}                   # atom: name -> (sign, mask over the generators)
        basis = []                                                    # [(pivot, string, mask)]: string = Π gens[mask]
        vec = lambda p: p[0] | (p[1] << n)
        for name, p in named:
            r, m = p, 0
            for piv, b, bm in basis:
                if (vec(r) >> piv) & 1: r, m = mul(r, b), m ^ bm
            if vec(r) == 0:                                           # p = ± Π gens[m]
                if r[2] not in (0, 2): raise ValueError("a phase i among commuting Hermitian strings")
                self.atom[name] = (1 if r[2] == 0 else -1, m)
            else:
                g = len(self.gens); self.gens.append(p); self.atom[name] = (1, 1 << g)
                m |= 1 << g; v = vec(r); piv = (v & -v).bit_length() - 1
                basis = [(q, mul(b, r) if (vec(b) >> piv) & 1 else b, bm ^ m if (vec(b) >> piv) & 1 else bm)
                         for q, b, bm in basis] + [(piv, r, m)]
    def agreeing(self, K):
        """the sign assignments (bit i set = generator i shows −1) whose eigenspace is NOT orthogonal to the
        knowledge K: those that agree with K on every element common to the two groups"""
        m = len(self.gens); vecK = lambda p: K._vec(K.reduce(p))
        rows = [(vecK(g), 1 << i) for i, g in enumerate(self.gens)]  # residue modulo K, and which generators made it
        deps, piv = [], []
        for v, e in rows:
            for pv, pe in piv:
                if v & (pv & -pv): v, e = v ^ pv, e ^ pe
            if v: piv.append((v, e))
            else: deps.append(e)                                      # Π gens[e] lies in ±K
        cons = []
        for e in deps:
            g = (0, 0, 0)
            for i in range(m):
                if (e >> i) & 1: g = mul(g, self.gens[i])
            cons.append((e, 1 if MUTANT.get("no_sign") else K.sign_of(g)))
        return [s for s in range(1 << m) if all((-1) ** _pc(s & e) == t for e, t in cons)]
    def holds(self, name, s):
        sign, mask = self.atom[name]
        return sign * (-1) ** _pc(s & mask) == 1


def truth(f, env):
    """the claim as an ordinary Boolean function of its atoms (the kernel's connectives)"""
    if f is True or f is False: return f
    if isinstance(f, str): return env(f)
    op = f[0]
    if op == "not": return not truth(f[1], env)
    a, b = truth(f[1], env), truth(f[2], env)
    if op == "and": return a and b
    if op == "or": return a or b
    if op == "imp": return (not a) or b
    if op == "xor": return a != b
    if op == "xnor": return a == b
    if op == "nand": return not (a and b)
    if op == "nor": return not (a or b)
    raise ValueError(f"no lattice reading for {op!r}")


def atoms_of(f):
    if f is True or f is False: return set()
    if isinstance(f, str): return {f}
    return set().union(*[atoms_of(g) for g in f[1:]])


def reduce_claim(f, strings, n, hook=False):
    """THE PARTS OF A CLAIM THAT TWO ANTICOMMUTING QUESTIONS SETTLE (2026-11-29; the calibration E4 found that "the code
    space meets neither e nor ~e" - the statement that a code DETECTS an error - was refused on five qubits).

    Two anticommuting strings share no +1 vector (the header: Pv = v and Qv = v give v = −v), and a group of signed
    strings that holds −1 has none either. So in the lattice a conjunction whose LITERALS (a question, or its negation:
    the string with the other sign) cannot hold together is the zero subspace, whatever else it holds - ∧ is
    associative and commutative - and by De Morgan a disjunction whose negated literals cannot hold together is the
    whole space (for two anticommuting literals: two half-spaces that meet in zero span everything). "Cannot hold
    together" is the same test as for the settled answers of a document (`Group.zero`). With ¬0 = 1, x ∧ 1 = x,
    x ∨ 0 = x the claim is rewritten; every step is an identity of the lattice. -> the claim with those parts replaced by True / False (the other connectives
    are first written through ¬ ∧ ∨, as the lattice reads them: a → b = ¬a ∨ b, a ^ b = (a ∧ ¬b) ∨ (¬a ∧ b), ...).
    What is left may still join questions that do not commute: then the caller refuses, as before."""
    def lit(g):
        if isinstance(g, str): return strings[g]
        if isinstance(g, tuple) and g[0] == "not" and isinstance(g[1], str): return neg(strings[g[1]])
        return None

    def flat(g, op):
        return flat(g[1], op) + flat(g[2], op) if isinstance(g, tuple) and g[0] == op else [g]

    def go(g):
        if g is True or g is False or isinstance(g, str): return g
        op = g[0]
        if op == "not":
            h = go(g[1])
            if h is True or h is False: return not h
            return h[1] if isinstance(h, tuple) and h[0] == "not" else ("not", h)       # ¬¬x = x among subspaces
        a, b = g[1], g[2]
        if op == "imp":                                                # hook: the Sasaki reading ~p | (p & q) (qz_judge.Lattice.value)
            return go(("or", ("not", a), ("and", a, b) if hook else b))
        if op == "xor": return go(("or", ("and", a, ("not", b)), ("and", ("not", a), b)))
        if op == "xnor": return go(("or", ("and", a, b), ("and", ("not", a), ("not", b))))
        if op == "nand": return go(("not", ("and", a, b)))
        if op == "nor": return go(("not", ("or", a, b)))
        if op not in ("and", "or"): raise ValueError(f"no lattice reading for {op!r}")
        unit = op == "and"                                             # the constant that changes nothing: 1 for ∧, 0 for ∨
        kids = []
        for h in flat(g, op):
            h = go(h)
            for k in flat(h, op):                                      # a child that became a ∧ / ∨ of the same kind joins in
                if k is (not unit): return not unit                    # 0 in a conjunction, 1 in a disjunction
                if k is not unit: kids.append(k)
        G = Group(n)                                                   # the literals of a ∧ as they are; of a ∨, negated (De Morgan)
        for x in (lit(k) for k in kids):
            if x is not None: G.add(x if unit else neg(x))
        if G.zero: return unit if MUTANT.get("reduce_flip") else not unit
        if not kids: return unit
        out = kids[0]
        for k in kids[1:]: out = (op, out, k)
        return out
    return go(f)


def layers(n, strings, settled, cases, claim_atoms, settled_claim, dirty_claim, want_stable):
    """the lattice layers of a Pauli-only document.
    strings: name -> string; settled: [(name, True/False)] every settled question; cases: the claim with its ordinary
    atoms replaced (one formula per way); claim_atoms: the claim's questions; settled_claim / dirty_claim: its settled
    literals [(name, bool)] and its dirty questions.
    -> {"stop": (verdict, note)} or {"lat", "knowledge_dimension", "claim_dimension", "probs", "splits", "hook"}
    (hook: the Sasaki reading of the claim's ->, where it is another subspace than the kernel's reading; else None)"""
    K = Group(n)
    for a, yes in settled: K.add(strings[a] if yes else neg(strings[a]))
    if K.zero:
        return {"stop": ("INCONSISTENT", "the settled answers cannot hold together: no state gives all of them")}
    ps = [strings[a] for a in claim_atoms]
    hooked = None
    if not all(commute(p, q) for p, q in itertools.combinations(ps, 2)):
        # the parts that literals which exclude each other settle are settled first (reduce_claim); what is left is judged
        # if ITS questions commute. The claim's -> is read both ways (the kernel's ~p | q, and the Sasaki hook), as the
        # dense path does: where the two readings are different subspaces the second is reported beside the first.
        plain = [reduce_claim(c, strings, n) for c in cases]
        hooked = [reduce_claim(c, strings, n, hook=True) for c in cases]
        left = set().union(*[atoms_of(c) for c in plain + hooked])
        claim_atoms = [a for a in claim_atoms if a in left]
        ps = [strings[a] for a in claim_atoms]
        if not all(commute(p, q) for p, q in itertools.combinations(ps, 2)):
            return {"stop": ("REFUSED", f"{n} qubits and a claim that joins questions which do not commute with one "
                                        f"another: beyond four qubits such a claim is judged only where its literals that "
                                        f"exclude each other meet in one conjunction or one disjunction (their meet is zero, "
                                        f"their join everything) and what is left commutes (stabilizer formalism; the dense "
                                        f"lattice stops at four qubits)")}
        cases = plain
    C = Context(n, [(a, strings[a]) for a in claim_atoms]); m = len(C.gens)
    if m > MAX_CTX:
        return {"stop": ("REFUSED", f"{m} independent questions in one claim: at most {MAX_CTX}")}
    agree = C.agreeing(K)

    def read(cs):
        on = [[truth(c, lambda a, s=s: C.holds(a, s)) for s in agree] for c in cs]
        lat = "true" if all(all(v) for v in on) else "false" if not any(any(v) for v in on) else "undetermined"
        tables = [[truth(c, lambda a, s=s: C.holds(a, s)) for s in range(1 << m)] for c in cs]
        return {"lat": lat, "claim_dimension": sum(tables[0]) * 2 ** (n - m),
                "probs": [Fr(sum(v), len(agree)) for v in on] if K.rank == n else None, "tables": tables}
    got = read(cases)
    out = {"lat": got["lat"], "knowledge_dimension": 2 ** (n - K.rank), "claim_dimension": got["claim_dimension"],
           "probs": got["probs"], "splits": None, "hook": None}
    if hooked is not None:
        h = read(hooked)
        if h["tables"] != got["tables"]:                               # another subspace: the two readings part
            out["hook"] = {"lat": h["lat"], "claim_dimension": h["claim_dimension"], "probs": h["probs"]}
    if want_stable:
        T = Group(n)
        for a, yes in settled_claim: T.add(strings[a] if yes else neg(strings[a]))
        xs = [strings[a] for a in dirty_claim]
        out["splits"] = (any(splits(T, list(p)) for p in itertools.permutations(xs)) if len(xs) <= 4 else splits(T, xs))
    return out
