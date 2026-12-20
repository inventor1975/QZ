# -*- coding: utf-8 -*-
"""qz_scert — a certificate for the STABILIZER path of the QZ judge, checked by the Lean kernel (2026-11-29; written with AI).

qz_cert.py certifies the lattice verdict through integer matrices of dimension 2·2^n and stops at three qubits.
Here no matrix is written: a document whose questions are all Pauli strings is certified on the strings themselves,
for any number of qubits, through the kernel theory QZ27 (ZTL/lean: QZ27B the Kronecker product, QZ27P the strings
as matrices and their bit-row rule, QZ27A the algebra, QZ27S the verdict in the kernel's lattice QZ12.projLat).

WHAT THE CERTIFICATE SAYS, and nothing more:

    verdict true    Cert.verdict :  L.le (qe L val Know) (qe L val Claim)          "what is known ≤ the claim"
    verdict false   Cert.verdict :  L.le (qe L val Know) (L.neg (qe L val Claim))  "what is known ≤ the claim's negation"

  L is the kernel's lattice of all symmetric projections in dimension 2·2^n, `qe` its reading of a kernel formula,
  `Know` the conjunction of the settled answers (starting from the whole space), `val` the members of the strings.
  "Known ≤ claim" alone holds for a document whose knowledge is the zero subspace too. So every such certificate
  carries, since the kernel's QZ29 (the trace):

    Cert.consistent    :  ¬ L.le (qe L val Know) L.bot                        "what is known is not the zero subspace"
    Cert.not_opposite  :  ¬ L.le (qe L val Know) (L.neg (qe L val Claim))     (verdict true; for false: ¬ … ≤ the claim)

  and the verdict "undetermined" has its own certificate:

    Cert.undetermined  :  ¬ L.le (qe L val Know) (qe L val Claim) ∧ ¬ L.le (qe L val Know) (L.neg (qe L val Claim))

  A probability is not certified here. And none of this says "the claim is true of the state": a document is a set
  of declarations.

HOW (the judge's own criterion, stabilizer.py). The claim's questions commute. A COMMON ELEMENT is a string that is
a product of some of the claim's questions AND of some settled strings; the knowledge is fixed by its matrix, so it
lies below the lattice member "these questions' answers multiply to that sign". Below the meet of these members for a
basis of the common elements, the kernel checks on the 2^r rows of signs that the claim is true (or false).
Python finds the common elements (linear algebra over two elements) and multiplies bit-rows; the kernel repeats
every product by computation and accepts nothing on Python's word.

ORDER. In QZ27P the head of a string's list of letters is the LAST Kronecker factor, so the letters are written
last qubit first. With that the matrix of a string is EXACTLY the judge's own dense matrix (qz_judge.matrix: the
phase J = [[0, −1], [1, 0]] first, then the qubits in the order written) - MEASURED 2026-11-29 on 14 strings of 1-3
qubits by numpy (test_qz_scert.py, section 4), not proved in the kernel. Any one order for all the strings would give
a valid certificate; this one makes its members the dense path's members.

QUESTIONS THAT EXCLUDE EACH OTHER (2026-11-29, the kernel's QZ28). Two more certificates, written as steps of the
lattice's order along the claim's own tree, with ONE fact from the algebra - the meet of two members whose strings
anticommute is below ⊥ (or: a member fixed by a product of strings that is −1 is below ⊥):

    INCONSISTENT    Cert.verdict :  L.le (qe L val Know) L.bot               "what is known is the zero subspace"
    a claim that joins questions which do not commute, where `stabilizer.reduce_claim` settles it to a constant
                    Cert.verdict :  as above, true or false                   (e.g. "the code space meets neither e nor ¬e")

  For an inconsistent document ONLY the first is written: "known ≤ claim" would be accepted by the kernel for it as
  well, whatever the claim, and must not be shown beside a knowledge that is zero.

  Where the excluding parts do not settle the claim alone, what is left of it (each part that is everything replaced
  by ⊤, each part that is zero by ⊥) is a formula over questions that commute: it is certified on cells of signs as
  above, and joined to the claim by the order - known ≤ what is left ≤ the claim (or the same through the negation).

THE TRACE (2026-11-29, the kernel's QZ29). K = the product of the settled members, one after another. A settled
string that does not follow from the earlier ones HALVES the trace of the product: the writer finds a string D that
anticommutes with it and commutes with the earlier ones (linear algebra over two elements), the kernel checks D on
bit-rows. One that follows leaves the product as it is (it is fixed by that string's matrix). trc 1 ≠ 0, so trc K ≠ 0,
and K lies below what is known. For "undetermined": two rows of signs over the claim's questions that agree with what
is known, the claim true on one and false on the other; for each the matrix K·E (E: the questions answer that row)
has a trace that is not zero, followed question by question in the same way - also where a question of the claim
EXCLUDES a settled answer ("I know Z, I ask X"), where K·E is not a projection.

A claim that joins questions which do not commute and is "undetermined": its excluding parts are settled by the order,
what is left is equal to the claim in the lattice and is certified undetermined as above.

REFUSED: a question that is not a Pauli string; a claim whose questions still do not commute after its excluding
parts are settled (the judge refuses it as well); more than MAX_R independent questions.

Run:  python3 qz_scert.py DOC.json OUT.lean [--check]
"""
import itertools
import json
import os
import sys

import qz_judge as J
from qz_cert import Refused, read, kernel_check
from qz_guard import atoms

MAX_R = 12             # questions in one claim: the kernel checks 2^r rows of signs
MUTANT = {}            # TEST-ONLY sabotage; each must be stopped by the KERNEL, not here:
                       #   "ksign" a settled string's sign, "asign" a claim atom's sign, "mask" a common element
                       #   loses a question, "verdict" the other verdict is claimed;
                       #   "pair" (excluding certificates) a pair that COMMUTES is passed off as anticommuting
                       #   the trace (QZ29): "dcomm" the last string D commutes with its own string, "dprev" it anticommutes
                       #   with an earlier one too, "drop" the last settled string is left out of the chain, "dsub" a string
                       #   that follows is given too few factors; undetermined: "swap" one row for both halves, "dq" a D that
                       #   commutes with its question, "rowsign" a row that CONTRADICTS the knowledge passed off as agreeing
                       #   "force" the trace's block written for an INCONSISTENT document

LAT = "(QZ12.projLat F I l nd)"
RR = "(matAlg F l nd)"
B_, H_ = "{α : Type} (F : OF α) (I : QZ12.Inv F)", "{α : Type} (F : OF α) (I : QZ12.Inv F) (h1 : F.one ≠ F.zero)"


def parse(obs):
    """a signed Pauli string -> (minus, letters), a letter = (x, z): X (1,0), Z (0,1), Y (1,1), I (0,0)"""
    s = obs.strip(); minus = s.startswith("-"); s = s[1:] if s[:1] in "+-" else s
    if not s or set(s) - set("IXYZ"): raise Refused(f"not a Pauli string: {obs!r}")
    return minus, tuple((c in "XY", c in "ZY") for c in reversed(s))    # the LAST qubit first: see ORDER below


def triple(minus, letters):
    """the kernel's (a, b, letters): the matrix is i^(2a+b) times the letters X^x·Z^z, and Y = i·X·Z"""
    ny = sum(1 for x, z in letters if x and z)
    return (bool((ny // 2 + minus) % 2), bool(ny % 2), letters)


def mul(s, t):
    """the bit-row rule (QZ27P.R_mul)"""
    sg = sum(1 for (_, z), (x2, _) in zip(s[2], t[2]) if z and x2) % 2
    return (s[0] ^ t[0] ^ (s[1] and t[1]) ^ bool(sg), s[1] ^ t[1], tuple((x ^ x2, z ^ z2) for (x, z), (x2, z2) in zip(s[2], t[2])))


def commute(s, t):
    return sum(1 for (x, z), (x2, z2) in zip(s[2], t[2]) if (z and x2) != (x and z2)) % 2 == 0


def bits(letters):
    return [int(x) for x, _ in letters] + [int(z) for _, z in letters]


def null_basis(rows):
    """a basis of the combinations of `rows` (0/1 vectors) that sum to zero, as 0/1 masks over the rows"""
    n = len(rows); work = [(list(r), [int(i == j) for j in range(n)]) for i, r in enumerate(rows)]
    piv, out = [], []
    for vec, mask in work:
        for pv, pm, col in piv:
            if vec[col]: vec = [a ^ b for a, b in zip(vec, pv)]; mask = [a ^ b for a, b in zip(mask, pm)]
        if any(vec): piv.append((vec, mask, vec.index(1)))
        else: out.append(mask)
    return out


def solve(rows, rhs):
    """x over two elements with rows·x = rhs, or None"""
    m = [list(r) + [b] for r, b in zip(rows, rhs)]; n = len(rows[0]) if rows else 0; piv = []; r = 0
    for col in range(n):
        p = next((i for i in range(r, len(m)) if m[i][col]), None)
        if p is None: continue
        m[r], m[p] = m[p], m[r]
        for i in range(len(m)):
            if i != r and m[i][col]: m[i] = [a ^ b for a, b in zip(m[i], m[r])]
        piv.append(col); r += 1
    if any(row[-1] and not any(row[:-1]) for row in m): return None
    x = [0] * n
    for i, col in enumerate(piv): x[col] = m[i][-1]
    return x


def destabilizer(prev, t):
    """a string that ANTICOMMUTES with t and COMMUTES with every string of `prev`; None when t follows from them as a
    bit-row. The strings of `prev` need not commute with one another: the pairing is not degenerate."""
    sym = lambda u: [int(z) for _, z in u[2]] + [int(x) for x, _ in u[2]]      # the row that pairs with d = (x | z)
    n = len(t[2]); x = solve([sym(u) for u in prev] + [sym(t)], [0] * len(prev) + [1])
    if x is None: return None
    d = triple(False, tuple((bool(x[k]), bool(x[n + k])) for k in range(n)))
    assert not commute(d, t) and all(commute(d, u) for u in prev)              # the witness of independence, checked here too
    return d


def combination(prev, t):
    """the positions in `prev` of strings whose letters multiply to the letters of t; None when there are none"""
    if not prev: return [] if not any(bits(t[2])) else None
    cols = [bits(u[2]) for u in prev]; tgt = bits(t[2])
    x = solve([[col[p] for col in cols] for p in range(len(tgt))], tgt)
    return None if x is None else [m for m in range(len(prev)) if x[m]]


def build(doc):
    """-> the certificate as data; raises Refused"""
    if doc.get("evolution") is not None:
        raise Refused("the document has `evolution`: not certified by this writer (the stabilizer path); a small document is qz_ecert's")
    if doc.get("state") is not None: raise Refused("the document has `state` (a mixture): not certified yet")
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    qz = r["report"].get("qz") or {}
    incons = qz.get("verdict") == "INCONSISTENT"
    if not qz.get("lattice") and not incons: raise Refused(f"no lattice verdict to certify: {qz.get('note') or qz.get('verdict')}")
    verdict = "inconsistent" if incons else qz["lattice"]["verdict"]
    if verdict not in ("true", "false", "inconsistent", "undetermined"):
        raise Refused(f"the verdict '{verdict}' is not certified by the stabilizer certificate")
    rows, phi, obs = read(doc)
    if any(k != "pauli" for k, _ in obs.values()): raise Refused("a question that is not a Pauli string")
    used = sorted(set(atoms(phi)) | {a for a, x in rows.items() if a in obs and x.get("status") in ("verified", "refuted")})
    par = {a: parse(obs[a][1]) for a in used}
    n = len(par[used[0]][1])
    if any(len(p[1]) != n for p in par.values()): raise Refused("strings of different lengths")
    num = {a: k for k, a in enumerate(used)}
    apart = any(not commute(triple(*par[a]), triple(*par[b])) for a, b in itertools.combinations(sorted(set(atoms(phi))), 2))
    settled = [(a, rows[a].get("status") == "refuted") for a in sorted(rows)
               if a in num and rows[a].get("status") in ("verified", "refuted")]
    if verdict == "undetermined" and not apart:
        c = {"kind": "undet", "n": n, "used": used, "par": {a: triple(*par[a]) for a in used}, "raw": par, "num": num,
             "settled": settled, "phi": phi, "verdict": verdict, "claim": doc["claim"], "judge": qz.get("verdict"),
             "method": qz["lattice"].get("method") or "stabilizer formalism (stabilizer.py)"}
        c.update(_cells_data(phi, c))
        lean_undet(c)                                                  # what cannot be written is refused HERE, with its reason
        return c
    if incons or apart:
        # QUESTIONS THAT EXCLUDE EACH OTHER: the certificate is steps of the order (QZ28), not cells of signs
        if MUTANT.get("verdict") and not incons: verdict = {"true": "false", "false": "true"}[verdict]
        c = {"kind": "excl", "n": n, "used": used, "par": {a: triple(*par[a]) for a in used}, "raw": par, "num": num, "phi": phi,
                "settled": settled, "verdict": verdict, "claim": doc["claim"], "judge": qz.get("verdict"),
                "method": (qz.get("lattice") or {}).get("method") or "stabilizer formalism (stabilizer.py)",
                "qs": [], "common": []}
        lean_excl(c)                                                   # what cannot be written is refused HERE, with its reason
        return c
    c = {"kind": "cells", "n": n, "used": used, "par": {a: triple(*par[a]) for a in used}, "raw": par, "num": num,
         "settled": settled, "phi": phi, "verdict": verdict, "claim": doc["claim"], "judge": qz.get("verdict"),
         "method": qz["lattice"].get("method") or "dense lattice"}
    c.update(_cells_data(phi, c))
    if MUTANT.get("verdict"): c["verdict"] = {"true": "false", "false": "true"}[verdict]
    return c


def _atoms(f):
    if f is True or f is False: return set()
    if isinstance(f, str): return {f}
    return set().union(*[_atoms(g) for g in f[1:]])


def _know(c):
    """the settled answers, in the order of the names: the atom, whether it is refuted, its own string, the settled string"""
    know = []
    for a, refuted in c["settled"]:
        minus, letters = c["raw"][a]
        t = triple(minus != refuted, letters)
        if MUTANT.get("ksign") == a: t = (not t[0],) + t[1:]
        know.append({"atom": a, "neg": refuted, "own": triple(minus, letters), "t": t})
    return know


def _cells_data(phi, c):
    """what the certificate by CELLS OF SIGNS needs for the formula `phi` (the claim, or what is left of it after its
    excluding parts): its questions, its atoms as signed questions, the settled strings, the common elements.
    -> {"qs", "of", "know", "common"}; raises Refused"""
    par, num, n = c["raw"], c["num"], c["n"]
    qs, of = [], {}
    for a in sorted(_atoms(phi)):
        minus, letters = par[a]
        if MUTANT.get("asign") == a: minus = not minus
        if letters not in qs: qs.append(letters)
        of[a] = (qs.index(letters), minus)
    if len(qs) > MAX_R: raise Refused(f"{len(qs)} questions in the claim: up to {MAX_R}")
    Q = [triple(False, x) for x in qs]
    if any(not commute(s, t) for s, t in itertools.combinations(Q, 2)):
        raise Refused("the claim joins questions that do not commute")
    know = _know(c)
    common = []
    for mask in null_basis([bits(x) for x in qs] + [bits(k["t"][2]) for k in know]):
        A = [j for j in range(len(qs)) if mask[j]]; Bk = [j for j in range(len(know)) if mask[len(qs) + j]]
        tb = (False, False, tuple((False, False) for _ in range(n)))
        for j in Bk: tb = mul(tb, know[j]["t"])
        if not A:
            if tb[0]: raise Refused("the document is inconsistent (the settled strings multiply to −1)")
            continue
        ta = Q[A[0]]
        for j in A[1:]: ta = mul(ta, Q[j])
        assert ta[1:] == tb[1:], (ta, tb)
        if MUTANT.get("mask") and len(A) > 1 and not any(x.get("cut") for x in common):
            common.append({"A": A[:-1], "B": Bk, "flip": ta[0] != tb[0], "cut": True}); continue
        common.append({"A": A, "B": Bk, "flip": ta[0] != tb[0]})
    return {"qs": Q, "of": of, "know": know, "common": common}


# ---------------------------------------------------------------- the Lean text
def _b(x): return "true" if x else "false"
def _ls(letters): return "[" + ", ".join(f"({_b(x)}, {_b(z)})" for x, z in letters) + "]"
def _zs(s, t): return "[" + ", ".join(f"(({_b(x)}, {_b(z)}), ({_b(x2)}, {_b(z2)}))" for (x, z), (x2, z2) in zip(s[2], t[2])) + "]"
def _rf(t): return f"(Rf F {_b(t[0])} {_b(t[1])} {_ls(t[2])})"


def _fm(f, num):
    if f is True: return ".top"
    if f is False: return ".bot"
    if isinstance(f, str): return f"(.atom {num[f]})"
    op, a = f[0], [_fm(g, num) for g in f[1:]]
    if op == "not": return f"(.neg {a[0]})"
    if op in ("nand", "nor"): return f"(.neg (.{'conj' if op == 'nand' else 'disj'} {a[0]} {a[1]}))"
    return f"(.{ {'and': 'conj', 'or': 'disj', 'imp': 'imp', 'xor': 'xor', 'xnor': 'xnor'}[op] } {a[0]} {a[1]})"


def _tree(f, num):
    """the formula as the lattice reads it (QZ3.qe): atom / top / neg / meet / join"""
    if isinstance(f, str): return ("atom", num[f])
    op = f[0]
    if op == "not": return ("neg", _tree(f[1], num))
    a, b = _tree(f[1], num), _tree(f[2], num)
    if op == "and": return ("meet", a, b)
    if op == "or": return ("join", a, b)
    if op == "imp": return ("join", ("neg", a), b)
    if op == "xor": return ("join", ("meet", a, ("neg", b)), ("meet", ("neg", a), b))
    if op == "xnor": return ("join", ("meet", a, b), ("meet", ("neg", a), ("neg", b)))
    if op == "nand": return ("neg", ("meet", a, b))
    if op == "nor": return ("neg", ("join", a, b))
    raise Refused(f"no lattice reading for {op!r}")


def lean_excl(c):
    """THE CERTIFICATE BY THE ORDER (QZ28): every node of the claim (and of the knowledge) gets, where it can be had, a
    theorem "everything is below it" (up) or "it is below ⊥" (dn); the leaves of such proofs are the meets of two
    members whose strings anticommute, or a product of strings that is −1. The verdict is the root's theorem."""
    n, used, num, par = c["n"], c["used"], c["num"], c["par"]
    args = "F I h1"
    out = ["import QZ29", "import QOF", "import QZ13", "", "/-!",
           f"# A stabilizer certificate of the QZ judge, by the lattice's order (qz_scert.py; written with AI). {n} qubits, dimension {2 * 2 ** n}.", ""]
    if c["verdict"] == "inconsistent":
        out += ["The judge says INCONSISTENT: the settled answers cannot hold together.",
                "`Cert.verdict` says: what is known lies below ⊥ - it is the zero subspace.",
                "For such a document \"what is known ≤ the claim\" holds for EVERY claim; no certificate of a claim is written for it."]
    elif c["verdict"] == "undetermined":
        out += [f"The claim `{c['claim']}`: the judge says {c['judge']} (lattice verdict undetermined, by {c['method']}).",
                "The claim joins questions that do not commute. Its parts whose literals exclude each other are settled by the",
                "lattice's order (QZ28); what is left is a claim on questions that commute, EQUAL to the claim in the lattice.",
                "`Cert.undetermined` says: what is known lies below NEITHER the claim NOR its negation (the trace of K·E for two",
                "rows of signs over what is left - QZ29). It gives no probability; a document is a set of declarations."]
    else:
        out += [f"The claim `{c['claim']}`: the judge says {c['judge']} (lattice verdict {c['verdict']}, by {c['method']}).",
                "The claim joins questions that do not commute; its parts whose literals exclude each other settle it.",
                "`Cert.verdict` says: what is known lies below the claim" + ("" if c["verdict"] == "true" else "'s negation")
                + " in the kernel's lattice of projections.",
                *_said_trace(c)]
    out += ["-/", "", "namespace Cert", "open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W QZ28", ""]
    w = out.append
    t0 = par[used[0]]
    w(f"def l : List Nat := idx {_ls(t0[2])}"); w("theorem nd : NoDup l := idx_nodup _"); w("")
    for a in used:
        t = par[a]
        w(f"/-- `{a}` -/"); w(f"def A{num[a]} {H_} : QZ12.Proj F l nd := mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl")
    w(f"def val {H_} : Nat → QZ12.Proj F l nd")
    for a in used[1:]: w(f"  | {num[a]} => A{num[a]} {args}")
    w(f"  | _ => A0 {args}"); w("")
    tri = {num[a]: par[a] for a in used}
    names, count = {}, [0]

    def ex(node):
        """the node as a member of the lattice"""
        if node[0] == "atom": return f"(A{node[1]} {args})"
        if node[0] == "top": return f"{LAT}.top"
        return f"(N{names[id(node)]} {args})"

    def lit(node):
        """-> (the literal's string as the kernel holds it, the proof that its member has that matrix) or None"""
        if node[0] == "atom":
            t = tri[node[1]]
            return t, f"(has_mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl)"
        if node[0] == "neg" and node[1][0] == "atom":
            t = tri[node[1][1]]
            return ((not t[0], t[1], t[2]),
                    f"(has_congr F l nd (has_neg F I l nd (has_mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl)) (neg_str F l {_b(t[0])} (yS {_ls(t[2])}) {_ls(t[2])} rfl))")
        return None

    def hneg(t, has):
        """the negation of a literal: its string with the other sign"""
        return ((not t[0], t[1], t[2]),
                f"(has_congr F l nd (has_neg F I l nd {has}) (neg_str F l {_b(t[0])} (yS {_ls(t[2])}) {_ls(t[2])} rfl))")

    def anti(s, t):
        return f"(anti_str F l {_b(s[0])} (yS {_ls(s[2])}) {_b(t[0])} (yS {_ls(t[2])}) {_zs(s, t)} rfl rfl)"

    def leaves(node, op):
        """the leaves of the chain of `op` rooted here, each with the proof of its place in the order:
        meet: chain ≤ leaf;  join: leaf ≤ chain"""
        if node[0] != op: return [(node, None)]
        x, y = node[1], node[2]; got = []
        for child, law in ((x, "meet_le_l" if op == "meet" else "le_join_l"), (y, "meet_le_r" if op == "meet" else "le_join_r")):
            step = f"({LAT}.{law} {ex(x)} {ex(y)})"
            for leaf, pth in leaves(child, op):
                got.append((leaf, step if pth is None else
                            (f"({LAT}.le_trans {step} {pth})" if op == "meet" else f"({LAT}.le_trans {pth} {step})")))
        return got

    def tex(t):
        """a bound (a tree of atoms, ⊤, ⊥, ¬, ∧, ∨) as a member of the lattice"""
        if t[0] == "atom": return f"(A{t[1]} {args})"
        if t[0] in ("top", "bot"): return f"{LAT}.{t[0]}"
        if t[0] == "neg": return f"({LAT}.neg {tex(t[1])})"
        return f"({LAT}.{t[0]} {tex(t[1])} {tex(t[2])})"

    def prove(node):
        """-> {"up": name or None, "dn": name or None, "lo": (tree, proof of tree ≤ node), "hi": (tree, proof of node ≤ tree)};
        the theorems are written as it goes. The BOUNDS are for a claim that its excluding parts do not settle alone:
        a node that is everything is replaced by ⊤, one that is zero by ⊥, and what is left is a formula over
        questions that commute, below (lo) and above (hi) the node - in fact equal to it, but only one side is needed."""
        if node[0] == "atom":
            return {"up": None, "dn": None, "lo": (node, f"(le_self F I l nd {ex(node)})"), "hi": (node, f"(le_self F I l nd {ex(node)})")}
        if node[0] == "top":
            return {"up": f"(fun s => {LAT}.le_top s)", "dn": None,
                    "lo": (node, f"(le_self F I l nd {LAT}.top)"), "hi": (node, f"(le_self F I l nd {LAT}.top)")}
        kids = [prove(k) for k in node[1:]]
        count[0] += 1; k = count[0]; names[id(node)] = k
        body = (f"{LAT}.neg {ex(node[1])}" if node[0] == "neg" else f"{LAT}.{node[0]} {ex(node[1])} {ex(node[2])}")
        w(f"def N{k} {H_} : QZ12.Proj F l nd := {body}")
        up = dn = None
        U = lambda j: None if kids[j]["up"] is None else (f"({kids[j]['up']} s)" if kids[j]["up"].startswith("(fun") else f"(up{kids[j]['up']} {args} s)")
        D = lambda j: None if kids[j]["dn"] is None else f"(dn{kids[j]['dn']} {args})"
        if node[0] == "neg":
            if D(0): up = f"up_neg F I l nd {D(0)} s"
            if U(0): dn = f"down_neg F I l nd (fun s => {U(0)[1:-1]})"
        elif node[0] == "meet":
            if U(0) and U(1): up = f"{LAT}.le_meet {U(0)} {U(1)}"
            if D(0): dn = f"{LAT}.le_trans ({LAT}.meet_le_l {ex(node[1])} {ex(node[2])}) {D(0)}"
            elif D(1): dn = f"{LAT}.le_trans ({LAT}.meet_le_r {ex(node[1])} {ex(node[2])}) {D(1)}"
            else:
                ls = [(lit(leaf), pth) for leaf, pth in leaves(node, "meet") if lit(leaf)]
                pair = next((((s, hs), ps, (t, ht), pt) for i, ((s, hs), ps) in enumerate(ls) for (t, ht), pt in ls[i + 1:]
                             if commute(s, t) == bool(MUTANT.get("pair"))), None)
                if pair:
                    (s, hs), ps, (t, ht), pt = pair
                    dn = f"{LAT}.le_trans ({LAT}.le_meet {ps} {pt}) (meet_bot F I l nd {hs} {ht} {anti(s, t)})"
                elif ls and not MUTANT.get("pair"):
                    for mask in null_basis([bits(t[2]) for (t, _), _ in ls]):
                        pick = [ls[i] for i in range(len(ls)) if mask[i]]
                        cur = pick[0][0][0]; steps = [f"have fk := fix_of_le F I l nd {pick[0][0][1]} {pick[0][1]}"]
                        for (t, ht), pt in pick[1:]:
                            steps.append(f"have fk := fix_congr F l nd (fix_mul F l nd fk (fix_of_le F I l nd {ht} {pt})) "
                                         f"(mul_str F l {_b(cur[0])} {_b(cur[1])} {_b(t[0])} {_b(t[1])} {_zs(cur, t)} rfl)")
                            cur = mul(cur, t)
                        if cur[0] and not cur[1] and not any(x or z for x, z in cur[2]):
                            steps.append(f"exact below_bot_of_minus F I l nd fk (minus_one_str F l {_ls(cur[2])} rfl ⟨"
                                         + ", ".join(["rfl"] * n + ["trivial"]) + "⟩)")
                            dn = "by\n  " + "\n  ".join(steps); break
        else:
            if U(0): up = f"{LAT}.le_trans {U(0)} ({LAT}.le_join_l {ex(node[1])} {ex(node[2])})"
            elif U(1): up = f"{LAT}.le_trans {U(1)} ({LAT}.le_join_r {ex(node[1])} {ex(node[2])})"
            else:
                ls = [(lit(leaf), pth) for leaf, pth in leaves(node, "join") if lit(leaf)]
                pair = next((((s, hs), ps, (t, ht), pt) for i, ((s, hs), ps) in enumerate(ls) for (t, ht), pt in ls[i + 1:]
                             if commute(s, t) == bool(MUTANT.get("pair"))), None)
                if pair:
                    (s, hs), ps, (t, ht), pt = pair
                    (s2, hs2), (t2, ht2) = hneg(s, hs), hneg(t, ht)
                    up = (f"{LAT}.le_trans (up_join_excl F I l nd (meet_bot F I l nd {hs2} {ht2} {anti(s2, t2)}) s) "
                          f"({LAT}.join_le {ps} {pt})")
                elif ls and not MUTANT.get("pair"):
                    # NO PAIR ANTICOMMUTES, BUT THE NEGATIONS MULTIPLY TO −1 (z ∨ ¬z; a ∨ b ∨ c with c = a·b): the meet M of
                    # the negated literals is fixed by that product, so M ≤ ⊥; ¬(the join) ≤ M; hence the join is everything
                    lv = [(leaf, pth) for leaf, pth in leaves(node, "join") if lit(leaf)]
                    ng = [hneg(*lit(leaf)) for leaf, _ in lv]
                    for mask in null_basis([bits(t[2]) for t, _ in ng]):
                        ix_ = [i for i in range(len(ng)) if mask[i]]
                        cur = ng[ix_[0]][0]
                        for i in ix_[1:]: cur = mul(cur, ng[i][0])
                        if len(ix_) < 2 or not (cur[0] and not cur[1] and not any(x or z for x, z in cur[2])): continue
                        nx = [f"({LAT}.neg {ex(lv[i][0])})" for i in ix_]
                        E = [None] * len(nx); E[-1] = nx[-1]
                        for i in range(len(nx) - 2, -1, -1): E[i] = f"({LAT}.meet {nx[i]} {E[i + 1]})"
                        def below(i):                                  # M = E[0] ≤ nx[i]
                            term = f"({LAT}.meet_le_l {nx[i]} {E[i + 1]})" if i < len(nx) - 1 else None
                            for j in range(i - 1, -1, -1):
                                step = f"({LAT}.meet_le_r {nx[j]} {E[j + 1]})"
                                term = step if term is None else f"({LAT}.le_trans {step} {term})"
                            return term
                        cur = ng[ix_[0]][0]; steps = [f"have fk := fix_of_le F I l nd {ng[ix_[0]][1]} {below(0)}"]
                        for pos, i in enumerate(ix_[1:], 1):
                            t, ht = ng[i]
                            steps.append(f"have fk := fix_congr F l nd (fix_mul F l nd fk (fix_of_le F I l nd {ht} {below(pos)})) "
                                         f"(mul_str F l {_b(cur[0])} {_b(cur[1])} {_b(t[0])} {_b(t[1])} {_zs(cur, t)} rfl)")
                            cur = mul(cur, t)
                        steps.append(f"have d := below_bot_of_minus F I l nd fk (minus_one_str F l {_ls(cur[2])} rfl ⟨"
                                     + ", ".join(["rfl"] * n + ["trivial"]) + "⟩)")
                        am = f"({LAT}.anti {lv[ix_[-1]][1]})"
                        for i in reversed(ix_[:-1]): am = f"({LAT}.le_meet ({LAT}.anti {lv[i][1]}) {am})"
                        steps.append(f"exact {LAT}.le_trans ({LAT}.le_trans (up_neg F I l nd d s) ({LAT}.anti {am})) (nn_le F I l nd (N{k} {args}))")
                        up = "by\n  " + "\n  ".join(steps); break
            if D(0) and D(1): dn = f"{LAT}.join_le {D(0)} {D(1)}"
        if up: w(f"theorem up{k} {H_} (s : QZ12.Proj F l nd) : {LAT}.le s (N{k} {args}) :=\n  {up}")
        if dn: w(f"theorem dn{k} {H_} : {LAT}.le (N{k} {args}) {LAT}.bot :=" + (f" {dn}" if dn.startswith("by") else f"\n  {dn}"))
        me = f"(N{k} {args})"
        if up:
            lo, hi = (("top",), f"(up{k} {args} {LAT}.top)"), (("top",), f"({LAT}.le_top {me})")
        elif dn:
            lo = (("bot",), f"(show {LAT}.le {LAT}.bot {me} from ⟨QZ27A.zero_mul (matAlg F l nd) _, QZ27A.mul_zero (matAlg F l nd) _⟩)")
            hi = (("bot",), f"(dn{k} {args})")
        elif node[0] == "neg":
            lo = (("neg", kids[0]["hi"][0]), f"({LAT}.anti {kids[0]['hi'][1]})")
            hi = (("neg", kids[0]["lo"][0]), f"({LAT}.anti {kids[0]['lo'][1]})")
        else:
            (lx, px), (ly, py) = kids[0]["lo"], kids[1]["lo"]; (hx, qx), (hy, qy) = kids[0]["hi"], kids[1]["hi"]
            X, Y = ex(node[1]), ex(node[2])
            if node[0] == "meet":
                lo = (("meet", lx, ly), f"({LAT}.le_meet ({LAT}.le_trans ({LAT}.meet_le_l {tex(lx)} {tex(ly)}) {px}) "
                                        f"({LAT}.le_trans ({LAT}.meet_le_r {tex(lx)} {tex(ly)}) {py}))")
                hi = (("meet", hx, hy), f"({LAT}.le_meet ({LAT}.le_trans ({LAT}.meet_le_l {X} {Y}) {qx}) "
                                        f"({LAT}.le_trans ({LAT}.meet_le_r {X} {Y}) {qy}))")
            else:
                lo = (("join", lx, ly), f"({LAT}.join_le ({LAT}.le_trans {px} ({LAT}.le_join_l {X} {Y})) "
                                        f"({LAT}.le_trans {py} ({LAT}.le_join_r {X} {Y})))")
                hi = (("join", hx, hy), f"({LAT}.join_le ({LAT}.le_trans {qx} ({LAT}.le_join_l {tex(hx)} {tex(hy)})) "
                                        f"({LAT}.le_trans {qy} ({LAT}.le_join_r {tex(hx)} {tex(hy)})))")
        return {"up": str(k) if up else None, "dn": str(k) if dn else None, "lo": lo, "hi": hi}

    kf, kt = ".top", ("top",)
    for a, refuted in c["settled"]:
        kf = f"(.conj {kf} " + (f"(.neg (.atom {num[a]}))" if refuted else f"(.atom {num[a]})") + ")"
        kt = ("meet", kt, ("neg", ("atom", num[a])) if refuted else ("atom", num[a]))
    w("/-- what is known: the settled answers, starting from the whole space -/"); w(f"def Know : V.Fm := {kf}")
    if c["verdict"] == "inconsistent":
        w("")
        got = prove(kt)
        if not got["dn"]: raise Refused("the settled strings exclude each other in a way this certificate does not follow yet")
        w(""); w("/-- THE VERDICT INCONSISTENT: what is known is below ⊥ - the zero subspace -/")
        w(f"theorem verdict {H_} : {LAT}.le (qe {LAT} (val {args}) Know) {LAT}.bot := dn{got['dn']} {args}")
    else:
        w(f"/-- the claim `{c['claim']}` -/"); w(f"def Claim : V.Fm := {_fm(c['phi'], num)}"); w("")
        got = prove(_tree(c["phi"], num))
        name_of = {v: a for a, v in num.items()}
        def judge(t):
            if t[0] == "atom": return name_of[t[1]]
            if t[0] in ("top", "bot"): return t[0] == "top"
            if t[0] == "neg": return ("not", judge(t[1]))
            return ("and" if t[0] == "meet" else "or", judge(t[1]), judge(t[2]))
        if c["verdict"] == "undetermined":
            # WHAT IS LEFT IS THE CLAIM, IN THE LATTICE (below it and above it); it is undetermined on rows of signs (QZ29)
            (rl, bl), (rh, bh) = got["lo"], got["hi"]
            if rl != rh: raise Refused("the claim joins questions that do not commute, and what is left of it below and above differ")
            phi2 = judge(rl)
            if phi2 is True or phi2 is False: raise Refused("what is left of the claim is a constant, and the judge says 'undetermined'")
            try:
                c2 = dict(c, phi=phi2, **_cells_data(phi2, c))
            except Refused as e:
                raise Refused(f"the claim joins questions that do not commute, and its excluding parts do not settle it far enough: what is left - {e}")
            w(""); w("/-! ### what is left of the claim once its excluding parts are settled: undetermined on rows of signs -/"); w("")
            _cells_body(c2, w, args, claim="Rest", part="questions",
                        said="what is left: the claim with every part that is everything replaced by ⊤ and every part that is zero by ⊥ - "
                             "a formula BELOW the claim and ABOVE it")
            _undet_body(c2, w, args, claim="Rest", name="undetermined_rest", said="what is left is undetermined")
            kn, cl = f"(qe {LAT} (val {args}) Know)", f"(qe {LAT} (val {args}) Claim)"
            w(""); w("/-- THE VERDICT undetermined: the claim lies below what is left and above it, and that is undetermined -/")
            w(f"theorem undetermined {H_} : ¬ {LAT}.le {kn} {cl} ∧ ¬ {LAT}.le {kn} ({LAT}.neg {cl}) :=\n"
              f"  ⟨fun h => (undetermined_rest {args}).1 ({LAT}.le_trans h {bh}),\n"
              f"   fun h => (undetermined_rest {args}).2 ({LAT}.le_trans h ({LAT}.anti {bl}))⟩")
            w("end Cert"); w(""); w("#print axioms Cert.consistent"); w("#print axioms Cert.undetermined")
            return "\n".join(out) + "\n"
        want = "up" if c["verdict"] == "true" else "dn"
        if not got[want] and MUTANT.get("verdict") and got["dn" if want == "up" else "up"]:
            want = "dn" if want == "up" else "up"                      # TEST-ONLY: the other verdict's proof under this statement
        if not got[want]:
            # WHAT IS LEFT IS READ ON CELLS OF SIGNS (QZ27) AND JOINED: for a verdict true a formula BELOW the claim is
            # enough (known ≤ it ≤ the claim), for a verdict false one ABOVE it (known ≤ ¬it ≤ ¬the claim)
            rest, bridge = got["lo"] if c["verdict"] == "true" else got["hi"]
            phi2 = judge(rest)
            try:
                c2 = dict(c, phi=phi2, **_cells_data(phi2, c))
            except Refused as e:
                raise Refused(f"the claim joins questions that do not commute, and its excluding parts do not settle it far enough: what is left - {e}")
            w(""); w("/-! ### what is left of the claim once its excluding parts are settled: read on cells of signs -/"); w("")
            _cells_body(c2, w, args, claim="Rest", verdict="verdict_rest", define_know=False,
                        said="what is left: the claim with every part that is everything replaced by ⊤ and every part that is zero by ⊥ - "
                             + ("a formula BELOW the claim" if c["verdict"] == "true" else "a formula ABOVE the claim"))
            w("")
            kn, cl = f"(qe {LAT} (val {args}) Know)", f"(qe {LAT} (val {args}) Claim)"
            if c["verdict"] == "true":
                w("/-- THE VERDICT true: what is known is below what is left, and that is below the claim -/")
                w(f"theorem verdict {H_} : {LAT}.le {kn} {cl} :=\n  {LAT}.le_trans (verdict_rest {args}) {bridge}")
            else:
                w("/-- THE VERDICT false: what is known is below the negation of what is left, and that is below the claim's negation -/")
                w(f"theorem verdict {H_} : {LAT}.le {kn} ({LAT}.neg {cl}) :=\n  {LAT}.le_trans (verdict_rest {args}) ({LAT}.anti {bridge})")
            _finish(c, w, args)
            return "\n".join(out) + "\n"
        w("")
        kn, cl = f"(qe {LAT} (val {args}) Know)", f"(qe {LAT} (val {args}) Claim)"
        if c["verdict"] == "true":
            w("/-- THE VERDICT true: the claim is above everything - above what is known too -/")
            w(f"theorem verdict {H_} : {LAT}.le {kn} {cl} := " + (f"up{got['up']} {args} {kn}" if want == "up" else f"up_neg F I l nd (dn{got['dn']} {args}) {kn}"))
        else:
            w("/-- THE VERDICT false: the claim is below ⊥, so its negation is above everything - above what is known too -/")
            w(f"theorem verdict {H_} : {LAT}.le {kn} ({LAT}.neg {cl}) := " + (f"up_neg F I l nd (dn{got['dn']} {args}) {kn}" if want == "dn" else f"up{got['up']} {args} {kn}"))
    _finish(c, w, args)
    return "\n".join(out) + "\n"


def _said_trace(c):
    return ["`Cert.consistent` says: what is known is NOT the zero subspace (the kernel's QZ29: each settled string that does",
            "not follow from the earlier ones halves a trace; the trace of the whole space is not zero).",
            "`Cert.not_opposite` says: so what is known does NOT lie below the claim" + ("'s negation" if c["verdict"] == "true" else "")
            + " - the verdict is not vacuous.",
            "It is still not \"the claim is true of the state\": a document is a set of declarations."]


def _finish(c, w, args):
    """the trace's block (for a document that is not inconsistent), the end of the namespace, what the kernel must print"""
    if c["verdict"] != "inconsistent": _cons_block(c, w, args)
    elif MUTANT.get("force"): _cons_block(c, w, args, tail=False)      # TEST-ONLY: "not zero" claimed of an inconsistent document
    w("end Cert"); w(""); w("#print axioms Cert.verdict")
    if c["verdict"] != "inconsistent": w("#print axioms Cert.consistent"); w("#print axioms Cert.not_opposite")
    elif MUTANT.get("force"): w("#print axioms Cert.consistent")


def lean(c):
    if c.get("kind") == "excl": return lean_excl(c)
    if c.get("kind") == "undet": return lean_undet(c)
    n, used, num = c["n"], c["used"], c["num"]
    out = ["import QZ29", "import QOF", "import QZ13", "", "/-!",
           f"# A stabilizer certificate of the QZ judge (qz_scert.py; written with AI). {n} qubits, dimension {2 * 2 ** n}.", "",
           f"The claim `{c['claim']}`: the judge says {c['judge']} (lattice verdict {c['verdict']}, by {c['method']}).",
           "`Cert.verdict` says: what is known lies below the claim" + ("" if c["verdict"] == "true" else "'s negation")
           + " in the kernel's lattice of projections.",
           *_said_trace(c), "-/", "",
           "namespace Cert", "open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W", ""]
    w = out.append
    args = "F I h1"
    w(f"def l : List Nat := idx {_ls(c['par'][used[0]][2])}"); w(f"theorem nd : NoDup l := idx_nodup _"); w("")
    for a in used:
        t = c["par"][a]
        w(f"/-- `{a}` -/"); w(f"def A{num[a]} {H_} : QZ12.Proj F l nd := mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl")
    w(f"def val {H_} : Nat → QZ12.Proj F l nd")
    for a in used[1:]: w(f"  | {num[a]} => A{num[a]} {args}")
    w(f"  | _ => A0 {args}"); w("")
    _cells_body(c, w, args)
    _finish(c, w, args)
    return "\n".join(out) + "\n"


def _cells_body(c, w, args, claim="Claim", verdict="verdict", define_know=True, said=None, part="all"):
    """THE CERTIFICATE BY CELLS OF SIGNS (QZ27) for the formula c["phi"], written into a file whose members A_n and `val`
    stand already: its questions, their commutation, the atoms tied to them, the knowledge fixed by the settled strings,
    the common elements, and the theorem `verdict` about the formula named `claim`."""
    n, used, num, Q, know, common = c["n"], c["used"], c["num"], c["qs"], c["know"], c["common"]
    for j, t in enumerate(Q):
        w(f"def Q{j} {H_} : QZ12.Proj F l nd := mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl")
    w(f"def ps {H_} : List (Mat α) := [" + ", ".join(f"(Q{j} {args}).1" for j in range(len(Q))) + "]")
    w("/-- the claim's questions are projections that commute with one another (the strings commute as bit-rows) -/")
    parts = []
    for j in range(len(Q)):
        cw = [f"P_comm F I l nd (comm_str F l {_b(Q[j][0])} {_b(Q[j][1])} {_b(Q[k][0])} {_b(Q[k][1])} {_zs(Q[j], Q[k])} rfl rfl)"
              for k in range(j + 1, len(Q))]
        parts.append(f"(Q{j} {args}).2.pr, " + ("⟨" + ", ".join(cw + ["trivial"]) + "⟩" if cw else "trivial"))
    w(f"theorem qs {H_} : Qs (matAlg F l nd) (ps {args}) :=\n  " + ("⟨" + ",\n   ".join(parts) + ", trivial⟩" if parts else "trivial"))
    RD = f"Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps {args})"
    for j in range(len(Q)):
        w(f"theorem rq{j} {H_} : {RD} (Q{j} {args}) (fun bs => nth bs {j}) := rq F I l nd (ps {args}) {j} (Q{j} {args}) rfl")
    w("")
    # the claim, its atoms tied to the questions
    w(f"/-- {said or 'the claim `' + c['claim'] + '`'} -/"); w(f"def {claim} : V.Fm := {_fm(c['phi'], num)}")
    w("def ix : Nat → Nat × Bool")
    for a, (j, minus) in sorted(c["of"].items(), key=lambda x: num[x[0]]): w(f"  | {num[a]} => ({j}, {_b(minus)})")
    w("  | _ => (0, false)")
    def tied(f):
        if f is True or f is False: return "trivial"
        if isinstance(f, str):
            j, minus = c["of"][f]; t = Q[j]
            if not minus: return f"rq{j} {args}"
            return (f"reads_flip F I l nd (qs {args}) (has_mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl) (rq{j} {args}) "
                    f"(has_congr F l nd (has_mem F I l nd h1 {_b(not t[0])} {_ls(t[2])} rfl) "
                    f"(ms l (neg_str F l {_b(t[0])} {_b(t[1])} {_ls(t[2])} rfl)))")
        if f[0] == "not": return tied(f[1])
        return f"⟨{tied(f[1])}, {tied(f[2])}⟩"
    w(f"theorem tied {H_} : Tied (matAlg F l nd) (QZ12.projRep F I l nd) (ps {args}) (val {args}) ix {claim} :=\n  {tied(c['phi'])}")
    w("")
    if part == "questions": return                                     # the questions and the claim tied to them, nothing more
    # the knowledge
    kf = ".top"
    for k in know: kf = f"(.conj {kf} " + (f"(.neg (.atom {num[k['atom']]}))" if k["neg"] else f"(.atom {num[k['atom']]})") + ")"
    if define_know:
        w("/-- what is known: the settled answers, starting from the whole space -/"); w(f"def Know : V.Fm := {kf}")
    w(f"def Kn {H_} : QZ12.Proj F l nd := qe {LAT} (val {args}) Know")
    for i, k in enumerate(know):
        le = f"{LAT}.meet_le_r _ _"
        for _ in range(len(know) - 1 - i): le = f"{LAT}.le_trans ({LAT}.meet_le_l _ _) ({le})"
        o = k["own"]; has = f"has_mem F I l nd h1 {_b(o[0])} {_ls(o[2])} rfl"
        if k["neg"]: has = f"has_congr F l nd (has_neg F I l nd ({has})) (neg_str F l {_b(o[0])} {_b(o[1])} {_ls(o[2])} rfl)"
        w(f"/-- the knowledge is fixed by the matrix of the settled string of `{k['atom']}` -/")
        w(f"theorem fk{i} {H_} : Fix F l (Kn {args}).1 {_rf(k['t'])} :=\n  fix_of_le F I l nd ({has}) ({le})")
    w("")
    # the common elements
    zs, fs = [], []
    for t, ce in enumerate(common):
        A, Bk = ce["A"], ce["B"]
        Z, f, cur = f"(Q{A[0]} {args})", f"nth bs {A[0]}", Q[A[0]]
        steps = [f"have hz := has_mem F I l nd h1 {_b(cur[0])} {_ls(cur[2])} rfl", f"have rz := rq{A[0]} {args}"]
        for j in A[1:]:
            nxt = mul(cur, Q[j])
            steps.append(f"have hz := has_congr F l nd (same_has F I l nd (qs {args}) hz rz (has_mem F I l nd h1 {_b(Q[j][0])} "
                         f"{_ls(Q[j][2])} rfl) (rq{j} {args})) (mul_str F l {_b(cur[0])} {_b(cur[1])} {_b(Q[j][0])} {_b(Q[j][1])} {_zs(cur, Q[j])} rfl)")
            steps.append(f"have rz := same_reads F I l nd (qs {args}) rz (rq{j} {args})")
            Z = f"(same {LAT} {Z} (Q{j} {args}))"; f = f"((({f}) && nth bs {j}) || (!({f}) && !nth bs {j}))"; cur = nxt
        if Bk:
            kt = know[Bk[0]]["t"]; steps.append(f"have fk := fk{Bk[0]} {args}")
            for j in Bk[1:]:
                steps.append(f"have fk := fix_congr F l nd (fix_mul F l nd fk (fk{j} {args})) (mul_str F l {_b(kt[0])} {_b(kt[1])} "
                             f"{_b(know[j]['t'][0])} {_b(know[j]['t'][1])} {_zs(kt, know[j]['t'])} rfl)")
                kt = mul(kt, know[j]["t"])
        else:
            steps.append(f"have fk := fixI F l nd (Kn {args}).1 {_ls(cur[2])} rfl ⟨" + ", ".join(["rfl"] * n + ["trivial"]) + "⟩")
        if ce["flip"]:
            steps.append(f"have hz := has_congr F l nd (has_neg F I l nd hz) (neg_str F l {_b(cur[0])} {_b(cur[1])} {_ls(cur[2])} rfl)")
            steps.append(f"have rz := rneg F I l nd (qs {args}) rz")
            Z = f"({LAT}.neg {Z})"; f = f"(!({f}))"
        steps.append(f"exact ⟨le_of_has F I l nd hz fk, rz⟩")
        w(f"/-- a common element: the product of the claim's questions {A} is the product of the settled strings {Bk}"
          + (", with the opposite sign" if ce["flip"] else "") + " -/")
        w(f"theorem ce{t} {H_} : {LAT}.le (Kn {args}) {Z} ∧ {RD} {Z} (fun bs => {f}) := by\n  " + "\n  ".join(steps))
        zs.append((Z, f, f"ce{t} {args}"))
    if not zs:
        Zall, fall = f"{LAT}.top", "true"
        below = f"⟨{LAT}.le_top _, rtop F I l nd (ps {args})⟩"
    else:
        Zall, fall, below = zs[-1][0], zs[-1][1], f"⟨({zs[-1][2]}).1, ({zs[-1][2]}).2⟩"
        for Z, f, _ in reversed(zs[:-1]):
            Zall, fall = f"({LAT}.meet {Z} {Zall})", f"(({f}) && ({fall}))"
    w("/-- the knowledge lies below the member that reads \"the row of signs agrees with every common element\" -/")
    if len(zs) > 1:
        body = [f"have r := ce{len(zs) - 1} {args}"]
        for t in range(len(zs) - 2, -1, -1):
            body.append(f"have r := And.intro ({LAT}.le_meet (ce{t} {args}).1 r.1) (rmeet F I l nd (qs {args}) (ce{t} {args}).2 r.2)")
        body.append("exact r")
        w(f"theorem below {H_} : {LAT}.le (Kn {args}) {Zall} ∧ {RD} {Zall} (fun bs => {fall}) := by\n  " + "\n  ".join(body))
    else:
        w(f"theorem below {H_} : {LAT}.le (Kn {args}) {Zall} ∧ {RD} {Zall} (fun bs => {fall}) :=\n  {below}")
    w("")
    tgt = f"(qe {LAT} (val {args}) {claim})"
    if c["verdict"] == "true":
        w(f"/-- {'THE VERDICT true' if verdict == 'verdict' else 'for what is left of the claim'}: in the kernel's lattice of projections, what is known is below it -/")
        w(f"theorem {verdict} {H_} : {LAT}.le (qe {LAT} (val {args}) Know) {tgt} :=\n"
          f"  verdict_true F I l nd (qs {args}) (val {args}) ix {claim} (tied {args}) (below {args}).1 (below {args}).2 rfl")
    else:
        w(f"/-- {'THE VERDICT false' if verdict == 'verdict' else 'for what is left of the claim'}: in the kernel's lattice of projections, what is known is below its negation -/")
        w(f"theorem {verdict} {H_} : {LAT}.le (qe {LAT} (val {args}) Know) ({LAT}.neg {tgt}) :=\n"
          f"  verdict_false F I l nd (qs {args}) (val {args}) ix {claim} (tied {args}) (below {args}).1 (below {args}).2 rfl")


# ---------------------------------------------------------------- the trace (QZ29)
def _cons_block(c, w, args, tail=True):
    """THE KNOWLEDGE IS NOT THE ZERO SUBSPACE. Written into a file whose members A_n, `val`, `Know` (and, with `tail`,
    `Claim` and the theorem `verdict`) stand already: the settled members hs_i, the products K_k with their traces t_k,
    the meets M_j with "K ≤ M_j" (b_j), then `consistent` and `not_opposite`.
    -> {"kc", "r", "chain", "ts"}: the number of the last product, of the settled answers, the positions of the settled
    strings in the product, the settled strings. Raises Refused."""
    know = _know(c); num = c["num"]; r = len(know); n = c["n"]
    ts = [k["t"] for k in know]
    w(""); w("/-! ### what is known is NOT the zero subspace (QZ29): one settled string after another halves the trace -/"); w("")
    Z = []
    for i, k in enumerate(know):
        A = f"(A{num[k['atom']]} {args})"; o = k["own"]
        has = f"has_mem F I l nd h1 {_b(o[0])} {_ls(o[2])} rfl"
        if k["neg"]:
            has = f"has_congr F l nd (has_neg F I l nd ({has})) (neg_str F l {_b(o[0])} {_b(o[1])} {_ls(o[2])} rfl)"; A = f"({LAT}.neg {A})"
        Z.append(A)
        w(f"/-- the settled answer `{'~' if k['neg'] else ''}{k['atom']}` is the member of its string -/")
        w(f"theorem hs{i} {H_} : Has F l nd {A} {_rf(k['t'])} := {has}")
    Kn = lambda k: f"(K{k} {args})" if k else f"{LAT}.top"
    Mn = lambda j: f"(M{j} {args})" if j else f"{LAT}.top"
    bn = lambda j: f"(b{j} {args})" if j else f"({LAT}.le_top _)"
    w("/-- the whole space has a trace that is not zero -/")
    w(f"theorem t0 {H_} : QZ29.trc F l {LAT}.top.1 ≠ F.zero := QZ29.top_ne F I l nd h1 {_ls(c['par'][c['used'][0]][2])} rfl")
    chain, kc = [], 0                      # the settled strings in the product so far (none follows from the others); K's number
    for j in range(1, r + 1):
        i = j - 1; t = ts[i]; d = destabilizer([ts[m] for m in chain], t)
        w(f"def M{j} {H_} : QZ12.Proj F l nd := {LAT}.meet {Mn(j - 1)} {Z[i]}")
        if d is None:
            # THE STRING FOLLOWS FROM EARLIER ONES: the product so far is fixed by its matrix, so it is below its member
            sub = combination([ts[m] for m in chain], t)
            assert sub is not None
            sub = [chain[m] for m in sub]
            if MUTANT.get("dsub") and len(sub) > 1: sub = sub[:-1]
            def below(m):
                le = f"{LAT}.meet_le_r _ _"
                for _ in range((j - 1) - (m + 1)): le = f"{LAT}.le_trans ({LAT}.meet_le_l _ _) ({le})"
                return f"fix_of_le F I l nd (hs{m} {args}) ({LAT}.le_trans {bn(j - 1)} ({le}))"
            if sub:
                cur = ts[sub[0]]; steps = [f"have fk := {below(sub[0])}"]
                for m in sub[1:]:
                    steps.append(f"have fk := fix_congr F l nd (fix_mul F l nd fk ({below(m)})) (mul_str F l {_b(cur[0])} {_b(cur[1])} "
                                 f"{_b(ts[m][0])} {_b(ts[m][1])} {_zs(cur, ts[m])} rfl)")
                    cur = mul(cur, ts[m])
            else:
                cur = (False, False, t[2]); steps = [f"have fk := fixI F l nd {Kn(kc)}.1 {_ls(t[2])} rfl ⟨" + ", ".join(["rfl"] * n + ["trivial"]) + "⟩"]
            if cur != t and not MUTANT.get("dsub"):
                raise Refused("the settled strings multiply to −1: the document is inconsistent, and the judge did not say so")
            steps.append("exact fk")
            w(f"/-- `{know[i]['atom']}` follows from the settled strings {[know[m]['atom'] for m in sub]}: their product so far is fixed by its matrix -/")
            w(f"theorem fx{j} {H_} : Fix F l {Kn(kc)}.1 {_rf(t)} := by\n  " + "\n  ".join(steps))
            w(f"theorem b{j} {H_} : {LAT}.le {Kn(kc)} (M{j} {args}) :=\n"
              f"  {LAT}.le_meet {bn(j - 1)} (le_of_has F I l nd (hs{i} {args}) (fx{j} {args}))")
            continue
        if MUTANT.get("dcomm") and j == r: d = triple(False, tuple((False, False) for _ in range(n)))
        if MUTANT.get("dprev") and j == r and chain:                   # anticommutes with its own string AND with the first one
            sym = lambda u: [int(z) for _, z in u[2]] + [int(x) for x, _ in u[2]]
            x = solve([sym(ts[m]) for m in chain] + [sym(t)], [1] + [0] * (len(chain) - 1) + [1])
            d = triple(False, tuple((bool(x[k]), bool(x[n + k])) for k in range(n)))
        kz = f"comm_symm {RR} (QZ27A.comm_one {RR} {Z[i]}.1)"
        dk = f"QZ27A.comm_one {RR} {_rf(d)}"
        for m in chain:
            s = ts[m]
            kz = (f"comm_mul (mat_assoc F l nd) ({kz}) (QZ29.comm_mem F l nd (hs{m} {args}) (hs{i} {args}) "
                  f"(comm_str F l {_b(s[0])} {_b(s[1])} {_b(t[0])} {_b(t[1])} {_zs(s, t)} rfl rfl))")
            dk = (f"QZ27A.comm_mul_r {RR} (mat_assoc F l nd) ({dk}) (QZ29.comm_has F l nd (hs{m} {args}) "
                  f"(comm_str F l {_b(d[0])} {_b(d[1])} {_b(s[0])} {_b(s[1])} {_zs(d, s)} rfl rfl))")
        w(f"theorem kz{j} {H_} : Comm {RR} {Kn(kc)}.1 {Z[i]}.1 :=\n  {kz}")
        w(f"def K{kc + 1} {H_} : QZ12.Proj F l nd := QZ29.pm F l nd {Kn(kc)} {Z[i]} (kz{j} {args})")
        if chain:
            w(f"/-- the string {_rf(d)} commutes with the settled strings before `{know[i]['atom']}` (and anticommutes with its own) -/")
            w(f"theorem dk{j} {H_} : Comm {RR} {_rf(d)} {Kn(kc)}.1 :=\n  {dk}")
            dk = f"dk{j} {args}"
        w(f"theorem t{kc + 1} {H_} : QZ29.trc F l (K{kc + 1} {args}).1 ≠ F.zero :=\n"
          f"  QZ29.step_ne F l nd (hs{i} {args}) (QZ29.sq_str F l nd {_b(d[0])} {_ls(d[2])} rfl) ({dk})\n"
          f"    (QZ28.anti_str F l {_b(d[0])} {_b(d[1])} {_b(t[0])} {_b(t[1])} {_zs(d, t)} rfl rfl) (t{kc} {args})")
        w(f"theorem b{j} {H_} : {LAT}.le (K{kc + 1} {args}) (M{j} {args}) :=\n"
          f"  {LAT}.le_meet ({LAT}.le_trans (QZ29.pm_le_l F I l nd _ _ _) {bn(j - 1)}) (QZ29.pm_le_r F I l nd _ _ _)")
        chain.append(i); kc += 1
    last = r - 1 if MUTANT.get("drop") else r
    kn, cl = f"(qe {LAT} (val {args}) Know)", f"(qe {LAT} (val {args}) Claim)"
    w(""); w("/-- WHAT IS KNOWN IS NOT THE ZERO SUBSPACE: a member with a trace that is not zero lies below it -/")
    w(f"theorem consistent {H_} : ¬ {LAT}.le {kn} {LAT}.bot :=\n  QZ29.consistent F I l nd (t{kc} {args}) {bn(last)}")
    if tail:
        if c["verdict"] == "true":
            w("/-- … so the verdict true is not vacuous: what is known does NOT lie below the claim's negation -/")
            w(f"theorem not_opposite {H_} : ¬ {LAT}.le {kn} ({LAT}.neg {cl}) :=\n  QZ29.not_opposite F I l nd (consistent {args}) (verdict {args})")
        else:
            w("/-- … so the verdict false is not vacuous: what is known does NOT lie below the claim -/")
            w(f"theorem not_opposite {H_} : ¬ {LAT}.le {kn} {cl} :=\n  QZ29.not_opposite_neg F I l nd (consistent {args}) (verdict {args})")
    return {"kc": kc, "r": r, "chain": chain, "ts": ts}


# ---------------------------------------------------------------- the verdict undetermined (QZ29, second part)
def _truth(f, v):
    if f is True or f is False: return f
    if isinstance(f, str): return v[f]
    if f[0] == "not": return not _truth(f[1], v)
    x, y = _truth(f[1], v), _truth(f[2], v)
    return {"and": x and y, "or": x or y, "imp": (not x) or y, "xor": x != y, "xnor": x == y, "nand": not (x and y), "nor": not (x or y)}[f[0]]


def _follow(c, cons, signs, force=False):
    """a row of signs over the claim's questions, question by question -> (the steps, the strings with the row's signs),
    the steps None when the row contradicts what is known. A step: ("half", D) - the question does not follow from the
    settled strings and the questions before it, D is the witness; or ("keep", settled positions, question positions)."""
    Q, ts, chain = c["qs"], cons["ts"], cons["chain"]
    lit = [((not t[0]) if not yes else t[0], t[1], t[2]) for t, yes in zip(Q, signs)]
    prev = [ts[m] for m in chain]; tags = [("s", m) for m in chain]; steps = []
    for j, t in enumerate(lit):
        d = destabilizer(prev, t)
        if d is not None:
            steps.append(("half", d)); prev.append(t); tags.append(("q", j)); continue
        comb = combination(prev, t); assert comb is not None
        S = [tags[m][1] for m in comb if tags[m][0] == "s"]; Qp = [tags[m][1] for m in comb if tags[m][0] == "q"]
        cur = (False, False, tuple((False, False) for _ in range(c["n"])))
        for m in S: cur = mul(cur, ts[m])
        for m in Qp: cur = mul(cur, lit[m])
        assert cur[1:] == t[1:], (cur, t)
        if cur[0] != t[0] and not force: return None, lit
        steps.append(("keep", S, Qp))
    return steps, lit


def _rows(c, cons):
    """-> {True: (signs, steps, strings), False: …}: a row that agrees with what is known for each value of the claim"""
    found = {}
    for signs in itertools.product([True, False], repeat=len(c["qs"])):
        steps, lit = _follow(c, cons, signs)
        if steps is None: continue
        v = _truth(c["phi"], {a: signs[j] != minus for a, (j, minus) in c["of"].items()})
        if v not in found: found[v] = (signs, steps, lit)
        if len(found) == 2: break
    if len(found) < 2:
        raise Refused("the rows of signs that agree with what is known all give the claim one value: the verdict is not 'undetermined'")
    return found


def _witness(c, cons, ns, signs, steps, lit, value, w, args, claim="Claim"):
    """the row's namespace: the questions' members with its signs, E_j their products, u_j : trc (K·E_j) ≠ 0, and `ev`:
    E is below the claim (value true) or below its negation"""
    Q, ts, chain, r, n = c["qs"], cons["ts"], cons["chain"], cons["r"], c["n"]
    K = f"(K{cons['kc']} {args})" if cons["kc"] else f"{LAT}.top"
    bK = f"(b{r} {args})" if r else f"({LAT}.le_top _)"
    q = len(Q)
    said = ", ".join(("+" if yes else "-") + "".join("IXZY"[x + 2 * z] for x, z in reversed(t[2])) for t, yes in zip(Q, signs))
    w(f"/-! ### the row of signs {said}: the claim is {str(value).lower()} on it -/"); w(f"namespace {ns}")
    Zq = []
    for j, t in enumerate(Q):
        has = f"has_mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl"; Z = f"(Q{j} {args})"
        if not signs[j]:
            has = f"has_congr F l nd (has_neg F I l nd ({has})) (neg_str F l {_b(t[0])} {_b(t[1])} {_ls(t[2])} rfl)"; Z = f"({LAT}.neg {Z})"
        Zq.append(Z)
        w(f"theorem hq{j} {H_} : Has F l nd {Z} {_rf(lit[j])} := {has}")
    En = lambda j: f"(E{j} {args})" if j else f"{LAT}.top"
    w(f"theorem u0 {H_} : QZ29.trc F l (matMul F l {K}.1 {LAT}.top.1) ≠ F.zero := QZ29.start_w F I l nd (t{cons['kc']} {args})")
    for j in range(1, q + 1):
        i = j - 1; t = lit[i]
        cz = f"comm_symm {RR} (QZ27A.comm_one {RR} {Zq[i]}.1)"
        for m in range(i):
            cz = (f"comm_mul (mat_assoc F l nd) ({cz}) (QZ29.comm_mem F l nd (hq{m} {args}) (hq{i} {args}) "
                  f"(comm_str F l {_b(lit[m][0])} {_b(lit[m][1])} {_b(t[0])} {_b(t[1])} {_zs(lit[m], t)} rfl rfl))")
        w(f"theorem cz{j} {H_} : Comm {RR} {En(j - 1)}.1 {Zq[i]}.1 :=\n  {cz}")
        w(f"def E{j} {H_} : QZ12.Proj F l nd := QZ29.pm F l nd {En(j - 1)} {Zq[i]} (cz{j} {args})")
        step = steps[i]
        if step[0] == "half":
            d = step[1]
            if MUTANT.get("dq") and j == q: d = triple(False, tuple((False, False) for _ in range(n)))
            dk = f"QZ27A.comm_one {RR} {_rf(d)}"
            for m in chain:
                dk = (f"QZ27A.comm_mul_r {RR} (mat_assoc F l nd) ({dk}) (QZ29.comm_has F l nd (hs{m} {args}) "
                      f"(comm_str F l {_b(d[0])} {_b(d[1])} {_b(ts[m][0])} {_b(ts[m][1])} {_zs(d, ts[m])} rfl rfl))")
            de = f"QZ27A.comm_one {RR} {_rf(d)}"
            for m in range(i):
                de = (f"QZ27A.comm_mul_r {RR} (mat_assoc F l nd) ({de}) (QZ29.comm_has F l nd (hq{m} {args}) "
                      f"(comm_str F l {_b(d[0])} {_b(d[1])} {_b(lit[m][0])} {_b(lit[m][1])} {_zs(d, lit[m])} rfl rfl))")
            w(f"/-- question {i} does not follow from the settled strings and the questions before it: {_rf(d)} anticommutes with it and commutes with them -/")
            w(f"theorem u{j} {H_} : QZ29.trc F l (matMul F l {K}.1 (E{j} {args}).1) ≠ F.zero :=\n"
              f"  QZ29.step_w F l nd (cz{j} {args}) (hq{i} {args}) (QZ29.sq_str F l nd {_b(d[0])} {_ls(d[2])} rfl)\n"
              f"    ({dk})\n    ({de})\n"
              f"    (QZ28.anti_str F l {_b(d[0])} {_b(d[1])} {_b(t[0])} {_b(t[1])} {_zs(d, t)} rfl rfl) (u{j - 1} {args})")
            continue
        _, S, Qp = step
        pro = [f"-- the string of question {i} is the product of the settled strings {S} and of the questions {Qp}, with the row's signs"]
        parts = []
        if S:
            def below(m):
                le = f"{LAT}.meet_le_r _ _"
                for _ in range(r - (m + 1)): le = f"{LAT}.le_trans ({LAT}.meet_le_l _ _) ({le})"
                return f"fix_of_le F I l nd (hs{m} {args}) ({LAT}.le_trans {bK} ({le}))"
            cur = ts[S[0]]; pro.append(f"have fk := {below(S[0])}")
            for m in S[1:]:
                pro.append(f"have fk := fix_congr F l nd (fix_mul F l nd fk ({below(m)})) (mul_str F l {_b(cur[0])} {_b(cur[1])} "
                           f"{_b(ts[m][0])} {_b(ts[m][1])} {_zs(cur, ts[m])} rfl)")
                cur = mul(cur, ts[m])
            ce = f"comm_symm {RR} (QZ27A.comm_one {RR} {_rf(cur)})"
            for m in range(i):
                ce = (f"comm_mul (mat_assoc F l nd) ({ce}) (comm_symm {RR} (QZ29.comm_has F l nd (hq{m} {args}) "
                      f"(comm_str F l {_b(cur[0])} {_b(cur[1])} {_b(lit[m][0])} {_b(lit[m][1])} {_zs(cur, lit[m])} rfl rfl)))")
            pro.append(f"have xs : meq l (matMul F l (matMul F l {K}.1 {En(i)}.1) {_rf(cur)}) (matMul F l {K}.1 {En(i)}.1) :=\n    QZ29.fixr_k F l nd fk ({ce})")
            parts.append(("xs", cur))
        if Qp or not S:
            def belowq(m):
                le = "QZ29.pm_le_r F I l nd _ _ _"
                for _ in range(i - (m + 1)): le = f"{LAT}.le_trans (QZ29.pm_le_l F I l nd _ _ _) ({le})"
                return f"fix_of_le F I l nd (hq{m} {args}) ({le})"
            if Qp:
                cur = lit[Qp[0]]; pro.append(f"have fe : Fix F l {En(i)}.1 {_rf(cur)} := {belowq(Qp[0])}")
                for m in Qp[1:]:
                    pro.append(f"have fe := fix_congr F l nd (fix_mul F l nd fe ({belowq(m)})) (mul_str F l {_b(cur[0])} {_b(cur[1])} "
                               f"{_b(lit[m][0])} {_b(lit[m][1])} {_zs(cur, lit[m])} rfl)")
                    cur = mul(cur, lit[m])
            else:
                cur = (False, False, t[2]); pro.append(f"have fe := fixI F l nd {En(i)}.1 {_ls(t[2])} rfl ⟨" + ", ".join(["rfl"] * n + ["trivial"]) + "⟩")
            pro.append(f"have xq : meq l (matMul F l (matMul F l {K}.1 {En(i)}.1) {_rf(cur)}) (matMul F l {K}.1 {En(i)}.1) := QZ29.fixr_e F l nd fe")
            parts.append(("xq", cur))
        if len(parts) == 2:
            (a, ca), (b2, cb) = parts
            pro.append(f"have x := QZ29.fixr_congr F l nd (QZ29.fixr_mul F l nd {a} {b2}) (mul_str F l {_b(ca[0])} {_b(ca[1])} {_b(cb[0])} {_b(cb[1])} {_zs(ca, cb)} rfl)")
        else:
            pro.append(f"have x := {parts[0][0]}")
        pro.append(f"exact QZ29.keep_w F l nd (cz{j} {args}) (hq{i} {args}) x (u{j - 1} {args})")
        w(f"/-- question {i} follows from what is known and the questions before it, with the row's sign: the trace stays -/")
        w(f"theorem u{j} {H_} : QZ29.trc F l (matMul F l {K}.1 (E{j} {args}).1) ≠ F.zero := by\n  " + "\n  ".join(pro))
    RD = f"Reads (matAlg F l nd) (QZ12.projRep F I l nd) (ps {args})"
    def lower(m):
        le = "QZ29.pm_le_r F I l nd _ _ _"
        for _ in range(q - (m + 1)): le = f"{LAT}.le_trans (QZ29.pm_le_l F I l nd _ _ _) ({le})"
        return le
    rd = lambda m: f"rq{m} {args}" if signs[m] else f"rneg F I l nd (qs {args}) (rq{m} {args})"
    fn = lambda m: f"nth bs {m}" if signs[m] else f"!nth bs {m}"
    Zall, fall, le, rr = Zq[q - 1], fn(q - 1), lower(q - 1), rd(q - 1)
    for m in range(q - 2, -1, -1):
        Zall, fall = f"({LAT}.meet {Zq[m]} {Zall})", f"(({fn(m)}) && ({fall}))"
        le = f"{LAT}.le_meet ({lower(m)}) ({le})"; rr = f"rmeet F I l nd (qs {args}) ({rd(m)}) ({rr})"
    w("/-- E lies below the member that reads \"the row of signs is this one\" -/")
    w(f"theorem row {H_} : {LAT}.le (E{q} {args}) {Zall} ∧ {RD} {Zall} (fun bs => {fall}) :=\n  ⟨{le},\n   {rr}⟩")
    cl = f"(qe {LAT} (val {args}) {claim})"
    if value:
        w(f"theorem ev {H_} : {LAT}.le (E{q} {args}) {cl} :=\n  verdict_true F I l nd (qs {args}) (val {args}) ix {claim} (tied {args}) (row {args}).1 (row {args}).2 rfl")
    else:
        w(f"theorem ev {H_} : {LAT}.le (E{q} {args}) ({LAT}.neg {cl}) :=\n  verdict_false F I l nd (qs {args}) (val {args}) ix {claim} (tied {args}) (row {args}).1 (row {args}).2 rfl")
    w(f"end {ns}"); w("")


def _undet_body(c, w, args, claim="Claim", name="undetermined", said="THE VERDICT undetermined: what is known lies below neither the claim nor its negation"):
    """written into a file where the members, `val`, `Know`, the questions and the formula `claim` tied to them stand:
    the trace of what is known, two rows of signs with their witnesses, and the theorem `name` about `claim`"""
    cons = _cons_block(c, w, args, tail=False); w("")
    found = _rows(c, cons)
    for ns, value in (("Wt", True), ("Wf", False)):
        signs, steps, lit = found[value]
        if MUTANT.get("rowsign") and value:           # A ROW THAT CONTRADICTS WHAT IS KNOWN, passed off as one that agrees
            j = next(j for j, st in enumerate(steps) if st[0] == "keep")
            signs = tuple(x != (k == j) for k, x in enumerate(signs)); steps, lit = _follow(c, cons, signs, force=True)
        _witness(c, cons, ns, signs, steps, lit, value, w, args, claim)
    kn, cl = f"(qe {LAT} (val {args}) Know)", f"(qe {LAT} (val {args}) {claim})"
    bK = f"(b{cons['r']} {args})" if cons["r"] else f"({LAT}.le_top _)"
    q = len(c["qs"]); fs = "Wt" if MUTANT.get("swap") else "Wf"
    w(f"/-- {said} -/")
    w(f"theorem {name} {H_} : ¬ {LAT}.le {kn} {cl} ∧ ¬ {LAT}.le {kn} ({LAT}.neg {cl}) :=\n"
      f"  ⟨QZ29.witness_not_le F I l nd ({fs}.u{q} {args}) {bK} ({fs}.ev {args}),\n"
      f"   QZ29.witness_not_le_neg F I l nd (Wt.u{q} {args}) {bK} (Wt.ev {args})⟩")


def lean_undet(c):
    """THE CERTIFICATE OF undetermined: what is known lies below neither the claim nor its negation"""
    n, used, num = c["n"], c["used"], c["num"]; args = "F I h1"
    out = ["import QZ29", "import QOF", "import QZ13", "", "/-!",
           f"# A stabilizer certificate of the QZ judge: UNDETERMINED (qz_scert.py; written with AI). {n} qubits, dimension {2 * 2 ** n}.", "",
           f"The claim `{c['claim']}`: the judge says {c['judge']} (lattice verdict undetermined, by {c['method']}).",
           "`Cert.undetermined` says: what is known lies below NEITHER the claim NOR its negation, in the kernel's lattice of",
           "projections. K is the product of the settled answers. For two rows of signs over the claim's questions the matrix",
           "K·E (E: the questions answer that row) has a trace that is not zero; on one row the claim is true, on the other false.",
           "It gives no probability. And it is not a statement about a state: a document is a set of declarations.", "-/", "",
           "namespace Cert", "open ZNet QZ8 QZ18 QZ27B QZ27P QZ3 QZ7 QZ9 QZ27A QZ27S QZ27W", ""]
    w = out.append
    w(f"def l : List Nat := idx {_ls(c['par'][used[0]][2])}"); w("theorem nd : NoDup l := idx_nodup _"); w("")
    for a in used:
        t = c["par"][a]
        w(f"/-- `{a}` -/"); w(f"def A{num[a]} {H_} : QZ12.Proj F l nd := mem F I l nd h1 {_b(t[0])} {_ls(t[2])} rfl")
    w(f"def val {H_} : Nat → QZ12.Proj F l nd")
    for a in used[1:]: w(f"  | {num[a]} => A{num[a]} {args}")
    w(f"  | _ => A0 {args}"); w("")
    _cells_body(c, w, args, part="questions")
    kf = ".top"
    for k in _know(c): kf = f"(.conj {kf} " + (f"(.neg (.atom {num[k['atom']]}))" if k["neg"] else f"(.atom {num[k['atom']]})") + ")"
    w("/-- what is known: the settled answers, starting from the whole space -/"); w(f"def Know : V.Fm := {kf}")
    _undet_body(c, w, args)
    w("end Cert"); w(""); w("#print axioms Cert.consistent"); w("#print axioms Cert.undetermined")
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if x != "--check"]
    if len(a) != 2:
        print("usage: python3 qz_scert.py DOC.json OUT.lean [--check]"); sys.exit(2)
    with open(a[0], encoding="utf-8") as fh: d = json.load(fh)
    try:
        cert = build(d)
    except Refused as e:
        print("refused:", e); sys.exit(1)
    with open(a[1], "w", encoding="utf-8") as fh: fh.write(lean(cert))
    print(f"written: {a[1]}  ({cert['n']} qubits, verdict {cert['verdict']}, "
          + ("two rows of signs, the trace of K·E - QZ29)" if cert["verdict"] == "undetermined" else
             "by the lattice's order - QZ28)" if cert.get("kind") == "excl" else
             f"{len(cert['qs'])} questions, {len(cert['common'])} common elements)"))
    if "--check" in sys.argv:
        res = kernel_check(a[1]); print("kernel:", "ACCEPTED" if res["ok"] else "REJECTED", f"{res['seconds']} s")
        if not res["ok"]: print(res["output"][-2000:]); sys.exit(1)
