# -*- coding: utf-8 -*-
"""qz_hcert — the QZ judge's verdict on a RECORD of measurements made one after another, as a CERTIFICATE that the
Lean kernel re-checks (2026-11-29, written with AI; the kernel side is ZTL/lean/QZ24.lean and QZ26.lean, zero axioms).

The layer of histories (histories.py) says of itself that nothing of it is a theorem of the kernel. Here the judge hands
the kernel what that layer used:

  every question     its projection, exactly as in qz_cert.py (`atom_*`: QZ18.pauli_cert / projOf_cert);
  the knowledge      the meet of the preparation's settled answers, as in qz_cert.py (`know_is`); its projection K is
                     the matrix whose rows span the states of the knowledge - every such state is K·c;
  a record           the outcomes yes / no of the measurements in the order of time; its matrices are the questions'
                     projections P (yes) or 1 − P (no) (`QZ24.recM`, `recM_no`), its weight in a state ψ is
                     ⟨X_m⋯X₁ψ, X_m⋯X₁ψ⟩ = ψᵀ(X₁⋯X_m X_m⋯X₁)ψ (`QZ24.weight_sand`, any number of steps);
  the verdict        true:  every whole record that agrees with the recorded outcomes and where the claim is FALSE has
                            weight zero in EVERY state of the knowledge (`Cert.verdict`: a tree of the chains K·X₁⋯X_j,
                            every product checked on integers, closed by zero matrices), and one record that agrees and
                            satisfies the claim CAN happen (`Cert.happens`: an entry of its chain is not zero);
                     false: the same with the claim TRUE in the first part;
                     undetermined: one record that can happen where the claim holds, and one where it fails.
  the probability    where the judge gives ONE exact number p/q for the whole knowledge (`Cert.probability`, ZTL/lean/QZ26):
                     q·(the weight of the records where the claim holds) = p·(the weight of all the records that agree
                     with the recorded outcomes), in EVERY state K·c of the knowledge - the weights added as the quadratic
                     form of q·Σ N·Nᵀ = p·Σ N·Nᵀ, checked on integers; that the two lists are every agreeing record, and
                     those of them where the claim holds, each once, is PROVED from two computed walks (`recs_all`,
                     `recs_only`, `recs_once`, `sats_exactly`, `sats_once`). It is ONE number for every
                     state: where the judge says the probability depends on the state, or gives a range, nothing is certified.

WHAT A READER STILL CHECKS BY EYE, said aloud: that `Claim` and `Agrees` (two short Boolean functions of a record) are
the document's claim and its recorded outcomes, that `Ms` lists the measurements in the order of their moments, and that
`Obs_*` / `Span_*` are the declared questions. NOT CERTIFIED HERE (bookkeeping of the judge, not arithmetic): which run a
measurement belongs to and "the claim joins runs" (a certificate is of ONE run - the one the judge judged the claim in);
that a record kept inside the system is ERASED by a later measurement - only that the two questions do not commute
is certified (`Cert.erased_*`, QZ26.not_comm_z); a probability that depends on the state, and its range. LIMITS: rational amplitudes; no
ordinary atoms in the claim; real dimension at most qz_cert.MAX_N; at most MAX_STEPS measurements in the run
(MAX_PROB_STEPS for the probability: the chain of every agreeing record is listed).

    python3 research/qz/qz_hcert.py DOC.json OUT.lean --check
"""
import sys, json, itertools
from fractions import Fraction as Fr
sys.path.insert(0, str(__import__("pathlib").Path(__file__).resolve().parent / "../../../ZTL")); sys.path.insert(0, __file__.rsplit("/", 1)[0])
import qz_judge as J
import qz_cert as C
from qz_cert import Refused
from qz_guard import atoms
from functional import truth_of, when
from rep_probe import mmul, msub

MAX_PROB_STEPS = 6     # the probability lists the chain of EVERY record that agrees with what is recorded: up to 2^6
MAX_STEPS = 8          # measurements in one run: the tree of records has at most 2^(steps+1) nodes, each two products
MUTANT = {}            # TEST-ONLY sabotage, each must be refused BY THE KERNEL (the builder's own guards are bypassed):
                       # "erased" two measurements that commute, said not to;
                       # "prob" another probability; "sat" a record that satisfies the claim left out of the sum;
                       # "pchain" one matrix of a chain of the probability's records;
                       # "chain" one matrix of the tree; "verdict" another verdict; "drop" a branch of records against the
                       # claim, closed by a zero matrix, declared instead to have the property; "order" the list of
                       # measurements in the file in another order than the chains were computed for


def build(doc):
    """-> the certificate as data; raises Refused"""
    if doc.get("evolution") is not None: raise Refused(C.EVOLUTION)
    if doc.get("state") is not None: raise Refused(C.MIXTURE)
    r = J.run(doc)
    if not r.get("ok"): raise Refused(f"the kernel refuses the document: {r.get('issues')}")
    qz = r["report"].get("qz") or {}
    hs = qz.get("history")
    if not hs: raise Refused(f"no record of measurements to certify: {qz.get('note') or qz.get('verdict')}")
    if hs.get("verdict") not in ("true", "false", "undetermined"):
        raise Refused(f"the judge's answer {hs.get('verdict')!r} is not a verdict about one record: not certified")
    rows, phi, obs = C.read(doc)
    timed = [a for _, a in hs["measurements"]]                 # the measurements of the run, in the judge's order of time
    if len(timed) > MAX_STEPS: raise Refused(f"{len(timed)} measurements in the run: certificates up to {MAX_STEPS}")
    if any(a not in timed for a in atoms(phi)): raise Refused("the claim names a question that is not a measurement of the run")
    prep = [a for a in obs if when(rows[a]) is None]
    settled_prep = [a for a in prep if rows[a].get("status") in ("verified", "refuted")]
    fr = C.Frame(obs, sorted(set(timed) | set(settled_prep)))
    n, I = fr.n, fr.I
    K, know = fr.knowledge(rows, prep)
    P = {a: fr.nodes[fr.of_atom[a]][1] for a in timed}; Kmat = fr.nodes[K][1]
    d = C._lcm([x for _, m in fr.nodes.values() for row in m for x in row]
               + [x for s in fr.steps if "U" in s for m in (s["U"], s["V"]) for row in m for x in row])
    Z = lambda m: [[x * d for x in row] for row in m]          # the integer matrix that stands for (1/d)·it
    MK = Z(Kmat); M = {a: Z(P[a]) for a in timed}; dI = Z(I)
    Mno = {a: msub(dI, M[a]) for a in timed}
    m_ = len(timed)
    done = {a: rows[a]["status"] == "verified" for a in timed if rows[a].get("status") in ("verified", "refuted")}
    agrees = lambda h: all(h[i] == done[a] for i, a in enumerate(timed) if a in done)
    claim = lambda h: bool(truth_of(phi, lambda a: h[timed.index(a)]))
    verdict = hs["verdict"]
    if MUTANT.get("verdict"): verdict = {"true": "undetermined", "false": "true", "undetermined": "true"}[verdict]
    zero = lambda N: not any(x != 0 for row in N for x in row)
    step = lambda N, a, yes: mmul(N, M[a] if yes else Mno[a])
    out = {"n": n, "d": d, "frame": fr, "K": K, "know": know, "timed": timed, "done": done, "phi": phi, "claim": doc["claim"],
           "verdict": verdict, "judge": qz.get("verdict"), "run": hs.get("run"), "MK": MK, "tree": None, "paths": [], "prob": None}

    # ERASED RECORDS: the judge names, for a record kept only inside the system, the later measurement that erases it; what
    # can be CERTIFIED of that is that the two questions do not commute (QZ26.not_comm_z)
    out["erased"] = [(a, x["by"]) for a, x in sorted((hs.get("erased") or {}).items()) if a in timed and x.get("by") in timed]
    if MUTANT.get("erased"):                                        # TEST: two measurements that DO commute, said not to
        pair = next(((a, b) for i, a in enumerate(timed) for b in timed[i + 1:] if mmul(M[a], M[b]) == mmul(M[b], M[a])), None)
        if pair is None: raise Refused("TEST: no two measurements of the run commute")
        out["erased"] = [pair]

    def chain(h):
        N, Ns = MK, []
        for i, a in enumerate(timed):
            N = step(N, a, h[i]); Ns.append(N)
        return Ns
    # THE PROBABILITY, where the judge gives ONE exact number for the whole knowledge: q·Σ_sat N·Nᵀ = p·Σ_rec N·Nᵀ over the
    # chains of ALL the records that agree with the recorded outcomes (those that cannot happen are listed too: they add zero)
    exact = (hs.get("probability") or {}).get("exact")
    if exact is not None and len(timed) <= MAX_PROB_STEPS:
        lam = Fr(exact)
        if MUTANT.get("prob"): lam = lam + Fr(1, 7)                 # TEST: another probability
        rec = [list(h) for h in itertools.product((True, False), repeat=m_) if agrees(h)]
        sat = [h for h in rec if claim(h)]
        if MUTANT.get("sat"):
            if not sat: raise Refused("TEST: no record satisfies the claim - nothing to leave out")
            sat = sat[1:]                                           # TEST: a record that satisfies the claim, left out
        gram = lambda N: mmul(N, [list(col) for col in zip(*N)])
        tot = lambda hs_: [[sum(g[i][j] for g in gs) for j in range(n)] for i in range(n)] if (gs := [gram(chain(h)[-1]) for h in hs_]) else [[0] * n for _ in range(n)]
        S_, R_ = tot(sat), tot(rec)
        p_, q_ = lam.numerator, lam.denominator
        if not MUTANT and any(q_ * S_[i][j] != p_ * R_[i][j] for i in range(n) for j in range(n)):
            raise Refused(f"internal: the judge's probability {exact} is not what the records' weights give")
        chains = {tuple(h): chain(h) for h in rec}
        if MUTANT.get("pchain"):
            h0 = tuple(rec[0]); Ns = [[list(row) for row in N] for N in chains[h0]]; Ns[-1][0][0] += 1; chains[h0] = Ns
        out["prob"] = {"p": p_, "q": q_, "rec": [(h, chains[tuple(h)]) for h in rec], "sat": [(h, chains[tuple(h)]) for h in sat], "said": exact}

    def path(want):
        """one record that agrees with what is recorded, has claim = want (None: any) and CAN happen -> its data"""
        for h in itertools.product((True, False), repeat=m_):
            if not agrees(h) or (want is not None and claim(h) != want): continue
            N, Ns = MK, []
            for i, a in enumerate(timed):
                N = step(N, a, h[i]); Ns.append(N)
            if not zero(N):
                i, j = next((i, j) for i in range(n) for j in range(n) if N[i][j] != 0)
                return {"h": list(h), "Ns": Ns, "i": i, "j": j, "claim": claim(h)}
        return None

    if verdict == "undetermined":
        a_, b_ = path(True), path(False)
        if MUTANT.get("verdict") and (a_ is None) != (b_ is None):      # TEST: one side said to happen where it does not
            x_ = a_ or b_; a_, b_ = dict(x_, claim=True), dict(x_, claim=False)
        if a_ is None or b_ is None: raise Refused("the judge says undetermined, and no record that can happen is found on one side")
        if MUTANT.get("drop"): raise Refused("TEST: an undetermined certificate has no tree to drop a branch of")
        if MUTANT.get("chain"):
            Ns = [[list(row) for row in N] for N in a_["Ns"]]; Ns[0][0][0] += 1; a_ = dict(a_, Ns=Ns)
        out["paths"] = [a_, b_]
        return out
    prop = (lambda h: (not agrees(h)) or claim(h)) if verdict == "true" else (lambda h: (not agrees(h)) or not claim(h))

    def tree(i, N, h):
        if all(prop(h + list(t)) for t in itertools.product((True, False), repeat=m_ - i)): return ("skip",)
        if zero(N): return ("zero",)
        if i == m_:
            if MUTANT.get("verdict"): return ("leaf",)          # TEST: the wrong verdict's tree, as the judge would have to give it
            raise Refused(f"the records do not give the verdict {verdict!r}: {dict(zip(timed, h))} can happen")
        a = timed[i]; Ny, Nn = step(N, a, True), step(N, a, False)
        return ("node", Ny, tree(i + 1, Ny, h + [True]), Nn, tree(i + 1, Nn, h + [False]))
    out["tree"] = tree(0, MK, [])
    if MUTANT.get("chain"):
        def spoil(t):
            if t[0] != "node": return t, False
            Ny = [list(row) for row in t[1]]; Ny[0][0] += 1
            return ("node", Ny, t[2], t[3], t[4]), True
        out["tree"], hit = spoil(out["tree"])
        if not hit: raise Refused("TEST: no matrix in the tree to spoil")
    if MUTANT.get("drop"):
        def drop(t):
            if t[0] == "zero": return ("skip",), True
            if t[0] != "node": return t, False
            a_, hit = drop(t[2])
            if hit: return ("node", t[1], a_, t[3], t[4]), True
            b_, hit = drop(t[4])
            return ("node", t[1], t[2], t[3], b_), hit
        out["tree"], hit = drop(out["tree"])
        if not hit: raise Refused("TEST: no branch closed by a zero matrix to drop")
    w = path(verdict == "true")
    if w is None and MUTANT.get("verdict"):
        w = path(None)
        if w is not None: w = dict(w, claim=(verdict == "true"))  # TEST: the claim's value in it, said wrongly
    if w is None: raise Refused("no record that agrees with the recorded outcomes can happen: the document is inconsistent")
    out["paths"] = [w]
    return out


def _bool(f, idx):
    """the claim as a Boolean function of a record h (Lean): the outcome of measurement i is `nthD false h i`"""
    if f is True or f is False: return "true" if f else "false"
    if isinstance(f, str): return f"(nthD false h {idx[f]})"
    if f[0] == "not": return f"(!{_bool(f[1], idx)})"
    x, y = _bool(f[1], idx), _bool(f[2], idx)
    return {"and": f"({x} && {y})", "or": f"({x} || {y})", "imp": f"(!{x} || {y})", "xor": f"({x} != {y})",
            "xnor": f"({x} == {y})", "nand": f"(!({x} && {y}))", "nor": f"(!({x} || {y}))"}[f[0]]


def _tree(t):
    if t[0] != "node": return "." + t[0]
    return f"(.node ({C._zm(t[1])}) {_tree(t[2])} ({C._zm(t[3])}) {_tree(t[4])})"


def lean(c):
    """the Lean file: the head of qz_cert.py (questions, lattice steps, the knowledge), then the record's theorems"""
    fr = c["frame"]; timed = c["timed"]; v = c["verdict"]; n = c["n"]
    head = {"n": n, "nodes": {k: m for k, (_, m) in fr.nodes.items()}, "fm": fr.fm, "atoms": fr.atoms, "steps": fr.steps,
            "know": c["know"]}
    def title(d):
        t = [f"/-! THE CERTIFICATE (qz_hcert.py, written with AI) of the QZ judge's verdict {v!r} on the RECORD of",
             f"measurements made one after another, for the claim `{c['claim']}`"
             + (f" (run {c['run']})" if c.get("run") else "") + ". The measurements, in the order of time:"]
        t += [f"  {i}: `{a}` = P{fr.of_atom[a][1:]}" + (f"   recorded: {'yes' if c['done'][a] else 'no'}" if a in c["done"] else "")
              for i, a in enumerate(timed)]
        t += [f"Every matrix M* is of integers and stands for P* = (1/{d})·M* (`QZ18.lit`). A record h gives every measurement an",
              "outcome; its matrices are P (yes) or 1 − P (no) (`QZ24.recM`, `recM_no`); its weight in a state ψ is the Lüders",
              "sandwich ψᵀ·X₁⋯X_m·X_m⋯X₁·ψ (`QZ24.weight_sand`). The states of the knowledge are K·c, K its projection",
              "(`Cert.know_is`). The theorems hold over every ordered field of the kernel with an inverse (`happens`: where 1 ≠ 0). -/"]
        return t
    out, d, fix = C.lean_head(head, title, imports=("QZ18", "QOF", "QZ24", "QZ26"),
                              opens="ZNet ZRound QZ7 QZ8 QZ9 QZ10 QZ12 QZ14 QZ17 QZ18 QZ24 QZ26")
    assert d == c["d"], "internal: the common denominator differs between the builder and the head"
    w = out.append; B, H, DK = C._B, C._H, C._DK
    K = c["K"]; PK = f"(P{K[1:]} F I)"; idx = {a: i for i, a in enumerate(timed)}
    w(f"theorem know_is {H} : Is F l nd {PK} (val F I l (Know F I)) := is_{K} F I h1"); w("")
    w("/-- the measurements, in the order of their moments -/")
    ms = [fr.of_atom[a] for a in timed]
    if MUTANT.get("order"):
        if len(ms) < 2: raise Refused("TEST: fewer than two measurements to swap")
        ms = [ms[1], ms[0]] + ms[2:]
    w("def Ms : List ZM := [" + ", ".join(ms) + "]")
    w("theorem syms : symsB l d Ms = true := by decide +kernel")
    ag = " && ".join((f"(nthD false h {idx[a]})" if yes else f"(!(nthD false h {idx[a]}))") for a, yes in c["done"].items()) or "true"
    w("/-- the record agrees with the outcomes the document records -/"); w(f"def Agrees (h : List Bool) : Bool := {ag}")
    w(f"/-- the claim `{c['claim']}`, read on a record -/"); w(f"def Claim (h : List Bool) : Bool := {_bool(c['phi'], idx)}"); w("")
    W = lambda h_, cvec, F="F", I="I": (f"weight {F} l (recM {F} d (sc {F} {I} d) Ms {h_}) "
                                        f"(mv {F} l (tr (P{K[1:]} {F} {I})) {cvec})")
    QF, QI = "QOF.qOF", "QZ13.qInv"
    def happens(name, k, pth):
        w(f"def H{k} : List Bool := [" + ", ".join("true" if b else "false" for b in pth["h"]) + "]")
        w(f"def Ns{k} : List ZM := [" + ", ".join(C._zm(N) for N in pth["Ns"]) + "]")
        w(f"theorem path{k} : pathB l d {K} Ms H{k} Ns{k} = true := by decide +kernel")
        e = lambda F: f"(fun k => if k = {pth['i']} then {F}.one else {F}.zero)"
        st = lambda F, I: (f"Agrees H{k} = true ∧ Claim H{k} = {str(pth['claim']).lower()} ∧\n"
                           f"    {W(f'H{k}', e(F), F, I)} ≠ {F}.zero")
        w(f"/-- A RECORD THAT CAN HAPPEN: it agrees with what is recorded, the claim is {str(pth['claim']).lower()} in it, and in the state")
        w(f"K·e_{pth['i']} of the knowledge its weight is not zero (entry ({pth['i']}, {pth['j']}) of its chain) -/")
        w(f"theorem {name} {H} : {st('F', 'I')} :=")
        w(f"  ⟨by decide, by decide, possible_path F l nd h1 d (sc_ne F I h1 d (hd F h1)) (sc_ne F I h1 d (hd F h1)) syms path{k}")
        w(f"    (i := {pth['i']}) (j := {pth['j']}) (mem_of l (by decide)) (mem_of l (by decide)) (by decide +kernel)⟩")
        w("/-- the same over the kernel's rationals -/")
        w(f"theorem {name}_Q : {st(QF, QI)} := {name} {QF} {QI} (by decide +kernel)")
    names = []
    if v in ("true", "false"):
        neg = "" if v == "true" else "!"
        w(f"def T : Tree := {_tree(c['tree'])}")
        w(f"theorem tree : treeB l d T (fun h => !Agrees h || {neg}Claim h) {K} Ms = true := by decide +kernel")
        w(f"/-- THE VERDICT {v}: a whole record that agrees with the recorded outcomes and where the claim is")
        w(f"{'FALSE' if v == 'true' else 'TRUE'} has weight zero in EVERY state K·c of the knowledge - it cannot happen -/")
        w(f"theorem verdict {B} (h : List Bool) (hl : h.length = Ms.length) (ha : Agrees h = true)")
        w(f"    (hc : Claim h = {'false' if v == 'true' else 'true'}) (c : Vec α) : {W('h', 'c')} = F.zero :=")
        w(f"  verdict_tree F l d (sc F I d) (sc F I d) syms tree h hl (by show (!Agrees h || {neg}Claim h) = false; rw [ha, hc]; rfl) c")
        happens("happens", 0, c["paths"][0]); names = ["verdict", "happens"]
    else:
        happens("happens_yes", 0, c["paths"][0]); happens("happens_no", 1, c["paths"][1]); names = ["happens_yes", "happens_no"]
    for a, b in c.get("erased") or []:
        A_, B_ = fr.of_atom[a], fr.of_atom[b]; PA, PB = f"(P{A_[1:]} F I)", f"(P{B_[1:]} F I)"
        w(f"/-- `{a}` and `{b}` DO NOT COMMUTE: they cannot be asked together. (The judge reads from it that the record of `{a}`,")
        w(f"kept only inside the measured system, is erased by `{b}`; the kernel proves the non-commutation, not that reading.) -/")
        w(f"theorem erased_{A_}_{B_} {H} : ¬ meq l (matMul F l {PA} {PB}) (matMul F l {PB} {PA}) :=")
        w(f"  not_comm_z F l I d (hd F h1) h1 {DK}")
        names = names + [f"erased_{A_}_{B_}"]
    pr = c.get("prob")
    if pr:
        bl = lambda h_: "[" + ", ".join("true" if b else "false" for b in h_) + "]"
        lst = lambda ps: "[" + ", ".join(f"({bl(h_)}, [" + ", ".join(C._zm(N) for N in Ns) + "])" for h_, Ns in ps) + "]"
        w(""); w("/-- every record that agrees with the recorded outcomes, with its chain -/")
        w(f"def RecP : List (List Bool × List ZM) := {lst(pr['rec'])}")
        w("/-- those of them where the claim holds -/")
        w(f"def SatP : List (List Bool × List ZM) := {lst(pr['sat'])}")
        w(f"theorem rec_paths : pathsB l d {K} Ms RecP = true := by decide +kernel")
        w(f"theorem sat_paths : pathsB l d {K} Ms SatP = true := by decide +kernel")
        w("/-- RecP lists EVERY record that agrees with the recorded outcomes, only such records, each once -/")
        w("theorem recs_are : (allrec Ms.length (fun h => !Agrees h || memLB h (recs RecP)) && allLB Agrees (recs RecP) && nodupLB (recs RecP)) = true := by decide +kernel")
        w("/-- SatP lists exactly the records of RecP where the claim holds, each once -/")
        w("theorem sats_are : (allrec Ms.length (fun h => memLB h (recs SatP) == (memLB h (recs RecP) && Claim h)) && nodupLB (recs SatP)) = true := by decide +kernel")
        # what the two computed facts MEAN, as theorems (QZ26 v1.2: memLB_sound, allLB_sound, nodupLB_sound, listed_all, listed_iff)
        w("/-- every record that agrees with the recorded outcomes is in RecP -/")
        w("theorem recs_all (h : List Bool) (hl : h.length = Ms.length) (ha : Agrees h = true) : List.Mem h (recs RecP) :=")
        w("  listed_all (band3 _ _ _ recs_are).1 h hl ha")
        w("/-- every record of RecP agrees with the recorded outcomes -/")
        w("theorem recs_only (h : List Bool) (hm : List.Mem h (recs RecP)) : Agrees h = true := allLB_sound _ (band3 _ _ _ recs_are).2.1 h hm")
        w("/-- no record is in RecP twice -/")
        w("theorem recs_once : NoTwice (recs RecP) := nodupLB_sound _ (band3 _ _ _ recs_are).2.2")
        w("/-- SatP is exactly the records of RecP where the claim holds -/")
        w("theorem sats_exactly (h : List Bool) (hl : h.length = Ms.length) :")
        w("    (List.Mem h (recs SatP) → List.Mem h (recs RecP) ∧ Claim h = true) ∧ (List.Mem h (recs RecP) → Claim h = true → List.Mem h (recs SatP)) :=")
        w("  listed_iff (band2 _ _ sats_are).1 h hl")
        w("/-- no record is in SatP twice -/")
        w("theorem sats_once : NoTwice (recs SatP) := nodupLB_sound _ (band2 _ _ sats_are).2")
        WS = lambda F_, I_, ps: f"wsumR {F_} l d (sc {F_} {I_} d) (sc {F_} {I_} d) {K} Ms c {ps}"
        w(f"/-- THE PROBABILITY of the claim given the recorded outcomes is {pr['p']}/{pr['q']} IN EVERY STATE K·c of the knowledge:")
        w(f"{pr['q']}·(the weight of the records where the claim holds) = {pr['p']}·(the weight of all the records that agree with what is")
        w("recorded). One number for the whole knowledge; in a state where the recorded outcomes cannot happen both sides are 0. -/")
        w(f"theorem probability {B} (c : Vec α) :")
        w(f"    F.mul (nat F {pr['q']}) ({WS('F', 'I', 'SatP')}) = F.mul (nat F {pr['p']}) ({WS('F', 'I', 'RecP')}) :=")
        w(f"  prob_paths F l d (sc F I d) (sc F I d) syms sat_paths rec_paths (by decide +kernel) c")
        names = names + ["probability", "recs_all", "recs_only", "recs_once", "sats_exactly", "sats_once"]
    w("end Cert"); w("")
    for nm in names: w(f"#print axioms Cert.{nm}")
    for nm in names:
        if nm.startswith("happens"): w(f"#print axioms Cert.{nm}_Q")
    w("#print axioms Cert.know_is")
    for a in fr.atoms: w(f"#print axioms Cert.atom_{a['node']}")
    return "\n".join(out) + "\n"


def size(t):
    return 1 + (size(t[2]) + size(t[4]) if t[0] == "node" else 0)


if __name__ == "__main__":
    doc = json.load(open(sys.argv[1]))
    c = build(doc)
    if len(sys.argv) > 2:
        open(sys.argv[2], "w", encoding="utf-8").write(lean(c))
        if "--check" in sys.argv[3:]:
            k = C.kernel_check(sys.argv[2])
            print({"kernel": "ACCEPTED" if k["ok"] else "REFUSED", "seconds": k["seconds"]})
            if not k["ok"]: print(k["output"][-2000:]); sys.exit(1)
    print({"verdict": c["verdict"], "judge": c["judge"], "n": c["n"], "d": c["d"], "measurements": c["timed"], "recorded": c["done"],
           "tree_nodes": size(c["tree"]) if c["tree"] else None, "paths": [(p["h"], p["i"], p["j"]) for p in c["paths"]]})
