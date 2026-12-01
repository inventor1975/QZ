# -*- coding: utf-8 -*-
"""histories — questions asked ONE AFTER ANOTHER: the record of their outcomes (2026-11-29, queue item J2; written with AI).

WHY. The judge's lattice is the logic of ONE moment: every row's question is asked of the same state. A document
that says "z was measured, then x, then z again" is not of that kind: the first measurement changes the state the
second one meets. Read in the lattice of one moment such a claim is simply read wrong.

A ROW SAYS WHEN its question is asked:  "at": 1, "at": 2 (a number; rows of one moment must be askable together).
A row with a moment is a measurement that WAS MADE: settled - its outcome is recorded; unsettled - made, outcome not
known. Rows without a moment are the preparation, before everything (the knowledge they settle, as always). The
picture is Heisenberg's: a question at a later moment is written as its own subspace, already evolved.

WHAT IS COMPUTED. The outcomes of measurements made one after another form a RECORD, and a record is classical: the
claim is an ordinary Boolean function of it. The weight of a record h = (outcome 1, ..., outcome n) is given by the
state updated after every outcome (Lüders):  E_h = C_h† C_h  with  C_h = P_n ··· P_1,  its probability in a state
ψ of the knowledge  ⟨ψ|E_h|ψ⟩. A record of weight zero on the whole knowledge cannot happen. Then, exactly:

  verdict       true: every record that can happen and agrees with the settled outcomes satisfies the claim;
                false: none does; undetermined otherwise. If NO record agrees with the settled outcomes, the
                document is INCONSISTENT (it records what cannot happen).
  probability   of the claim GIVEN the settled outcomes: the weight of the records that satisfy it over the weight of
                all that agree with what is settled. A settled outcome LATER than an open question conditions it too
                (post-selection: the rule of Aharonov, Bergmann and Lebowitz comes out of the same ratio). In one
                state it is a number; on a wider knowledge it is one number when the two weights are proportional
                there, else an enclosure of its least and greatest value (where the settled record is possible in
                every state of the knowledge), else it is said to depend on the state.

THE KERNEL'S VERDICT BESIDE IT. A record gives every question ONE value, so here the kernel's stable reading is the
right one: "EARNED IF STABLE" must come out true in every record, and the report checks that the two agree.

RECORDS THAT ARE ERASED (2026-11-29, queue item A2). By default an outcome is taken as written down outside the
system. A row may say otherwise:  "record": "inside"  - the only record of the outcome is the measured system itself
(Wigner's friend: the friend's memory is part of the lab that Wigner measures). Such a record lasts until the first
later measurement that cannot be asked together with it; the report names it (`erased`: by which measurement, when),
and the judge then asks the kernel what the claim is worth at the END of the run, when the erased outcomes are atoms
no act can witness (the kernel's Z_PERMANENT stamp and frozen ceiling - zredeem; lean/ZFrauchiger.lean,
`expired_never_earns`): a conclusion that runs through an erased record could never have been earned there.

SEVERAL RUNS IN ONE DOCUMENT (2026-11-29, queue item J3). A measurement may belong to one of several alternative
experiments:  "run": "A"  (a label; a row with a moment and no label is made in every run - a common post-selection).
A measurement may be made in several runs ("run": "A B"). A claim about the measurements of one run is judged in that run. A claim that JOINS measurements of different runs
has no record at all: the judge then says what each is in its own run, and what the claim is in the one experiment
where they are made together, and - for a claim built of pieces - each largest piece that does fit in one run, judged
there (`parts`: a chain of inferences shows as premises each certain in its own run, the conclusion judged in
another). That is where the paradoxes of pre- and post-selection live: "the particle is surely
in box 1" (the run that opens box 1) and "surely in box 2" (the run that opens box 2), and, opened together, never
in both - each certainty belongs to its own run (Aharonov and Vaidman's three boxes; the quantum pigeonhole).

WHAT IS NOT HERE, said aloud. Dense path only (up to four qubits), at most MAX_OPEN open measurements (every record is
walked). A claim may name measurements (rows with a moment) or ordinary statements, not preparation rows. Every row
with a moment is taken as MADE, in the claim or not: a measurement nobody asked about still disturbs. No unitary is
written in the document yet (Heisenberg picture only); no weak measurements. This module itself is exact arithmetic,
checked in test_qz_judge.py against an independent computation - no theorem of the kernel is about its code.

WHAT THE KERNEL RE-CHECKS (2026-11-29, qz_hcert.py with ZTL/lean/QZ24.lean and QZ26.lean): the verdict true / false /
undetermined of ONE run, as a certificate - every record against the verdict has weight zero in every state of the
knowledge, and a record for it can happen; the probability where it is ONE exact number for the whole knowledge; and, for
a record kept inside the system, that it and the measurement said to erase it do not commute. NOT certified: a
probability that depends on the state and its range, "the claim joins runs", and the reading "erased" itself.
"""
from fractions import Fraction as Fr
from functional import Refused, when, projector, inertia, _mm, _tr, _eye, _dec, truth_of

MAX_OPEN = 12          # open measurements in one document: 2^12 records, all walked
MUTANT = {}            # TEST-ONLY sabotage: "order" walks the measurements against time; "meet" forgets the update (one moment)


def _judge(L, rows, timed, cases, know):
    """the record layer for ONE experiment: the measurements `timed` (in order) are all made"""
    S = L.S; n = S.n; I = _eye(n)
    done = lambda a: rows[a].get("status") in ("verified", "refuted")
    P = {a: projector(L.atom[a], n) for a in timed}
    Q = {a: [[I[i][j] - P[a][i][j] for j in range(n)] for i in range(n)] for a in timed}
    for i, a in enumerate(timed):                                  # one moment: asked together, so they must commute
        for b in timed[i + 1:]:
            if when(rows[a]) == when(rows[b]) and _mm(P[a], P[b]) != _mm(P[b], P[a]):
                return {"stop": ("REFUSED", f"{a} and {b} are asked at the same moment {when(rows[a])} and cannot be asked together")}
    free = [a for a in timed if not done(a)]
    if len(free) > MAX_OPEN:
        return {"stop": ("REFUSED", f"{len(free)} measurements with no recorded outcome: at most {MAX_OPEN} (every record is walked)")}
    B = [list(r) for r in know]; k = len(B); M = _mm(B, _tr(B))
    zero = [[Fr(0)] * k for _ in range(k)]
    add = lambda X, Y: [[X[i][j] + Y[i][j] for j in range(k)] for i in range(k)]
    st = {"rec": [list(r) for r in zero], "sat": [[list(r) for r in zero] for _ in cases], "possible": 0}
    def walk(i, C, h):                                             # C = B·P_1···: rows of the knowledge carried through the record
        if not any(any(x != 0 for x in r) for r in C): return      # this record cannot happen in any state of the knowledge
        if i == len(timed):
            G = _mm(C, _tr(C)); st["possible"] += 1; st["rec"] = add(st["rec"], G)   # B·E_h·Bᵀ = (B·C_hᵀ)(B·C_hᵀ)ᵀ
            for c_, f in enumerate(cases):
                if truth_of(f, lambda a: h[a]): st["sat"][c_] = add(st["sat"][c_], G)
            return
        a = timed[i]
        for yes in ((True, False) if not done(a) else ((rows[a]["status"] == "verified"),)):
            h[a] = yes; walk(i + 1, _mm(C, P[a] if yes else Q[a]), h)    # projectors are symmetric: (P·v)ᵀ = vᵀ·P
        h.pop(a, None)
    walk(0, B, {})
    rec, sat, possible = st["rec"], st["sat"], st["possible"]
    if possible == 0:
        return {"stop": ("INCONSISTENT", "the recorded outcomes cannot happen one after another in any state the preparation allows")}
    lat = ("true" if all(X == rec for X in sat) else "false" if all(X == zero for X in sat) else "undetermined")
    out = {"verdict": lat, "measurements": [[str(when(rows[a])), a] for a in timed],
           "recorded": {a: rows[a]["status"] == "verified" for a in timed if done(a)}, "open": free,
           "records_possible": possible, "knowledge_dimension": k // 2, "space_dimension": L.dim,
           "ground": "the record of outcomes of measurements made one after another, the state updated after each (Lüders)"}
    # ERASED RECORDS (2026-11-29, queue item A2). A row may say that the ONLY record of its outcome is the measured
    # system itself ("record": "inside" - an agent inside a lab that is measured later). Such a record lasts until
    # the first later measurement that cannot be asked together with it: after that no act can read it again.
    erased = {}
    for a in timed:
        if str(rows[a].get("record") or "").strip().lower() != "inside": continue
        b = next((b for b in timed if when(rows[b]) > when(rows[a]) and _mm(P[a], P[b]) != _mm(P[b], P[a])), None)
        if b is not None: erased[a] = {"by": b, "at": str(when(rows[b]))}
    if erased: out["erased"] = erased
    # the probability of the claim given the settled outcomes: sat / rec on the knowledge
    def ratio(X):
        d_ = next(i for i in range(k) if rec[i][i] != 0)             # rec is a non-zero weight: some diagonal entry is not zero
        lam = X[d_][d_] / rec[d_][d_]
        if all(X[i][j] == lam * rec[i][j] for i in range(k) for j in range(k)): return ("exact", lam)
        pos, neg, nul = inertia(rec)
        if neg or nul: return ("depends", None)                    # the settled record is impossible in some state of the knowledge
        def edge(top):
            lo, hi = Fr(0), Fr(1)
            for _ in range(40):
                mid = (lo + hi) / 2
                p_, n_, _ = inertia([[X[i][j] - mid * rec[i][j] for j in range(k)] for i in range(k)])
                if top: lo, hi = (mid, hi) if p_ else (lo, mid)
                else: lo, hi = (lo, mid) if n_ else (mid, hi)
            return lo, hi
        return ("range", (edge(False)[0], edge(True)[1]))
    rs = [ratio(X) for X in sat]; prob = {}
    where = "the one state the document settles" if k == 2 else "every state of the knowledge in which the settled outcomes can happen"
    if all(r[0] == "exact" for r in rs):
        vals = [r[1] for r in rs]
        if len(vals) == 1: prob = {"exact": str(vals[0]), "ground": f"the weight of the records that satisfy the claim over the weight of those that agree with the settled outcomes, in {where}"}
        else: prob = {"exact_range": [str(min(vals)), str(max(vals))], "ground": f"the same, over the {len(vals)} cases of the open ordinary atoms"}
    elif all(r[0] in ("exact", "range") for r in rs):
        lo = min((r[1] if r[0] == "exact" else r[1][0]) for r in rs); hi = max((r[1] if r[0] == "exact" else r[1][1]) for r in rs)
        prob = {"within": [_dec(lo, lo)[0], _dec(hi, hi)[1]], "ground": "it depends on the state: its least and greatest value over the states of the knowledge"}
    else:
        prob = {"depends": "on the state: the settled record cannot happen in some states of the knowledge, no range is computed"}
    out["probability"] = prob
    return out


def layer(rows, obs, cases, claim_atoms, lattice):
    """-> {"stop": (verdict, note)} or the report of the record layer.
    rows: name -> row; obs: the questions; cases: the claim with its ordinary atoms replaced (one formula per way);
    claim_atoms: the claim's questions; lattice: the judge's Lattice."""
    try:
        timed = sorted((a for a in obs if when(rows[a]) is not None), key=lambda a: (when(rows[a]), a), reverse=bool(MUTANT.get("order")))
        loose = [a for a in claim_atoms if a not in timed]
        if loose:
            return {"stop": ("REFUSED", f"the document has questions asked at moments (`at`), and the claim also names {loose}, "
                                        f"which have none: in such a document a row without a moment is the preparation, "
                                        f"and a claim is about the measurements made - give these rows a moment")}
        try: L = lattice(obs)
        except ValueError as e: return {"stop": ("REFUSED", str(e))}
        prep = [a for a in obs if a not in timed]
        know = L.settled(rows, prep)
        if know == ():
            return {"stop": ("INCONSISTENT", "the settled answers of the preparation cannot hold together: no state gives all of them")}
        # RUNS: a measurement may belong to one of several alternative experiments ("run": a label); a row with no label
        # is made in every one of them. A record is the record of ONE run.
        # (a measurement may be made in several runs: "run": "A B")
        runs_of = {a: sorted(set(str(rows[a].get("run") if rows[a].get("run") is not None else "").replace(",", " ").split())) for a in timed}
        runs = sorted({r for rs_ in runs_of.values() for r in rs_})
        if not runs: return _judge(L, rows, timed, cases, know)
        fits = lambda names_: [r for r in runs if all(not runs_of[a] or r in runs_of[a] for a in names_)]   # the runs that make them all
        labelled = [a for a in claim_atoms if runs_of[a]]
        if not labelled:
            return {"stop": ("REFUSED", f"the document describes the runs {runs}, and the claim names no measurement that belongs to one "
                                        f"of them: its record differs from run to run - name a measurement of the run that is meant")}
        within = lambda rs_: [a for a in timed if not runs_of[a] or any(r in runs_of[a] for r in rs_)]
        home = fits(labelled)
        if len(home) == 1:
            out = _judge(L, rows, within(home), cases, know)
            if "stop" not in out: out["run"] = home[0]
            return out
        if len(home) > 1:
            return {"stop": ("REFUSED", f"the claim's measurements are all made in each of the runs {home}: say which run is meant "
                                        f"(the record differs with what else is measured) - name one more measurement of it")}
        # THE CLAIM JOINS RUNS: no record holds all its measurements. Each is judged in its own run; and, beside, the
        # claim in the one experiment where the measurements of all these runs ARE made together.
        mine = sorted({r for a in labelled for r in runs_of[a]})
        alone = {}
        for a in labelled:
            if len(runs_of[a]) != 1: continue                         # made in several runs: it has no one run of its own
            o = _judge(L, rows, within(runs_of[a]), [a], know)
            alone[a] = ({"run": runs_of[a][0], "verdict": o["stop"][0], "note": o["stop"][1]} if "stop" in o else
                        {"run": runs_of[a][0], "verdict": o["verdict"], "probability": o["probability"].get("exact")})
        # THE PARTS: the largest pieces of the claim whose measurements are all made in ONE run, each judged there. A chain
        # of inferences shows here as premises each certain in its own run and a conclusion judged in another.
        parts = []
        def text_of(g):
            if isinstance(g, str): return g
            if g is True or g is False: return str(g)
            if g[0] == "not": return "~" + text_of(g[1])
            return "(" + text_of(g[1]) + " " + {"and": "&", "or": "|", "imp": "->", "xor": "^", "xnor": "=", "nand": "nand", "nor": "nor"}[g[0]] + " " + text_of(g[2]) + ")"
        def names_in(g):
            if isinstance(g, str): return {g}
            if g is True or g is False: return set()
            return set().union(*[names_in(x) for x in g[1:]])
        def split(g):
            ns = [a for a in names_in(g) if a in runs_of and runs_of[a]]
            if not ns: return
            h_ = fits(ns)
            if len(h_) == 1:
                o = _judge(L, rows, within(h_), [g], know)
                parts.append({"part": text_of(g), "run": h_[0], "verdict": o["stop"][0]} if "stop" in o else
                             {"part": text_of(g), "run": h_[0], "verdict": o["verdict"], "probability": o["probability"].get("exact")})
            elif not h_ and not isinstance(g, str):
                for x in g[1:]: split(x)
        if len(cases) == 1 and not isinstance(cases[0], str):
            for x in cases[0][1:]: split(x)
        tog = _judge(L, rows, within(mine), cases, know)
        together = ({"verdict": tog["stop"][0], "note": tog["stop"][1]} if "stop" in tog else
                    {"verdict": tog["verdict"], "probability": tog["probability"].get("exact"), "records_possible": tog["records_possible"]})
        sure = [a for a, x in alone.items() if x["verdict"] in ("true", "false")]
        if parts and not alone:                                       # the measurements are shared between runs: speak of the claim's parts
            said = "its parts, each in the run that makes its measurements: " + "; ".join(
                f"{p_['part']} is {p_['verdict']}" + (f" (probability {p_['probability']})" if p_.get("probability") not in (None, "0", "1") else "")
                + f" in run {p_['run']}" for p_ in parts)
        else:
            said = ("each of " + ", ".join(f"{a} ({'holds' if alone[a]['verdict'] == 'true' else 'fails'} in run {alone[a]['run']})" for a in sure)
                    + " is certain in its own run" if len(sure) == len(alone) and sure else "not every one of them is certain in its own run")
        return {"verdict": "joins runs", "runs": mine, "alone": alone, "parts": parts, "together": together,
                "note": (f"the claim joins measurements of different runs {mine}: no record holds them all. "
                         + ("" if parts and not alone else "One at a time: ") + f"{said[0].upper() + said[1:] if parts and not alone else said}. "
                         f"Made together in one experiment the claim is: {together['verdict']}"
                         + (f" (probability {together['probability']})" if together.get("probability") is not None else "")
                         + ". A certainty of one run is not a fact of another: the runs differ in what is measured, and a "
                           "measurement changes the state the later ones meet"),
                "ground": "the record of outcomes of measurements made one after another, the state updated after each (Lüders)",
                "probability": {}}
    except Refused as e:
        return {"stop": ("REFUSED", str(e))}
