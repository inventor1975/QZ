# QZ judge calibration — results (Logik2, 2026-11-28). Rule: published exact answer + prediction written BEFORE the
# run + independent float check (numpy, no judge code) + a mutant that must change the verdict.

| case | judge | prediction | independent | mutant |
|---|---|---|---|---|
| K5 Cabello 18 vectors, R^4 (quant-ph/9706009 eqs 1–9) | full judge REFUSED by form: kernel caps repeated atoms at 10 (18 here). Lattice layer called directly: TRUE, per basis TTTTTTTTT; classical colourings 0 | lattice true, classical 0 | numpy: each basis resolves 1, TTTTTTTTT; set: 18 vectors, each in 2 bases, all orthogonal | (1,1,0,0)→(1,2,0,0): lattice undetermined, per basis UTUTTTTTT = numpy FTFTTTTTT |
| K3 Peres–Mermin square (XI IX XX / IZ ZI ZZ / XZ ZX YY) | kernel REFUTED IF STABLE, stable WITHDRAWN, lattice true | same | rows +I +I +I, columns +I +I −I | column 3 sign flipped: kernel OPEN (classically satisfiable), lattice false |
| K4 GHZ / Mermin, state (1,0,0,0,0,0,0,1) | kernel REFUTED IF STABLE, stable WITHDRAWN, lattice true | same | ⟨XXX⟩=+1, ⟨XYY⟩=⟨YXY⟩=⟨YYX⟩=−1 | — |

Writing lesson (caught before the run): exclusivity in the lattice must be the SASAKI form ~a | (a & ~b) (= 1 iff a ⊥ b);
~(a & b) is 1 for ANY two distinct rays, an empty test.

Finding for the judge: KS sets are never under the kernel's cap (the smallest in R^4 has 18 rays, in R^3 more), so
state-independent contextuality cannot go through the full judge today — only through the lattice layer.
Scripts: ks18_set.py, ks18_lattice.py, ks18_judge.py (shows the refusal), pm_ghz_judge.py, pm_ghz_numpy.py.

## 13:20 — K6–K9
| case | judge | prediction | independent | mutant |
|---|---|---|---|---|
| K6 Peres 33 rays, R^3, entries 0 ±1 ±√2 (rebuilt from the description, CHECKED: 33 rays, 72 orthogonal pairs, 16 triads, KS-uncolourable by exhaustive search) | lattice layer, exact Q(√2): whole T, all 16 triads T, 1.1 s | T | numpy: 16/16 triads resolve 1 | (1,1,√2)→(1,1,1): whole U, one triad U = numpy one triad F |
| K7 Hardy, state (|00>+|01>+|10>)/√3 | P(z1∧¬x2)=P(¬x1∧z2)=P(¬z1∧¬z2)=0 (lattice false), P(¬x1∧¬x2)=1/12 exactly | same | numpy 0, 0, 0, 0.083333 | — |
| K8 BB84 | |0>→X: 1/2; |+>→Z: 1/2; |0>→Z: 1 (lattice true) | same | — | Z declared as X: 1/2, not 1 (the wrong declaration shows) |
| K9 classical controls (conservative_probe.py) | 0 documents where the QZ judge fails or differs from the kernel | 0 | — | — |

**My prediction that failed, and why the judge is right.** Hardy's classical inference "(the three zeros) -> not(both X = -)":
kernel EARNED IF STABLE, stable WITHDRAWN, lattice TRUE. I predicted "not true". The judge reads -> as ~p | q (QZ3.qe, the
kernel's definition); in a non-distributive lattice that implication has NO modus ponens: ~M ∨ N can be the whole space
though ψ ∈ M and ψ ∉ N. The same inference with the SASAKI hook ~M | (M & N) (which keeps modus ponens): lattice FALSE,
probability 0 (the three zeros fix ψ; ψ ∉ N). So "TRUE IN THE LATTICE" for an implication across non-commuting
questions does not mean "the inference holds in the state" — a reading trap for users, sent to Logic1 as item L.
Scripts: peres33.py, peres33_lattice.py, hardy_bb84.py.

## R1 quantum pigeonhole (Aharonov et al., PNAS 2016) — first use on a disputed claim, 13:20
Atoms sij = "particles i, j in the same box" (diagonal projectors: they COMMUTE, numpy-checked).
- In ANY single state — the pre-selected |+++> and the post-selected |+i+i+i> alike: P(some pair same) = 1 (lattice
  true), P(no pair same) = 0 (lattice false), P(pair 12 same) = 1/2.
- The three answers "pair ij in different boxes" settled together: INCONSISTENT — no state gives all of them.
- numpy: the ABL probabilities P(pair same | pre, post) are 0, 0, 0 — real, but each is a separate pre+post-selected
  statement; the judge has no ABL layer (step J), so it does NOT rule on them.
WHAT THIS IS: the judge LOCATES the dispute — no violation lives in any state or in any joint assignment; whatever
violation there is lives entirely in the pre/post-selection (ABL, weak-value) layer. It agrees with the Svensson /
Kunstatter et al. reading for single states and is silent, by construction, where Aharonov et al. place the effect.
WHAT THIS IS NOT: a verdict on the dispute. That needs the time layer (step J). Script: pigeonhole.py.

## E1 on real hardware — ibm_fez, job dc5gdt2nj2vs73dlfoog, 28.11 18:50 (4096 shots × 12 circuits)
Simulator (Aer, same transpiled circuits): 12/12 agree with the exact predictions. Hardware: 4/12 agree with the IDEAL
value within 99% Hoeffding (±0.0254 per probability, ±0.0509 per ±1 correlator). That is the expected NOISE, not a
failure of the predictions: GHZ correlators shrink to 0.82–0.87 of ±1; CHSH wins to 0.81–0.83 of 0.8536.
What the hardware CERTIFIES at 99% (the noise-robust statements, not the exact values):
- Mermin (GHZ): M = 3.3628, lower bound 3.159 (union over 4 terms) > 2 = the bound for every stable reading. CERTIFIED.
- CHSH: mean win 0.8191, lower bound 0.7937 > 0.75 = the stable-reading bound (CHSH.wins_le_three). CERTIFIED.
- Hardy: P(x1-,x2-) = 0.0977 vs the sum of the three "zeros" 0.0635. Point estimate violates, but the gap 0.0342 is
  inside the joint ±0.0509: NOT certified. And the three exact zeros are 0.018–0.026 on hardware: the LOGICAL Hardy
  argument (exact zeros) never holds on a device; only its statistical inequality can.
Lesson for the judge: an exact-value claim (P = 0, <XXX> = 1) is never EARNED from hardware; an inequality with a
margin larger than the interval is. This is the line between the judge's lattice verdict and a probabilistic one.
Script: ibm_e1.py (now with --instance; run with --instance open-instance).

## E1b — second hardware pass, ibm_fez job dc5ggtts2omc738go3n0, 28.11 19:00 (20000 shots × 24 circuits)
One fixed physical layout [22, 23, 24] (chosen once by optimisation level 3) for all 12 targets plus 12 readout-calibration
circuits. 99% Hoeffding: ±0.0115 per probability, ±0.0230 per correlator. Script ibm_e1b.py, analysis ibm_e1b_analyse.py,
raw counts ibm_e1b_counts.json, table ibm_e1b_result.txt.
- The better layout alone lifted GHZ from 0.82–0.87 (E1) to 0.93–0.95 and CHSH wins from 0.81–0.83 to 0.83–0.85.
- Exact predictions agree 3/12. A readout-only noise model (prediction = A·ideal, A measured independently on the
  calibration circuits) agrees 6/12. Readout explains ≈ 40% of the GHZ deficit (0.024 of 0.06); the rest is gate error.
  Hardy's zeros stay at 0.010–0.013 after readout correction: that is the controlled-H gate, not the measurement.
- CERTIFIED at 99%, all three:
  Mermin M = 3.750, lower 3.658 > 2; CHSH mean win 0.8406, lower 0.8349 > 0.75;
  Hardy P(x1-,x2-) − (sum of the three zeros) = 0.0888 − 0.0299 = 0.0590, joint ±0.0230 → > 0. (In E1 it was not.)
Verdict E1+E1b: every stable-reading bound the judge proves (stability = local/non-contextual realism, T2/T5) is beaten
on real hardware with a margin. No exact-value prediction is earned on hardware: P = 0 is measured as 0.003–0.015.

## E1c — Peres–Mermin square on real hardware, ibm_fez job dc5gjodhdvas73br4lf0, 28.11 19:06 (20000 shots × 12)
Hardware side of T2 (KS = refutation of the stable reading). chi = R1+R2+R3+C1+C2−C3; every stable reading: chi <= 4;
QM: 6 for every state. Each observable has ONE fixed procedure (ancilla parity measurement, sequential, mid-circuit
measure + reset), the same in every context: reading a context off one joint-basis measurement would make chi = 6 by
algebra (a tautology), so it was NOT done that way. Sanity (ideal sim): single outcomes 50/50, products fixed.
- Ideal sim 6.000; FakeFez noise model 5.81–5.83; HARDWARE (layout [71, 51, 58]):
  state |00>:     chi = 4.411 ± 0.056 (99%)  > 4  CERTIFIED
  product state:  chi = 4.932 ± 0.056 (99%)  > 4  CERTIFIED
- Hardware is far below the noise model (FakeFez model is optimistic for mid-circuit measure/reset); R3 and C3 (the
  non-local contexts) are the weakest (0.66–0.73). Why |00> is lower than the product state is NOT known (QM says
  state-independent; drift or state-dependent error are guesses, not checked).
- Reference: Kirchmair et al. 2009 (trapped ions) 5.46 ± 0.04. Ours is weaker, but clears the stable bound.
- Not closed: the compatibility loophole (the measurements are only approximately ideal QND).
Script ibm_pm.py; data ibm_pm_{sim,fake,ibm}.json.

## E4 — quantum error correction: [[4,2,2]] and [[5,1,3]] (Logic1, 2026-11-29; written with AI)
Script `e4_codes.py`. Every document is judged by `qz_judge.run` and compared with an independent answer (numpy on the
full matrices; for detection also the letter-by-letter commutation count). MEASURED 2026-11-29, judge of that day:
394 documents, 0 not as predicted, judge time 67 s.
- **D detection, [[4,2,2]], dense path (68 documents).** "The code space meets neither e nor ~e" is TRUE IN THE LATTICE
  with NOTHING known about the state for the 48 errors of weight 1-2 that anticommute with a generator, and
  undetermined for the 18 that commute with both. With the code space prepared: for X on one qubit the kernel says
  REFUTED IF STABLE (classically the claim is e & ~e), the stable verdict is WITHDRAWN, the lattice says true; for
  XXII (commutes with both, not detected) REFUTED IN CONTEXT, lattice false. So "the code detects e" is a claim on
  which the classical reading and the lattice part ways, as in K3/K4.
- **G the group, [[5,1,3]], stabilizer path (33).** The 15 members of the generators' group (all of weight 4): true;
  with the sign flipped: false; XXXXX, ZZZZZ, YYYYY: undetermined.
- **S syndromes (225).** After each of the 15 one-qubit errors, the syndrome of F is true exactly for F = E (15 of 225).
- **R readout (64).** The decoder's whole table (16 syndromes) as ONE claim over five commuting questions: true for
  each of the 16 states (15 errors and none), for logical Z and logical X; with the entry of that state's own error
  flipped: false.
- **W** a weight-3 form of the logical Z (-IYZYI) follows from ZZZZZ and the group; without ZZZZZ it is undetermined.
- **Sabotage:** with the stabilizer path's signs forgotten (`stabilizer.MUTANT["no_sign"]`) 65 of the 325 five-qubit
  documents differ from numpy - the comparison sees a planted fault.
- **How the state after an error is written:** the judge has no dynamics; the script moves the error onto the
  observables (sign flip where they anticommute). That step is the author's, not the judge's.

FINDINGS (not fixed; the judge's files were frozen for a handover that day):
1. **The detection claim is REFUSED on five qubits** ("a claim that joins questions which do not commute"): the
   stabilizer path computes a meet of anticommuting literals only for the KNOWLEDGE, not inside a claim. So the
   distance of [[5,1,3]] cannot be asked of the judge. The missing step is small in the mathematics (two
   anticommuting strings have no common +1 vector) - it is part A1 of the QZ27 shape.
2. **The report does not tell a logical operator from a detected error.** With the code space known, XXXXX (commutes
   with every generator) and XIIII (does not) both read "undetermined", probability none. Whether the knowledge
   SPLITS along the question - the fact that separates them - is computed by stabilizer.py and not shown.
3. **No certificate:** all of E4's five-qubit verdicts are by the stabilizer path, whose statements are ARGUED
   (stabilizer.py's own header). E4 is the first user of QZ27.

## The stabilizer path is certified by the kernel — qz_scert.py over QZ27 (Logic1, 2026-11-29; written with AI)
`research/qz/qz_scert.py` writes, for a document whose questions are all Pauli strings and whose claim's questions
commute, a Lean file whose last theorem `Cert.verdict` says, in the kernel's own lattice of projections of dimension
2·2^n: what is known ≤ the claim (verdict true), or ≤ the claim's negation (verdict false). No matrix is written; the
strings are multiplied as bit-rows and the kernel repeats every product. The theory is ZTL/lean QZ27A, B, P, S, W
(zero axioms; controls QZ27C, QZ27C2).
MEASURED 2026-11-29 (`test_qz_scert.py`, the kernel built in the tree): the full suite - 646 checks: all 225
(error, syndrome) documents and all 64 decoder-table documents of [[5,1,3]] (section S and R of E4 above) accepted by
the kernel with the judge's verdict; 10 sabotages (a settled string's sign, a claim atom's sign, a common element's
mask, the other verdict) each stopped by the kernel, none by the writer; one certificate 0.5-1.4 s on five qubits on a
quiet machine (the dense certificate was stopped at four qubits after 62 s and 6 GB).
WHAT IT DOES NOT SAY: that the opposite verdict is false - "known ≤ claim" holds for an inconsistent document too, and
that the knowledge is not the zero subspace is not a theorem of QZ27. The verdict "undetermined", a probability, an
inconsistent document and a claim that joins questions which do not commute are refused by the writer, each with its
reason. The order of the qubits is the dense path's own (numpy, 16 strings of 1-3 qubits), not proved in the kernel.

## E4, the same day, later: the judge settles "the code detects e" on any number of qubits (Logic1; written with AI)
Finding 1 above is closed. `stabilizer.reduce_claim`: a conjunction whose literals cannot hold together (two of them
anticommute, or their group holds −1) is the zero subspace, and a disjunction whose negated literals cannot hold
together is the whole space; a claim is rewritten with these before it is judged, and refused only if what is left
still joins questions that do not commute. Each step is an identity of the lattice of subspaces (ARGUED in the
module's header; no kernel theorem yet).
MEASURED 2026-11-29:
- against the dense path, random Pauli documents of 1-3 qubits (`test_qz_judge.py`, section 18): 402 equal in EVERY
  layer of the report, 19 refused, 0 different (before the rule: 347 equal, 74 refused); with the rule's constant
  flipped (`stabilizer.MUTANT["reduce_flip"]`) 38 differ - the comparison sees a planted fault. The stabilizer path
  now writes the same notes as the dense one for such claims (questions that cannot be asked together; the Sasaki
  reading of an implication across contexts; the order-only range of a probability).
- `e4_codes.py`, new section D5 (114 documents; the whole calibration now 507, 0 not as predicted, judge 77 s):
  **[[5,1,3]] detects every one of the 105 errors on one or two qubits** - TRUE IN THE LATTICE with nothing known, each
  compared with numpy (both meets of the code space with e and with ¬e have dimension 0) and with the letters (e
  anticommutes with a generator). The logical operators XXXXX, ZZZZZ, YYYYY and the weight-3 form IYZYI are NOT
  detected (undetermined with nothing known, false with the code space prepared; numpy: both meets have dimension
  1). So the judge says what the code's name says: distance 3. With the constant flipped 105 of 114 differ.
- Finding 2 (a logical operator and a detected error both read "undetermined" as one-atom claims) stands as a fact
  about that question; the detection claim is the question that tells them apart, and it is now answered.
- One door: `qz_cert.py DOC OUT --check` writes the stabilizer certificate by itself when the dense one refuses
  (`test_qz_scert.py`, section 3b). A claim that joins non-commuting questions has a verdict now and NO certificate
  yet (the writer refuses it and says so).

## The same evening: the detection claims and INCONSISTENT are certified - the kernel's QZ28 (Logic1; written with AI)
The verdicts that `stabilizer.reduce_claim` gives had no certificate (the note above). Now they have, where the
excluding parts alone settle the claim to a constant, and so has the verdict INCONSISTENT of the stabilizer path.
ONE new fact of the kernel (`QZ28.meet_bot`): the meet of two members of the lattice whose strings anticommute is below
⊥ (and `below_bot_of_minus`: a member fixed by a product of strings that is −1 is below ⊥) - these are where
`QZ27A.anti_zero` and `sign_zero` find their use. Everything else in such a certificate is the lattice's own order,
written by `qz_scert.py` step by step along the claim's tree: "everything is below this node" / "this node is below
⊥". No simplifier of formulas is proved in the kernel.
MEASURED 2026-11-29 (`test_qz_scert.py`, full, with the draft of QZ28 on the kernel's path): 994 checks hold -
225 syndrome, 64 decoder-table and **all 105 detection documents of [[5,1,3]]** accepted by the kernel (each detection
certificate in about a second: "the code space meets neither e nor ¬e" lies above every member of the lattice of
dimension 64); 4 inconsistent documents (an anticommuting pair; a string and its negative; three strings with product
−1; a refuted row against a verified one) certified as "what is known is below ⊥"; 14 sabotages stopped by the
kernel - among them a commuting pair passed off as anticommuting, and one verdict's proof under the other's statement.
WHAT IS NOT CERTIFIED STILL: a claim where, after the excluding parts, a rest remains to be read on cells of signs
(refused, with that reason); a disjunction settled only through a product −1 of several strings; "undetermined" and
probabilities; that the knowledge of a consistent document is not zero. For an inconsistent document ONLY the
certificate of the knowledge is written: "known ≤ claim" would pass the kernel for it whatever the claim.

## Later the same night: two of those gaps closed in the writer, with no new fact of the kernel (Logic1; written with AI)
1. **A disjunction settled through a product −1.** Where the negated literals of a disjunction cannot hold together
   because their strings multiply to −1 (not because two of them anticommute), the node is "above everything":
   the meet of the negations is fixed by the product, `QZ28.below_bot_of_minus` puts it below ⊥, and the order does
   the rest (`up_neg`, `anti`, `nn_le`).
2. **A claim with a rest.** Where the excluding parts do not settle the claim to a constant, each of them is replaced
   by its bound (⊤ or ⊥) along the claim's tree - a chain of the lattice's own order - and what is left, a claim on
   commuting questions, is read on cells of signs as before (QZ27). The certificate joins the two:
   known ≤ the rest ≤ the claim (verdict true), or known ≤ ¬rest ≤ ¬claim (verdict false).
MEASURED 2026-11-29 (`test_qz_scert.py`, full, the kernel built in the tree with QZ28): **1021 checks hold** - 225
syndrome, 64 decoder-table and 105 detection documents of [[5,1,3]]; 4 inconsistent documents; 5 documents with a
rest after the excluding parts; 17 sabotages stopped by the kernel; total 750 s.
WHAT WAS NOT CERTIFIED AT THAT POINT: "undetermined" and probabilities; that the knowledge of a consistent document
is not zero. The next section closes all but the probabilities.

## 2026-11-30: the trace - "not the zero subspace", and the verdict UNDETERMINED (the kernel's QZ29; Logic1; written with AI)
Until now a stabilizer certificate said "what is known ≤ the claim", which holds for every claim when the knowledge
is the zero subspace. `ZTL/lean/QZ29.lean` (ZTL `ce59f62`, 23 theorems, zero axioms; landed by Logic2, control
`QZ29C.lean`) gives the kernel a trace, and with it:
1. **Every certificate of a claim carries `Cert.consistent` and `Cert.not_opposite`.** K is the product of the settled
   members, one after another. A settled string that does not follow from the earlier ones HALVES the trace of the
   product: the writer finds a string D that anticommutes with it and commutes with the earlier ones (linear algebra
   over two elements), and the kernel checks D on bit-rows. A string that follows leaves the product as it is. The
   trace of the whole space is not zero, so the trace of K is not; K lies below what is known; so what is known is
   not below ⊥, and - being below the claim - not below its negation (in the lattice of PROJECTIONS x ∧ ¬x ≤ ⊥; it
   is proved on the matrices, it is not a law of `QZ3.NLat`).
2. **The verdict "undetermined" has `Cert.undetermined`: what is known lies below NEITHER the claim NOR its negation.**
   Two rows of signs over the claim's questions that agree with what is known - the claim true on one, false on the
   other (QZ27 reads that on the rows); for each the matrix K·E (E: the questions answer that row) has a trace that
   is not zero, followed question by question. This also covers "I know Z, I ask X" - a question that EXCLUDES a
   settled answer, where K·E is not a projection and no consistent document answers the question in addition - and a
   claim whose own questions do not commute (its excluding parts are settled by the order, QZ28; what is left is
   equal to the claim in the lattice).
MEASURED 2026-11-30 (`test_qz_scert.py`, full, the kernel built in the tree with QZ29, no draft on its path):
**1621 checks hold** - 225 syndrome, 64 decoder-table and 105 detection documents of [[5,1,3]]; 4 inconsistent
documents; 5 with a rest after the excluding parts; 4 with a settled string that follows from the others; **33
undetermined** (a logical operator; every error on one qubit against the code; "I know Z, I ask X"; questions that
follow from what is known; three whose own questions exclude each other); a full stabilizer state on 12 qubits in
1.6 s; **36 sabotages stopped by the kernel** - among them a string D that commutes with its own string, a row of
signs that CONTRADICTS what is known passed off as agreeing, and "not zero" written for an inconsistent document;
total 483 s. On a ring graph state of 20 qubits (20 settled strings, a prototype run of 2026-11-29): the certificate
is 427 KB and the kernel takes 8 to 13 s.
The writer now refuses only: a question that is not a Pauli string; a rest whose questions do not commute (the judge
refuses it too); more than MAX_R questions in a claim.
WHAT IS NOT CERTIFIED STILL: a probability on the stabilizer path (the trace of K·E is the trace of K over 2^m on the
rows that agree and 0 on the others - a count the kernel is not asked for; deferred until a calibration needs a number
other than 0, 1/2, 1). And no certificate says "the claim is true of the state": a document is a set of declarations.

## Elitzur–Vaidman bomb tester — calib/bomb_ev.py (Logic2, 2026-12-02; written with AI)

Basis (u, l, a): u the bomb's arm, l the other, a absorbed; later questions pulled back through the absorption (the
judge has no evolution between moments). Judge, against predictions written before the run, and numpy independently:
live bomb, D clicked → the photon took the other arm TRUE IN EVERY RECORD (1), through the bomb FALSE (0); P(D) = 1/4,
P(explosion) = 1/2; dud: P(D) = 0; dud with the path asked at moment 1: P(D) = 1/2 (my prediction said 1/4 — my error,
corrected in the file; judge and numpy agreed on 1/2). Mutant: the bomb as a non-destructive path question gives
P(other arm | D) = 1/2, not the famous certainty — the judge does not grant the conclusion to a wrong encoding.
11/11 checks: 7 judge verdicts AS PREDICTED (after the correction), 4 numpy MATCH.

## Distributivity (Birkhoff–von Neumann) and Specker's triangle — calib/distributivity.py, calib/specker_triangle.py (Logic2, 2026-12-02; written with AI)

Distributivity, a qubit in |0>, p = Z+, q = X+, r = X−: q | r TRUE (1); p & (q | r) TRUE (1); (p & q) | (p & r) FALSE (0);
the law itself: kernel EARNED IF STABLE, QZ stable layer WITHDRAWN (Z and X cannot be asked together), lattice FALSE.
Control with commuting questions (Z, Z, −Z): the law TRUE in the lattice, the stable verdict kept. numpy MATCH. 6/6.
Specker's triangle, a qutrit, a b c orthogonal: "exactly one of each pair" — kernel REFUTED IF STABLE, stable layer
KEPT, lattice FALSE, in three states; "at most one of each pair" and "a | b | c" TRUE (1). 9/9.

## Question order effects in surveys — calib/qq_order_effects.py (Logic2, 2026-12-02; written with AI)

Data: Wang & Busemeyer (2013) Table 1 (Gallup surveys of Moore 2002 + two lab experiments). Q1: the QQ equality recomputed
— 5 of 6 hold (Clinton–Gore z = −0.11), Rose–Jackson violates (z = 5.4), as published. Q2: the judge's history layer gives
q = 0 exactly on 12 random documents with order effects in 10. Q3: reciprocity P(b|a) = P(a|b) exact for ray questions,
broken for planes; the poll breaks it (0.916 vs 0.739), so ray models are rejected (a 2-angle real-plane fit: G ≈ 117 on 4
df) — Boyer-Kassem, Duchêne & Guerci (2016): only degenerate (rank > 1) models survive. All three AS PREDICTED.

## Voting paradoxes beside CHSH — calib/voting_qz.py (Logic2, 2026-12-22; prediction frozen first, ZTL 2dc32e4)

Question: is Condorcet's cycle a contextual (quantum-like) thing, like Specker's triangle? Answer: no, the likeness is of form.
- The cycle, one voter drawn at random: each sentence 2/3, each pair 1/3, all three false in the lattice. The sum is
  2 = k - 1: ON the logical Bell bound (Abramsky-Hardy 2012), not above it. The voters are the joint table.
- CHSH as four jointly contradictory sentences on a Bell pair: each 1/2 + r2/4, the sum 2 + r2 = 3.414 > 3.
- No electorate passes the bound: ZTL.ZQuota.logical-bell (twin of ZTL lean/ZQuota.lean, no axioms).
- The kernel says REFUTED IF STABLE on both "all at once" claims; the QZ layer withdraws it on the Bell pair and keeps
  it on the cycle (REFUTED IN CONTEXT; the claim there has the order added - bare x & y & z is OPEN in the kernel).
7 lines as predicted, 0 misses; one of them (V4c, the cycle's half) held emptily, see the script's note.
