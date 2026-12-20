# QZ: a system of two logics — quantum logic and ZTL — in one judge

**V. Reznik. Preprint, v1.1.0 — 2026-12-20. DOI:
[10.5281/zenodo.25446649](https://doi.org/10.5281/zenodo.25446649)** (v1.0.0: [10.5281/zenodo.24730388](https://doi.org/10.5281/zenodo.24730388))

*Code: [github.com/inventor1975/QZ](https://github.com/inventor1975/QZ) (the judge, its tests, the calibration, the
Agda twin). Lean proofs: [github.com/inventor1975/ZTL](https://github.com/inventor1975/ZTL), `lean/QZ*.lean`,
`lean/ZFine*.lean`, `lean/QOF.lean`, `lean/Sqrt2.lean`. The readable account: [ztljudge.com/qz](https://ztljudge.com/qz/).*

## Abstract

QZ is a system of two logics read together by one judge: quantum logic — the lattice of subspaces, in which
questions that cannot be asked together have no common truth table — and ZTL (Zero-Trust Logic), a logic for claims
over data one does not own, where an unchecked atom may change between two reads, each occurrence is read on its own,
and a verdict says what it rests on. Neither logic is changed and no new logic is proposed: the ZTL kernel keeps its
verdicts, quantum logic keeps its lattice, and QZ reports both on the same document — rows that name observables or
subspaces, some of them measured, and a claim — with theorems that say where they meet. The judge reads every claim
three ways: *strict* (the kernel's own
verdict, with nothing assumed about questions nobody asked), *if stable* (as if every answer existed before it was
asked: one table of values), and *in the lattice* (the claim and what is settled as subspaces). We prove or formalize in
Lean 4, on the empty axiom list — known results among them, cited where used — that a strict verdict holds, for a marking
of the atoms that agrees with the state, in every bounded lattice whose negation reverses the order and satisfies
x ≤ ¬¬x (Dunn's quasi-minimal negation); that the stable verdict holds where what is settled splits along the unchecked questions, and that
a subspace splits along a question exactly when their projections commute; that the Born weight is a probability in a weak sense — monotone,
complement-respecting, between 0 and 1 — on the lattice of symmetric projections of every dimension, and additive over
the two cells of a splitting; and Fine's theorem, with marginals, in both directions. These readings are proved for real symmetric
projections over ℚ and a few real quadratic fields; complex amplitudes are carried as real matrices of twice the size,
and the subspaces closed under "times i" are proved to form a lattice of their own in every dimension, with the same
Born weight and the same splitting criterion; Hermitian forms as such are not formalized. Since v1.0.0 the judge also
reads mixed states given as ensembles, unitary evolution between moments, published estimates with their errors (among
them an entanglement witness for two qubits), and counts on claims about a record; for each, a certificate lets the
kernel re-check the arithmetic, while the probability rule behind a verdict from data is a premise. Proved separately:
Heisenberg = Schrödinger for a record with a step between its questions, and Peres' criterion for two qubits, which the
entanglement certificate cites rather than applies. Where the readings disagree, the disagreement names an assumption: the 18-ray
Kochen–Specker set is refuted if stable and — immediately, since each occurrence is read on its own — never refuted
strictly where none of its rows is verified (both proved), and true in the lattice (proved, given its
orthogonality, which is checked by exact integer arithmetic outside the kernel). The judge is calibrated against published results — contextuality sets, Hardy, CHSH and Fine, records in time, three quantum codes, the
Elitzur–Vaidman bomb tester, distributivity and Specker's triangle, and question-order effects in published surveys (and the published values the work leans on are recomputed
independently, a check of the recomputation, not of the judge) —
where possible with an independent computation and a deliberately wrong input that must change the verdict; its
verdicts on counts from an IBM quantum computer are shown as a demonstration, not as calibration. The kernel side is 57 Lean modules with 1,799 theorems; each module has a
twin in Agda under `--safe --without-K`. No new physics is claimed. What is offered is a bridge: in the judge's encoding,
the value-definiteness assumption behind both non-contextuality and local realism is one grade, "if stable", and the
verdict names it; physically the two assumptions differ (locality is not part of it), and the encoding does not
represent locality.

## What changed since v1.0.0

- **New layers of the judge** (§6): mixed states as ensembles; unitary evolution between moments; functionals from
  published estimates with a declared error rule; an entanglement verdict for two qubits from published coefficients;
  counts on claims about a record. Each has a certificate writer whose output the Lean kernel re-checks.
- **New theorems** (§7): Heisenberg = Schrödinger for a record with a step between its questions (`QZ30`); Peres'
  criterion for two qubits (`QZ31`); the exact steps of the trace on the stabilizer path (`QZ32`); "times i" in every
  dimension (`QZ17N`); and, outside the readings, a quantum hint on paradoxes (`QZLiar`, `QZCarousel`, `QZLoop`) and laws
  that no finite model keeps (`QZInfinity`).
- **A correction.** v1.0.0 listed `QZ2` among the readings, and `QZ1` computed the strict verdict with strong Kleene
  logic. That was a stand-in from before ZTL's pure branch, and ZTL's table is not Kleene's: there ¬Z = F and every
  compound is T or F. On 2026-12-13 `QZ2` was deleted, and `QZ1` was rewritten on ZTL's own reading, with its four
  theorems kept by name. The strict reading of §4 was always `QZ3`, so no result stated in v1.0.0 changes. The one `QZ1`
  theorem v1.0.0 cited, `QZ1.stable_refuted_by_lattice`, keeps its formula and its content (true under every cleaning,
  not earned strictly, ⊥ in the lattice); its strict part is now stated in ZTL's reading instead of Kleene's U. (ZTL's
  values differ from Kleene's; the forced outcome behind EARNED and REFUTED coincides with strong Kleene's, §11.)
- **A second correction, to §8.** v1.0.0 said that on re-running the calibration every case printed `[AS PREDICTED]`.
  Two lines did not; neither is a wrong verdict (§8 says what they are).
- **A narrowed gap.** v1.0.0 said that complex subspaces forming a sublattice with the Born weight preserved was
  "argued, not proved". It is proved (`QZ17`, and `QZ17N` for every dimension); §7 now says what remains.
- **New calibration** (§8.7): the Elitzur–Vaidman bomb tester, distributivity and Specker's triangle, and
  question-order effects in surveys.

## 1. Introduction

A physicist's claim about a quantum system is a sentence over questions: "spin up along Z", "the parity of XX is +1",
"in every basis exactly one direction is yes". Some of these questions were asked and answered; most were not. A
classical reader assigns every question a value anyway; from that assumption and the orthogonality or product
constraints of the questions Kochen–Specker contradictions follow, and together with locality (for Bell, Hardy and GHZ) the non-locality theorems. A quantum reader assigns values
only to subspaces and reads the claim in a lattice where the distributive law fails.

QZ is a system of two logics, read together by one judge. The first is quantum logic as it is — the quantum reader's
lattice (Birkhoff and von Neumann 1936). The second is ZTL, built for a different problem: claims about data a program
does not own (a configuration value, a sensor, a field another service may change between two reads). Its rule is that truth is never granted on credit. An unchecked
("dirty") atom has the value Z, each of its occurrences is read on its own, and a connective returns T only if T is
forced under every classical reading of its dirty arguments, F otherwise (the ZTL preprint, v2.1.7, DOI
10.5281/zenodo.24729956). The judge reports not only the value but its standing: EARNED, REFUTED, EARNED IF STABLE,
REFUTED IF STABLE, ON CREDIT, OPEN.

The observation behind QZ is that the judge's IF STABLE — "true once every dirty atom is fixed to one value, either
value" — encodes the assumption of non-contextual value definiteness, under one convention of the encoding: the same
ray or observable is the same atom in every context. Then every question has one answer, whichever other questions are
asked with it (constraints inside a context, such as the product rule of the Peres–Mermin square, enter
through the claim's formula). So ZTL already contains the classical reader of quantum paradoxes, as one of its grades,
and labels it. This correspondence is an interpretation of the encoding, not a theorem about physics. QZ joins the
two logics in one judge without merging them, and proves how far each verdict of one reaches in the other.

This paper describes what QZ does (§3–§6), what is proved (§7), what it was checked against (§8–§9), and what it does
not do (§10). Everything stated as *proved* is a theorem of the Lean kernel on the empty axiom list, with its hypotheses
named where they matter; that the formal statement says what the prose says is checked by reading; everything stated as
*measured* is the output of a script in the public repository, run on the date given; everything else is marked as
argued or as an interpretation.

## 2. ZTL in brief

A ZTL document is a list of rows and a claim. A row names an atom and says whether it is *verified* (with a ground: the
act that checked it), *refuted*, or *unverified*. The claim is a propositional formula over the atoms. Atoms take the
values T, F and Z (an unverified atom is Z). ZTL has two things that must not be confused. Its *matrix* is
compositional: every connective is two-valued and returns T exactly when T is forced under every classical reading of
its dirty arguments, F otherwise; so no compound takes Z, and on clean data ZTL is classical logic (Lean:
`evalF_agrees`, `ztl_taut_is_classical`). The matrix value can over-grant under negation: with x and y dirty,
`x & y` is F and `~(x & y)` is T, though the reading x = y = T makes it false. The judge therefore reports not the matrix
value but a *disposition*, computed on the whole formula:

- EARNED / REFUTED — the *forced* T / F: true (false) under every reading of every occurrence of the dirty atoms;
- EARNED IF STABLE / REFUTED IF STABLE — not forced, but T (F) under every *cleaning*, i.e. every completion of the
  dirty atoms by T or F, one value per atom;
- ON CREDIT — the matrix value is T, but the cleanings disagree (the over-grant above is ON CREDIT);
- OPEN — the matrix value is not T, and the cleanings disagree.

So `~(x & y)` on dirty x and y is ON CREDIT, and `z & x` with z verified and x unverified is OPEN. Since
2026-11-30 the judge also searches formulas whose cleanings are too many for its exact pass, with a conflict-driven
searcher whose refutations are LRAT certificates checked by a twin of a Lean checker proved sound; what it does not
settle is reported as UNSEARCHED. (The running checker is a Python twin of the Lean checker; the soundness proof is of
the Lean one.) In QZ the *strict reading* is the kernel's EARNED / REFUTED. It is conservative by design: with each occurrence read on its own, `x | ~x` on an
unchecked x is not forced, so EARNED says little about formulas whose dirty atoms occur twice, and much about formulas
that rest on verified rows.

## 3. A quantum document

In QZ a row may name a **question** instead of an ordinary statement: an observable written as a Pauli string with an
optional sign (`Z`, `XX`, `-ZZI`; the atom says "this observable shows +1"), or a subspace given by a spanning list of
vectors with exact entries in ℚ, ℚ(√2), ℚ(√3) or ℚ(√6) (the judge's parser; the kernel's fields also include ℚ(√5),
which the judge does not yet read). A verified row settles that the system lies in the "+1" part of
that question. A row may also carry data — a degree (`0.9`, `[0.4,0.6]`) or counts from a run (`16812/20000`) — which
settles nothing: the judge compares it with the probability the state gives (§5, CONFLICT). *An assumption every
lattice verdict rests on:* in a document without moments, all verified rows are properties of one state at one time.
A physicist who measured Z and then X and found + twice should not write two verified rows — z ∧ x is the zero
subspace, and the document would be INCONSISTENT — but a record in time (§6), which gives the moment each question is asked and the run
it belongs to.

    rows:  z  "the qubit is up along Z"
              observable Z, verified (ground: run-1)
           x  "it is up along X"
              observable X, unverified
    claim: x

The judge answers **OPEN (probability 1/2)**. For one qubit "up along Z" is one state, so the document settles that
state; in it the answer "up along X" has probability exactly 1/2 by the Born rule, computed with fractions, not floats
(measured 2026-12-01, `qz_judge.run`). The kernel's own verdict on the same document is also OPEN, in its own sense: x is
unverified, so nothing about it is forced. The lattice's OPEN ("neither inside nor in the complement") is a different
condition; the report says which layer each word comes from. On the same rows the claim `z | x` is EARNED by the kernel
and true in the lattice; `z & x` is OPEN for the kernel (it has nothing to say) and FALSE IN THE LATTICE, probability 0
for one state — which is not the probability of finding Z then X both +, a sequential question (§6). The readings do not
conflict: the strict reading is silent where the lattice speaks.

The lattice behind the quantum reading is the lattice of subspaces (equivalently, of orthogonal projections). In it the
distributive law fails: with z and x read as their subspaces on one qubit, `z ∧ (x ∨ ¬x)` is z, while
`(z ∧ x) ∨ (z ∧ ¬x)` is the zero subspace (Birkhoff and von Neumann 1936).

## 4. Three readings of one claim

QZ reads every claim three ways and reports all three, with the verdict word that names the reading.

**Strict — the kernel's own verdict.** Nothing is assumed about questions nobody asked; each occurrence of an unchecked
atom is read on its own. *Proved* (`QZ3.earned_sound`, `QZ3.refuted_sound`): for a marking that agrees with the state
(an atom marked T lies above the state, an atom marked F has its negation above it, an atom marked Z is free), every
formula the kernel calls EARNED lies above the state and every formula it calls REFUTED has its negation above the
state, in every bounded lattice with an order-reversing negation satisfying x ≤ ¬¬x. Neither x ∧ ¬x = ⊥ nor
distributivity is needed: lattices of subspaces, Boolean algebras and Heyting algebras all qualify. As an order
condition on the negation this is the quasi-minimal negation of Dunn's kite of negations (Dunn and Zhou 2005, as
summarised by Holliday 2023, footnote 9, where ultraweak pseudocomplementation is quasi-minimal negation with ¬1 = 0);
the class is known, and what is ours is the theorem that the ZTL kernel's verdicts are sound over all of it.

**If stable — as if every answer existed before it was asked.** This is the kernel's IF STABLE: classically true (false)
under every cleaning, one value per atom. A quantum lattice can refute it (`QZ1.stable_refuted_by_lattice`). Two facts
are proved. *A subspace splits along a question — s ≤ (s ∧ x) ∨ (s ∧ ¬x) — exactly when their projections commute*
(`QZ12.splits_iff_comm`, for the lattice of all symmetric projections over any ordered field of the kernel with an
inverse and a test for zero, in every dimension; this is the commutativity relation of orthomodular lattices, a C b iff
a = (a ∧ b) ∨ (a ∧ ¬b), which for projections means PQ = QP — a known fact, here formalized;
`QZ9.comm_split`, `QZ9.split_comm`). *Where what is settled splits along the claim's unchecked questions — along the
first, each part along the next, and so on — the IF STABLE verdict holds in the lattice* (`QZ4.stable_sound`,
`stable_sound_under`), a sufficient condition, not a necessary one: it is exact only in the sense of one named formula
(`QZ4.split_is_exact`). Splitting along a list is more than commuting with each question: if the whole space splits along
a list, the first question commutes with every later one (`QZCtxS.first_commutes`), so where nothing is settled the
unchecked questions must commute with one another. QZ keeps an IF STABLE verdict, as EARNED IN CONTEXT or REFUTED IN
CONTEXT, where the splitting holds, and marks it WITHDRAWN where it does not. A withdrawn verdict is not claimed to be
wrong; it has lost its ground.

**In the lattice — the quantum reading.** The claim becomes a subspace, what the document settles becomes a subspace,
and the verdict says whether the second lies inside the first (TRUE IN THE LATTICE), inside its complement (FALSE IN THE
LATTICE), or neither (OPEN). When one state is settled, OPEN carries the exact Born probability. *Proved*: the
symmetric projections of every dimension form a lattice (Gram–Schmidt as projections), and the Born weight ψᵀPψ is a
probability on it in the weak sense of the kernel's layer of probabilities — monotone, negation to complement, between
0 and 1, 1 at the top and 0 at the bottom — `QZ12.born_prob_all` (the scale is the field itself with ψᵀψ as one;
nothing is clamped); additivity over the two cells of a splitting is proved separately (`QZ8.born_split`, `QZ7`), while
additivity over arbitrary orthogonal families, as in quantum measure theory, is not stated; a subspace given by a spanning
list is its projection (`QZ14`). (The complex structure — the projections that commute with "times i" — is proved to be a
lattice of its own in every dimension, with the Born weight and "splits exactly when they commute" (`QZ17`, `QZ17N`);
the readings run in the real lattice, see §7, *Scope*.)

**Reading an implication across contexts.** The kernel reads `p -> q` as `~p | q`. In a non-distributive lattice that
implication has no modus ponens: `¬M ∨ N` can be the whole space while ψ ∈ M and ψ ∉ N. The judge therefore reports,
for an implication between questions that do not commute, both readings: as `~p | q` and as the Sasaki hook
`~p | (p & q)`, which keeps modus ponens (named after the Sasaki projection, Sasaki 1954; as the conditional of
orthomodular logic, Hardegree 1981). That the Sasaki reading blocks the classical inference in Hardy's argument is
known; what calibration showed (§8.3) is a reading trap in the judge's own report: the inference is TRUE IN THE LATTICE
as `~p | q` and FALSE, probability 0, as the Sasaki hook, so "TRUE IN THE LATTICE" for an implication across contexts
does not mean that the inference holds in the state. The judge now prints both.

## 5. What the judge says

The theorems are about the Lean definitions. The verdicts a user sees are computed by the Python judge, which is not
proved (§10). What a verdict inherits from a theorem therefore depends on where it came from:

- the kernel's dispositions (EARNED, REFUTED, … IF STABLE) are computed by the ZTL judge, whose agreement with the Lean
  definitions is a measured cross-check (the ZTL preprint: the same 611 questions put to Python and Lean, zero
  divergences), not a proof;
- the lattice verdicts are computed in Python with exact fractions; where a *certificate* is written (§6), the Lean kernel
  re-checks the verdict from integer data, and the certificate is accepted only if every theorem in it prints as
  depending on no axioms — such a verdict inherits the theorem for the matrices printed in it; that these
  are the document's (parsing, the real representation of complex amplitudes, the writer) is Python, not proved;
- the splitting test behind EARNED IN CONTEXT / WITHDRAWN, and the record verdicts (TRUE / FALSE IN EVERY RECORD,
  NO ONE RECORD), are computed in Python; the record weights have kernel theorems (`QZ24`, `QZ26`) and certificates for
  some documents;
- statistical verdicts (AT 0.99, CONFLICT, and the verdicts from data of §6) are Python arithmetic. For three of them
  — a functional from data, the entanglement verdict, counted claims about a record — a certificate lets the kernel
  re-check the arithmetic from the data to the verdict: the estimates, their errors, the intervals, and, for the
  Gaussian rule and Hoeffding's, that the multiple of the error is large enough (`ZExpNatCert.quantile_sound`, a bound
  on a partial sum of the exponential series; the step from it to the tail probability is prose). Some inputs are
  repeated in the certificate as literals and checked by eye, not derived in the kernel: the functional's coefficients
  and its classical bounds, the witness's weights. The probability rule itself (Hoeffding's inequality, Chebyshev's, a
  Gaussian tail) is a premise, not a theorem; so are unbiased estimates and true stated errors.

In §8 only the cases of §8.6 were re-checked by kernel certificates; the other calibration verdicts are the Python
judge's.

| Verdict | What it rests on |
| --- | --- |
| EARNED / REFUTED | the kernel's own; by the theorem of §4 it holds in every lattice of the class, for the Lean definitions |
| EARNED IN CONTEXT / REFUTED IN CONTEXT | the kernel's IF STABLE, kept because what is settled splits along the unchecked questions |
| WITHDRAWN | an IF STABLE verdict where that splitting fails |
| TRUE / FALSE IN THE LATTICE | what is settled lies inside the claim's subspace / its complement |
| OPEN (probability p) | in the lattice, neither; p exact (Born) when one state is settled (the kernel's OPEN is its own word: the matrix value is not T and the cleanings disagree) |
| TRUE / FALSE IN EVERY RECORD | measurements in time: every record that can happen says so |
| NO ONE RECORD: THE CLAIM JOINS RUNS | the claim's questions belong to different runs |
| INCONSISTENT | the settled answers cannot hold together |
| a verdict followed by AT 0.99 | the verdict rests on counts, at their confidence (Hoeffding 1963) |
| CONFLICT AT 0.99 | the counts disagree with the exact probability the state gives |
| ABOVE THE CLASSICAL MAXIMUM AT c / BELOW THE CLASSICAL MINIMUM AT c / NOT SHOWN AT c | a functional from counts (Hoeffding) or from published estimates (under a declared error rule) against its classical range (§6); NOT SHOWN without "AT c" when the functional's terms are tautologies of a joint reading |
| ENTANGLED AT c / NOT SHOWN AT c | a two-qubit witness from published coefficients: the whole interval lies below 0 / it does not (NOT SHOWN is not "separable"); given only for a witness named in the document; a vector found from the data earns no level (§6) |
| CONFLICT AT c / AGREES AT c / NOT CONTRADICTED AT c / NOT COMPARED, on counted claims about a record | the counts' intervals against the claims' sequential probabilities (§6) |
| UNSEARCHED | the kernel's search did not settle the cleanings within its limit; the verdict is still given |
| REFUSED | by form; the note says why |

## 6. Beyond one state: time, certificates, many qubits

**Measurements in time.** A document may say when each question is asked and in which run. The outcomes of measurements
made one after another form a record; with the state updated after every outcome (Lüders 1951), a record X₁, …, X_m has in
a state ψ the weight ⟨ψ|X₁⋯X_m X_m⋯X₁|ψ⟩. *Proved*: the weight is this sandwich for any number of steps, and a record
whose weight is zero cannot happen (`QZ24`); the probability of a claim given what is recorded, the same number in
every state of the knowledge, from integer identities (`QZ26`); for dichotomic (±1) observables a sequential correlation is a Jordan product, and
Leggett–Garg's K₃ = 3/2 exactly, over ℚ(√3), for ideal projective measurements, with the free evolution between them
written as changed observables (`QZLG`). A claim whose questions belong to different runs gets no QZ
verdict of truth: NO ONE RECORD: THE CLAIM JOINS RUNS (the kernel's own disposition, which knows nothing of runs, is
reported beside it).

**Certificates.** The lattice of §4 is computed by Gram–Schmidt, which the kernel cannot run on real documents. The
judge computes the projections; a writer prints them with witnesses; the kernel checks them by matrix products and
integer identities alone (`QZ18`: what makes a matrix the lattice's join, meet and complement, and then the verdict;
`QZ21`, `QZ21R2`, `QZ25`: the same with numbers in ℚ(√2) and other computable rings). A certificate is a Lean file
whose last theorem states the verdict (for a mixture, §6 below, the verdict is assembled from the components'
theorems); the kernel accepts it or not.

**Pauli strings on many qubits.** For documents whose questions are all Pauli strings, the judge takes a stabilizer
path that writes no matrix. *Proved*: Pauli strings as the kernel's real matrices of dimension 2·2ⁿ (complex
dimension 2ⁿ, carried as real numbers by a representation that preserves products, so strings with Y are included)
and their products (`QZ27P`, `QZ27B`); what
signs and anticommutation force, without matrices (`QZ27A`); the verdict "what is known lies below the claim" from
checks on rows of bits (`QZ27S`, `QZ27W`); two members whose strings anticommute meet at ⊥, which certifies
INCONSISTENT and "the code detects the error" (`QZ28`); and, through the trace, that what a consistent document knows
is not the zero subspace, which certifies UNDETERMINED (`QZ29`). These certificates are checks on rows of bits, not on
matrices: the kernel accepted one for a full stabilizer state on twelve qubits in 1.6 s (measured 2026-11-30). A
probability on this path is not yet certified: `QZ32` proves, as exact equalities over an ordered field of the kernel with
inverses, the steps of the trace that the writer counts (for a row whose generators form a chain, `2ʰ` times its trace
is the trace of the identity; for a dead row the trace is 0), but not that the writer's rows have that form, that they
partition the identity, or that the claim's probability is the sum of their weights.

**Mixed states (since v1.0.0).** A state may be written as an ensemble — weights and vectors, with a ground. The judge
reads the document once per component and puts the answers together: the lattice verdict is the verdict on the support
of the state, so it does not depend on the weights or on the way the state is written as a mixture, and the probability
is the weighted sum. Weights that are not positive or do not sum to 1 are refused. So is a mixture beside settled
questions, degrees, counts, runs, a functional or counted claims about a record: these are not read yet. A state given
as a matrix, and the partial trace, are not read. The certificate (`qz_mcert`) contains component certificates, whole: for "true" or "false", every component's,
each saying so; for "undetermined", two named witnesses, a component where the claim is not certain and one where its
negation is not. The mixture's verdict itself is not a Lean theorem: it is assembled from the components' theorems,
and the only theorem at the level of the mixture is the weighted sum of record probabilities, where they are
rational. A probability on a mixture at one moment is not certified. That the support of a positive mixture lies in
a subspace exactly when every vector does is the writer's design, argued, not a kernel theorem.

**Evolution between moments (since v1.0.0).** What happens between two questions asked one after another may be
written as a step: after moment 1 the state went through a unitary `U`, with a ground. The judge reads every question
asked later as pulled back through all the steps before it (a subspace `S` becomes `U†S`, its projection `U†PU`). It checks `U†U = 1` exactly. An
absorber or a loss is written as one more level of the space and a unitary on it, not as a step that is not unitary. A
step without a ground puts the verdict on credit. *Proved* (`QZ30.weight_evolve`): for a real `W` with `WWᵀ = 1 = WᵀW`,
a record of questions `Xs`, then the step `W`, then questions `Ys`, has the weight of the record `Xs` followed by the
`Ys` pulled back through `W` — Heisenberg's picture gives Schrödinger's weight, for any lengths. That a pulled-back
projection is again a symmetric projection was already `QZ17.good_cj`. A complex step is carried as its real
representation of twice the size. The certificate (`qz_ecert`) proves, for each step, the two premises of `QZ30` and `QZ17.good_cj` and an integer
identity for each pulled-back question, then contains the record's certificate; like the entanglement certificate below,
it cites these theorems rather than applying them. It takes rational steps only: a step with √2 in it (a Hadamard) is
read by the judge but not certified, and neither is evolution beside a mixture. Not read at all: a step that is not
unitary (a channel), and evolution on the stabilizer path.

**Published estimates (since v1.0.0).** An inequality between averages — a *functional*, whose classical range over all assignments of definite values the judge compares with a value (the Yu–Oh row of §8.2 is one) — may now be fed by data instead of a state: counts of runs,
or published values with their errors (a sigma for each, or a covariance). The writer must say how an error is read:
`gaussian` (the estimates are jointly normal, a premise; the multiple of the error used is the bound
`√(2 ln(1/δ))`, 3.03 at 0.99, wider than the normal quantile 2.58) or `chebyshev` (no premise about the distribution;
wider still). Both rules take the estimates as unbiased and the stated errors as true. The judge answers ABOVE THE
CLASSICAL MAXIMUM AT c, BELOW THE CLASSICAL MINIMUM AT c, or NOT SHOWN AT c. Where the data declare their outcomes
reconstructed rather than measured, through a named premise, the report's standing says the verdict holds only with
that premise.
The certificate (`qz_icert`) re-checks, on integers, the estimate, its error, the multiple of the error the rule needs
and the interval, for at most ten questions.

**Entanglement of two qubits from published coefficients (since v1.0.0).** A collider or a laboratory may publish the
spin state of a pair as averages of Pauli products with errors. For a separable state the partial transpose is
positive (Peres 1996), so `F = vᵀ ρ^{T_B} v ≥ 0` for every vector `v`. `F` is linear in the published averages, with exact
rational weights when `v` is rational. The judge says ENTANGLED AT c only for a vector `v` named in the document as
its witness, and only when the whole interval of `F` lies below 0; otherwise NOT SHOWN AT c, which is not a verdict of
separability. Without a named witness the judge still tries vectors (the lowest eigenvector of the point estimate and
the four Bell vectors); if one puts the interval below 0, the verdict stays NOT SHOWN AT c and the report shows the
vector, to be named and judged on data it has not seen — a vector chosen by the data earns no level. That a named
witness was chosen before the data is the document's premise; the judge cannot check it. The rule was added while
this paper was written, after a measurement: on a separable state at the boundary with Gaussian noise (σ = 0.05 on
each of 15 coefficients), the earlier judge, which gave the level to the vector it found, said ENTANGLED AT 0.99 in
212 of 1,859 trials, against 4 with a named witness; with the rule, 0 of 1,057 without a named witness and 1 of 1,057
with one (measured 2026-12-20; one state, one noise model). *Proved* (`QZ31.peres`): over any ordered field of the
kernel, a mixture of products of pure states with non-negative weights gives `Re F ≥ 0` for every `v`; and for the Bell
state, written unnormalised as `(|00⟩ + |11⟩)(⟨00| + ⟨11|)`, and `v = |01⟩ − |10⟩` the value is −2
(`QZ31.bell_value`; −1/2 with both normalised). The certificate (`qz_wcert`) re-checks the
arithmetic, and refuses a vector found from the data; it cites Peres' criterion rather than applying it, and that the weights are the ones for the named `v` is
computed outside the kernel. The converse — a positive partial transpose implies separability for two qubits (Horodecki
et al. 1996) — is not used and not proved.

**Counts on claims about a record (since v1.0.0).** A document with moments may carry counts on claims about its record
("`a & ~b` held in 20 of 447 runs"). Each claim's sequential probability is exact; the counts give an interval at a
confidence, by Hoeffding's inequality with the union bound over the claims. The verdict is CONFLICT AT c when some
claim's probability (or the whole range of it, where the state leaves it open) lies outside its interval, AGREES AT c
when every one lies inside, and otherwise NOT CONTRADICTED AT c or NOT COMPARED. The certificate (`qz_ncert`) covers
CONFLICT and AGREES only, and only when each claim has one exact rational probability: it contains the record
certificate for each claim and re-checks the intervals on integers.

## 7. What is proved

The QZ layer of the kernel is 57 Lean 4 modules in the ZTL repository with 1,799 theorems (the sum, over these modules,
of the theorems the axiom audit below enumerates; counted 2026-12-20 at ZTL commit `55b4907`): the readings (`QZ1`,
`QZ3`, `QZ4`, `QZ9`, `QZ12`–`QZ14`; and the complex structure `QZ17`, `QZ17N`), probability (`QZ5`–`QZ8`, `QZ10`,
`QZ11`), numbers (`QOF`, `Sqrt2`, `QZ15`, `QZ16`,
`QZ19` with ℚ(√3) and ℚ(√5), `QZTower`, `QZ25`), inequalities and contextuality (`QZ20`, `QZ22`, `QZ23`, `QZCtx`,
`QZCtxL`, `QZCtxS`, `QZCtxKS18C`), Fine's theorem (`ZFine`, `ZFineFull`), time (`QZLG`, `QZ24`, `QZ26`, `QZ30`),
entanglement (`QZ31`) and certificates (`QZ18`, `QZ21`, `QZ21R2`, `QZ27*`, `QZ28`, `QZ29`, `QZ32`, with controls `QZ27C`,
`QZ27C2`, `QZ28C`, `QZ29C`). Four modules are not used by the judge: `QZLiar`, `QZCarousel` and `QZLoop` (a paradox's
step read on amplitudes: a cycle of classical configurations, none of which rests, rests on a superposition with a phase
that is a root of unity) and `QZInfinity` (Heisenberg's commutation law has no finite model with Gaussian-integer entries
unless ħ = 0; Hilbert's hotel needs infinitely many rooms). Their readings, with what they do not say, are on
[ztljudge.com/ztl/theorems](https://ztljudge.com/ztl/theorems/), sections XLVI and XLVII.

**The empty axiom list.** Measured by the repository's continuous integration on 2026-12-18 at ZTL commit `8efdb46`
(between the two commits eight files changed, none of them Lean, the lakefile, the toolchain or the audit): the per-theorem audit (`inventory/axiom_audit.py`) prints `#print axioms`
for every theorem of the corpus and reports "ALL CLEAN: 6203 theorems across 311 modules, every one on the empty axiom
list". The QZ modules are among them, so no QZ theorem
depends on `propext`, `Quot.sound`, `Classical.choice` or `sorryAx`. The numbers are the kernel's own ordered field,
built on the empty axiom list and computing (`QOF`: the rationals in canonical form).

**The Agda twin.** Each module has a twin in Agda, in the QZ repository at commit `854ff4f` (of the 2,474 rows of
`Crosswalk.tsv` for these modules — rows name definitions and helper lemmas too, so they outnumber the 1,799
theorems — 2,336 name an Agda twin and the rest are marked as not needed) (Agda 2.9.0, no standard library), checked with `--safe` (no
postulate), `--without-K` and `--exact-split`; on 2026-12-20, on the public export, the guard reported "GUARD GREEN: layers kept, no
postulate, no warning". The same repository also holds the Agda twins of ZTL's other modules and of VR's numbers
(378 modules in `Everything.agda`). `Crosswalk.tsv` pairs each Lean name with its Agda name or marks it as not needed (for
`QZCtx`, most Lean helper lemmas are not needed because the twin checks all 2¹⁸ colourings by one computation). A twin
is a second proof of the corresponding statements in a second system, under flags that also rule out K; it is not a
re-check of the Lean proofs, and the faithfulness of the pairing of statements is checked by reading, not by a machine.

**Scope.** The strict reading holds in the general class of lattices of §4. The other readings are proved for real
symmetric projections over any ordered field of the kernel with an inverse and a test for zero (`QZ12`); the kernel
builds ℚ (`QOF`), ℚ(√d) over any such field (`QZ19`) and the instances ℚ(√2), ℚ(√3), ℚ(√5). The judge reads √2, √3 and
√6, i.e. ℚ(√2, √3); that field is ℚ(√2) extended by √3, which `QZ19` covers in principle, but the instance is not
built in Lean. Complex amplitudes, and Pauli strings on
any number of qubits, are carried as real matrices of twice the size. *Proved* (`QZ17`, `QZ17N`): for any real matrix `u` whose inverse is its transpose, the symmetric projections that
commute with `u` are closed under the real lattice's join, meet and complement and so form a lattice with the same
order, the Born weight is a probability on it, and such a subspace splits along such a question exactly when their
projections commute; such a `u` is built in every dimension. The theorems do not use `u² = −1`, so they are wider than
"times i". `QZ17N` orders the real and imaginary parts alternately, the judge in two blocks; the two are the same up to
renaming the coordinates, which is argued, not proved. That
the judge's own questions are complex subspaces in this sense — that their projections commute with "times i" — holds
by construction of the representation and is not checked per document. Hermitian forms as such are not formalized:
the weight is the real `ψᵀPψ`, which for a projection commuting with "times i" is the complex `⟨ψ, Pψ⟩`. The fields are not complete: these are exact readings of documents whose
numbers lie in them, not theorems about all of quantum mechanics. Lean 4.29.1.

## 8. Calibration

Before a judge is trusted on open questions it should give the known answers. The rule, case by case where it could be followed: a published
exact answer; a prediction written in the script before the run; an independent computation that uses no code of the
judge (numpy on full matrices, or exact fractions); and a mutant — a deliberately wrong input that must change the
verdict. Where a table shows —, that step was not done for that case, and two predictions were wrong (§8.3, §8.7).
Every number in §8 was produced again on 2026-12-20 by the 31 scripts in `calib/` of the public repository that do not
submit jobs to IBM, none of which crashed (exit code 0); each prints, for each case, `[AS PREDICTED]` or the prediction it
expected — a mismatch does not change the exit code. On 2026-12-20, by a count of the saved output, 101 cases printed `[AS PREDICTED]` and two
lines printed the prediction instead, neither a wrong verdict: in `e4_codes.py` the line belongs to a sabotage block, where a
judge deliberately given the wrong signs must differ from numpy; in `pm_ghz_judge.py` the mutant's prediction writes
`?` ("not predicted") for the strict and stable readings, which the script compares literally, while the reading it
predicts, the lattice's, is false as predicted. Both scripts were the same on 2026-12-01, so v1.0.0's sentence "every
case printed `[AS PREDICTED]`" was not exact. The predictions were written in the scripts before their first run; that
history is in the private repository and cannot be checked by a reader here; the two wrong predictions (§8.3, §8.7) were then corrected in
the scripts, and `calib/RESULTS.md` records the failures. A re-run checks that the judge still gives the same answers; it is not a new prediction. The documents are
generated by those scripts. The
hardware numbers of §9 are dated there.

### 8.1 The values the work leans on

`literature_check.py` recomputes fourteen values from twelve published results with sympy and fractions, no judge code:
the CHSH classical and quantum win probabilities, 3/4 and √2/4 + 1/2 (Clauser et al. 1969; Tsirelson 1980); the
Peres–Mermin square (Mermin 1990b; Peres 1990); GHZ correlations (Greenberger et al. 1989); the 18-ray set (Cabello,
Estebaranz and García-Alcaine 1996); Peres' 33 rays (Peres 1991); the three zeros and the value 1/12 for the state used below (Hardy 1993; for this state the value is standard);
KCBS (Klyachko et al. 2008); Yu–Oh (Yu and Oh 2012); three boxes (Aharonov and Vaidman 1991); the quantum pigeonhole
(Aharonov et al. 2016); the quantum Cheshire cat (Aharonov et al. 2013). **14 of 14 values match** (CHSH 2, the
square 1, GHZ 1, the 18 rays 1, Peres 1, Hardy 1 (the four probabilities as one value), KCBS 2, Yu–Oh 2, three boxes 1, pigeonhole 1, Cheshire cat 1). A match checks the
recomputation, not the judge. KCBS is not yet run through the judge: it needs ℚ(√5) inside the judge.

### 8.2 Contextuality

| Case | The judge | Independent | Mutant |
| --- | --- | --- | --- |
| 18 rays in four dimensions, "in every basis exactly one yes" | REFUTED IF STABLE, stable WITHDRAWN, true in the lattice, every basis true | 18 rays, 9 bases, all orthogonal, each ray in 2 bases, 0 colourings; numpy: each basis resolves the identity | one ray changed: lattice undetermined, two bases undetermined = numpy: those two fail |
| control: 8 of the 9 bases | kernel OPEN (a colouring exists), lattice true | — | — |
| Peres' 33 rays, exact in ℚ(√2) | REFUTED IF STABLE, WITHDRAWN, true in the lattice; 16 of 16 triads true | 33 rays, 72 orthogonal pairs, 16 triads, not colourable | (1,1,√2)→(1,1,1): one triad undetermined = numpy: it fails |
| Peres–Mermin square | REFUTED IF STABLE, WITHDRAWN, true in the lattice | rows +I +I +I, columns +I +I −I | sign of column 3 flipped: kernel OPEN, false in the lattice |
| GHZ / Mermin | REFUTED IF STABLE, WITHDRAWN, true in the lattice | ⟨XXX⟩ = +1, ⟨XYY⟩ = ⟨YXY⟩ = ⟨YYX⟩ = −1 | — |
| Yu–Oh, 13 rays | classical maximum 8 of the Yu–Oh functional (with its correlation terms) over all 2¹³ = 8,192 assignments; quantum 25/3 in every state | 13 rays, 24 orthogonal pairs, 4 complete triads | rays dropped: the violation is no longer present in every state (3 variants) |

The kernel side is proved: the 18-ray formula is refuted if stable exactly because no colouring exists
(`QZCtx.stableF_ctx_iff`, `QZCtx.ks18_uncolourable`), it is never refuted strictly (`QZCtx.ctx_not_refuted` — immediate from the strict reading, since each occurrence is read on its own; it holds for any non-empty family of
groups, colourable or not, and not a claim that a contextual model of the physics exists), and it is
true in the lattice given that each group of perpendicular directions fills the space, in any lattice of the class where x ∧ ¬x ≤ ⊥
(`QZCtxL.ctx_true_in_lattice`;
that hypothesis is checked by exact integer arithmetic outside the kernel). Two of the rays do not commute, so the judge must withdraw
the stable verdict (`QZCtxKS18C.no_comm`, `QZCtxKS18C.ks18_no_split`). These theorems are for the 18-ray set; for the
other sets the verdicts are the judge's, checked by script. The orthogonality hypothesis could be brought inside the
kernel (the vectors are integers); it has not been yet. For the 18 rays, Peres' 33, the square and GHZ the pattern is the same: the stable
reading refutes, the lattice says true, and the stable verdict is withdrawn because the splitting fails. The judge does
not say that classical logic is wrong; it names the assumption the refutation needs.

### 8.3 Hardy, and single-qubit probabilities

For the state (|00⟩+|01⟩+|10⟩)/√3 the three events Hardy's argument needs to be impossible are false in the lattice with
probability 0, and the fourth has probability exactly 1/12 (numpy: 0, 0, 0, 0.0833). The classical inference from the
three zeros — p: the three "impossible" events do not occur; q: not both X outcomes are − — is TRUE IN THE LATTICE
read as `~p | q` and FALSE, probability 0, read as the Sasaki hook (§4). The script's
prediction for the first reading ("not true") was wrong; the judge applied the kernel's definition of `->`, and the
case is why the judge now prints the Sasaki reading beside it. Single-qubit Born probabilities (the BB84 states, no protocol): |0⟩ asked X and |+⟩ asked Z give 1/2, |0⟩ asked Z
gives 1; with Z declared as X the answer is 1/2, not 1 — the wrong declaration shows. Hardy's optimum (5√5 − 11)/2 is
checked only numerically: the optimum found agrees with it to six digits.

### 8.4 CHSH and Fine's theorem

20,000 random rational boxes: "a mixture of stable readings" against "|E| ≤ 1 and the eight CHSH inequalities", by Fine's
criterion written as a formula: 20,000 of 20,000 agree, and agree with an independent linear program (floating point);
only the linear program is independent of the criterion. 4,000 non-signalling boxes with marginals: 3,689
local, each with a checked joint distribution; 311 non-local, each breaking a CHSH inequality; 0 disagreements. The
Tsirelson box (S = 2√2) is no mixture. Both directions of Fine's theorem (Fine 1982) are proved: for the four
correlators (`ZFine.fine`) and with marginals, where the sixteen outcome probabilities must also be non-negative
(`ZFineFull.fine_full`); the runs agree with the proofs, as they must.

### 8.5 Measurements in time

| Case | The judge |
| --- | --- |
| z, then x, then z again | the second z repeats the first with probability 1/2; without the x in between, true in every record |
| \|0⟩, x left open, then found along (3,4)/5 | 49/50: the probability of the x outcome retrodicted from the final one (ABL) |
| z found +, then z found − | INCONSISTENT |
| three boxes (pre- and post-selected as in Aharonov–Vaidman) | box 2 opened: true in every record; box 3: 1/5; "in box 1 and in box 2": NO ONE RECORD; without post-selection: 1/3 |
| quantum pigeonhole | each run asking one pair: false in every record; "no two pigeons share a box": NO ONE RECORD; all three pairs asked in one experiment: some pair shares a box, true in every record; in any single state the three answers "different" together are INCONSISTENT |
| Frauchiger–Renner | each inference true in its own run; the chain: the kernel says EARNED IF STABLE, QZ says NO ONE RECORD; at the last agent's time the chain is REFUTED by the kernel, because the records it runs through were erased (the encoding: the agents' measurements as projective records, the erasure as a later measurement; no unitary agent is modelled); both outer agents see ok with probability 1/12, as in the paper; if the inner outcomes are kept as records in the same run (a mutant), 1/4 |

*Interpretation, not computation.* Which records share a run is an input of the document, written by the encoder; NO
ONE RECORD follows from that assignment. A *run* is one execution of the experiment: the records in it are the outcomes
of that execution, in time order. In the pigeonhole and Frauchiger–Renner cases (Aharonov et al. 2016; Frauchiger and
Renner 2018) the judge does not settle the published dispute. In the documents tested, no contradiction lives in a
single run or a single state; the paradox appears only in a claim that joins runs, and the judge, by its design,
answers such a claim with NO ONE RECORD instead of a verdict of truth. So the calibration cannot show the judge wrong
there; what it shows is that, in these encodings, the disputed step is a claim that joins runs. For single states this agrees with the
readings of Svensson (2016) and Kunstatter et al. (2020), and it is silent where Aharonov et al. place the effect, in
pre- and post-selected statements joined across runs (see also their answer, Aharonov et al. 2021). Frauchiger–Renner's experiment is one run, but its chain of inferences uses records that cannot all exist in that
run: the outer agents' measurements erase the inner agents' records. The encoding therefore writes each inference in a
run where its premises are records (one run per inference) and the chain as a claim that joins them; this is a choice
of the encoding, and the result depends on it. At the last agent's time the erased records are written as permanently
unverifiable rows (no act can witness them any more), which is why the kernel refutes the chain there — again a choice
of the encoding, named here.

### 8.6 Error-correcting codes

On the four-qubit code [[4,2,2]] (Gottesman 1997) and the five-qubit code [[5,1,3]] (Laflamme et al. 1996; Bennett et
al. 1996): 507 documents, 0 not as
predicted against numpy. The five-qubit code detects each of the 105 errors on one or two qubits, and a logical operator
of weight three (IYZYI) is not detected: distance 3. A wrong constant in the rule for literals that exclude each other
changes 105 of 114 detection documents. On the Steane code [[7,1,3]] (Steane 1996): 786 documents, 0 not as predicted;
all 210 errors on one or two qubits detected, the weight-three logical IZIZIZI not: distance exactly 3. Certificates on
seven qubits: 5 of 5 verdicts accepted by the kernel, 6 of 6 certificates with one sign flipped rejected — a small
sample, which shows the kernel catches these sabotages and no more. The full certificate suite on the five-qubit path:
1,621 checks, every one of its 36 sabotages stopped by the kernel (measured again 2026-12-20, the same counts).

### 8.7 Since v1.0.0: the bomb tester, distributivity, Specker's triangle, survey order

| Case | The judge | Independent | Mutant |
| --- | --- | --- | --- |
| Elitzur–Vaidman bomb tester; three levels: the bomb's arm, the other arm, absorbed | live bomb, the dark detector clicked: the photon took the other arm, TRUE IN EVERY RECORD; through the bomb, FALSE; P(click) = 1/4, P(explosion) = 1/2; a dud: P(click) = 0; a dud with the path asked first: 1/2. Written twice, with the later questions pulled back by the script and with the step in the document (§6): the same answers | numpy: 1/4, 1/2, 0, 1/2 | the bomb as a path question that absorbs nothing: P(other arm, given a click) = 1/2, not certainty |
| Distributivity; a qubit in \|0⟩, p = Z+, q = X+, r = X− | q ∨ r and p ∧ (q ∨ r) true; (p ∧ q) ∨ (p ∧ r) false; the law itself: kernel EARNED IF STABLE, stable verdict WITHDRAWN, lattice false | numpy: the two sides have rank 1 and 0 | with commuting questions (Z, Z, −Z) the law is true in the lattice and the stable verdict is kept |
| Specker's triangle; a qutrit with orthogonal a, b, c | "exactly one of each pair": kernel REFUTED IF STABLE, stable verdict kept, lattice false, in each of three states; "at most one of each pair" and a ∨ b ∨ c true | — | — |
| Question order in surveys (Wang and Busemeyer 2013, Table 1: Gallup data of Moore 2002 and two laboratory studies) | in the judge's records, the QQ quantity q is exactly 0 on 12 random documents, 10 of which show an order effect; P(b given a) = P(a given b) exactly when both questions are rays, not for planes | q recomputed from the published table: |z| < 1.96 in 5 of 6 pairs, Rose–Jackson outside (z = 5.4; six comparisons, no correction for multiplicity); the poll breaks reciprocity (0.916 against 0.739), so a model with both questions as rays does not fit it | — |

The bomb tester's prediction for "a dud with the path asked first" was 1/4 and was wrong: the judge and numpy agreed on 1/2,
and the script was corrected (`calib/RESULTS.md`). The judge reads these cases; it does not take a side in the
interpretation of interaction-free measurement or in the psychology of surveys. That ray models do not fit such data
is in line with Boyer-Kassem, Duchêne and Guerci (2016); the calibration recomputes the published numbers and adds no
fit of its own.

## 9. On a real quantum computer

IBM `ibm_fez`, 2026-11-28, 20,000 shots per circuit, raw counts with no error mitigation, a 99% Hoeffding interval
(which assumes independent shots; drift on the device is not modelled, and no correction is made for testing four
bounds). The intervals, all two-sided: Mermin, the sum of the 99% half-widths of its four correlators (±0.023 each — by the union
bound this guarantees at least 96% coverage, and Hoeffding applied to the sum would give ±0.046, so the conclusion
holds either way); CHSH, the win rate pooled over its four
circuits (80,000 shots); Hardy and Peres–Mermin, a bound on the sum of the estimated terms. Each bound holds for every
stable reading of the observables as the circuits implement them; the hardware beats each with the lower end of its
interval above the bound.

| Test | Stable bound | Measured | 99% lower end |
| --- | --- | --- | --- |
| Mermin (GHZ) | 2 | 3.750 | 3.658 |
| CHSH win rate | 0.75 | 0.8406 | 0.8349 |
| Hardy: the forbidden event minus the three zeros | 0 | 0.0590 | 0.0360 |
| Peres–Mermin square, two states (quantum value 6) | 4 | 4.411 and 4.932 | 4.355 and 4.876 |

(Mermin, CHSH and Hardy re-analysed from the saved counts on 2026-12-01; the Peres–Mermin numbers as recorded on
2026-11-28. Each Peres–Mermin observable was measured by one fixed procedure — an ancilla parity measurement — in every
context; reading a context off one joint-basis measurement would make the value 6 by algebra.)

What the judge says about the same counts: the ideal CHSH win rate cos²(π/8) = 0.8536 — the ideal device, not quantum
mechanics — is REFUTED AT 0.99 (the interval
is 0.8349 to 0.8464), and "⟨XXX⟩ = +1 with certainty" is REFUTED AT 0.99 (19,459 of 20,000). A device never shows an
exact value; only an inequality with a margin larger than the interval is earned. In the raw counts the three zeros of
Hardy's argument sum to 0.0299 and the forbidden event is 0.0888 (ideal 1/12 ≈ 0.0833); in a separate analysis that
corrects for readout (a 4×4 readout matrix measured on calibration circuits and inverted), each zero stays at 0.010–0.013, which our analysis attributes to the gates (the controlled-H), not checked further. On this device and this day the logical form
of Hardy's argument (exact zeros) did not hold; only its statistical inequality did.

*Not closed:* all qubits sit on one chip, with no spacelike separation, so these runs say nothing about locality; they
beat the bounds of stable readings inside one device, under the assumption that the measurements are the compatible
observables the circuits are meant to implement. That assumption — the compatibility loophole — is open for every test
here, most visibly for the Peres–Mermin square, whose measurements are sequential and only approximately ideal. The
trapped-ion value of Kirchmair et al. (2009), 5.46 ± 0.04, comes from a platform with far better control of that
loophole. Why our two Peres–Mermin states differ (4.411 and 4.932), when the quantum value is the same for every state,
is not known.

## 10. What QZ does not do

- **No new physics.** Kochen–Specker, Bell, Fine, Hardy and the rest are known results, cited where used. What is
  offered is a bridge: one judge in whose encoding the value definiteness behind non-contextuality and behind local
  realism is one grade, "if stable", named in its verdict. Physically they are distinct assumptions (locality is not
  part of non-contextuality, and the encoding does not represent locality; the link to local realism goes through
  Fine's theorem in the CHSH scenario). The identity is of the judge's encoding, not of the physics.
- **Calibration is not correctness on open questions.** It is the condition for trusting the judge there, not a
  proof. The mutants show only that its verdicts change when the input is wrong in the ways tried.
- **The judge's program is not proved.** The theorems are about the lattices and the readings; the Python judge is
  checked by its four test suites (12,852 checks on 2026-12-20: 7,615 for the judge's layers, 3,335 for the guard,
  1,621 for the stabilizer certificates, 281 for the other certificates, each suite green) and by the calibration, and its lattice verdicts by kernel
  certificates where a certificate exists. Probabilities on the stabilizer path have no certificate yet (`QZ32` proves
  the steps such a certificate would count, not the sum over rows).
- **The step from a document to a certificate is not proved.** A certificate's verdict is the kernel's for the
  matrices printed in it; parsing the document, the real representation of complex amplitudes, and the writer are
  Python. Likewise the search behind UNSEARCHED and large-formula verdicts is checked by a Python twin of the Lean LRAT
  checker (§2); the soundness proof is of the Lean one, and the two are not proved to agree.
- **Dynamics and mixed states only in a narrow form.** Evolution is read only as declared unitary steps between moments,
  and a mixed state only as an ensemble of vectors (§6). A step that is not unitary (a channel), a state given as a
  density matrix, the partial trace, and evolution or mixtures on the stabilizer path are not read. A mixture is not yet
  read beside settled questions, degrees, counts or runs. In the calibration of §8.6 an error after encoding was moved
  onto the observables by the script, not by the judge.
- **Data verdicts rest on a probability rule.** Hoeffding's inequality, Chebyshev's, or normal errors (a premise the
  writer declares) are premises of the verdicts from data; the kernel re-checks the arithmetic after them, not the rule.
  ENTANGLED AT c is given only for a witness named in the document, and its level rests on the premise that the
  witness was chosen before the data, which the judge cannot check (§6).
- **A withdrawn verdict is not refuted.** The splitting condition is sufficient, not necessary.
- **Hardware says nothing about locality** (§9).

## 11. Related work

*Quantum logic.* Birkhoff and von Neumann (1936) read quantum propositions as the lattice of closed subspaces, where
distributivity fails; QZ takes this logic as it is, as one of its two logics. The Sasaki hook (after Sasaki 1954; Hardegree 1981) is the conditional of orthomodular
lattices that keeps modus ponens (one of several implications of orthomodular lattices);
the commutativity relation and its consequences that `QZ9`, `QZ12` and `QZ4` formalize are standard in orthomodular
lattice theory (Kalmbach 1983); Dunn and Zhou (2005) and Holliday (2023) study the negations of lattices that need not be orthocomplemented;
the class our strict theorem uses is quasi-minimal negation in their terms. QZ does not propose a new quantum logic or a new negation; it joins quantum logic and ZTL in one judge and reports
which reading a verdict rests on.

*Contextuality and non-locality.* The idea behind QZ's bridge — one assumption, a global assignment of values, behind
both non-contextuality and local realism — is the central theme of the sheaf-theoretic approach of Abramsky and
Brandenburger (2011), stated there in full generality; QZ's contribution is a judge that names that assumption in a
verdict, not the observation itself. Kochen and Specker (1967); Cabello, Estebaranz and García-Alcaine (1996) for the 18
rays; Peres (1991) for 33 rays; Mermin (1990b) and Peres (1990) for the square; Greenberger, Horne and Zeilinger
(1989) and Mermin (1990, PRL 65, 1838) for the three-qubit inequality; Klyachko et al. (2008); Yu and Oh (2012); Bell (1964) and Clauser et al. (1969), and the CHSH game form of the win probability (Cleve et al. 2004); Fine (1982) for the equivalence
between a mixture of joint assignments and the CHSH inequalities. Experimental tests of the square include Kirchmair et
al. (2009).

*Formalization.* We have not surveyed earlier proof-assistant formalizations of Kochen–Specker or Bell-type results;
the claim here is only that these statements are checked in Lean on the empty axiom list and twinned in Agda.

*Paradoxes of pre- and post-selection.* Aharonov, Bergmann and Lebowitz (1964) for the ABL rule; Aharonov and Vaidman
(1991); Aharonov et al. (2016) and the replies of Svensson (2016) and Kunstatter et al. (2020), with the answer of
Aharonov et al. (2021); Frauchiger and Renner
(2018); Leggett and Garg (1985).

*Three-valued reasoning.* ZTL's table is not strong Kleene's (there ¬Z = F, and every compound is T or F); the forced
outcome behind EARNED and REFUTED coincides with strong Kleene's connectives cell for cell, a known equivalence that the
ZTL preprint states. Three-valued model checking (Bruns and Godefroid 1999) is the nearest use of such a logic in
verification.

*Entanglement and data.* Peres (1996) for the positive partial transpose of separable states, and Horodecki, Horodecki
and Horodecki (1996) for its sufficiency in dimensions 2 × 2 and 2 × 3, which QZ does not use. The Elitzur–Vaidman bomb
tester (Elitzur and Vaidman 1993); Specker's triangle (Specker 1960); quantum-like models of question order in surveys
(Wang and Busemeyer 2013, on the data of Moore 2002; Boyer-Kassem, Duchêne and Guerci 2016).

*Error correction.* Gottesman (1997) for the stabilizer formalism and the four-qubit code; Laflamme et al. (1996) and Bennett et al. (1996) for the five-qubit code; Steane (1996).

## 12. How to check

Clone ZTL (commit `55b4907`; Lean 4.29.1) and QZ (commit `854ff4f`; Agda 2.9.0) side by side. Building the
whole Lean corpus (`lake build` in `ZTL/lean`) takes a while.

    # the Lean side; the audit ends "ALL CLEAN: …"
    cd ZTL/lean && lake build
    cd .. && python3 inventory/axiom_audit.py
    # the Agda twin
    cd ../QZ && sh tools/guard.sh
    # the judge, every layer both ways, and the certificate writers
    python3 research/qz/test_qz_judge.py
    python3 research/qz/test_qz_cert.py
    # and every script in calib/, for example
    python3 calib/literature_check.py

## AI participation and data

The author is Vitaly Reznik. The code, the proofs and the text were written with AI (Claude, Anthropic) in a dialogue
with the author, who directs the work and bears the responsibility for it. QZ has a single author and no peer review; read it as a research programme whose theorems are machine-checked, not as established physics.
The judge, the calibration, the hardware analysis and the agreement of the formal statements with this prose are not
machine-checked. Code, proofs, the
calibration scripts and the saved hardware counts are public in the two repositories named at the top; the IBM job
identifiers are in `calib/RESULTS.md`.

## Appendix A. The main statements, as written in Lean

Exact text of the theorems, from the ZTL repository at commit `55b4907`, re-wrapped to fit the page (in `splits_iff_comm` the
lattice `projLat F I l hn` is abbreviated `P`). `L` is a bounded lattice with an
order-reversing negation and `le_nn : ∀ a, le a (neg (neg a))` (`QZ3.NLat`); `Agrees L s v val` says the marking `v`
agrees with the state `s` under the valuation `val`; `qe L val φ` is the formula read in the lattice.

    -- QZ3
    theorem earned_sound (s : α) (v : Nat → V)
        (val : Nat → α) (h : Agrees L s v val)
        (φ : Fm) (e : earnedR v φ) :
        L.le s (qe L val φ)
    theorem refuted_sound (s : α) (v : Nat → V)
        (val : Nat → α) (h : Agrees L s v val)
        (φ : Fm) (r : refutedR v φ) :
        L.le s (L.neg (qe L val φ))
    -- QZ4
    theorem stable_sound (s : α) (v : Nat → V)
        (val : Nat → α) (ag : Agrees L s v val)
        (zs : List Nat) (φ : Fm)
        (hz : DirtyIn v zs φ)
        (sp : Splits L s (zs.map val))
        (st : stableT v φ) :
        L.le s (qe L val φ)
    -- QZ12; P := projLat F I l hn
    theorem splits_iff_comm (s a : Proj F l hn) :
        P.le s (P.join (P.meet s a)
                       (P.meet s (P.neg a)))
          ↔ Comm (matAlg F l hn) s.1 a.1
    def born_prob_all (mm : MinMax F) (ψ : Vec α) :
        QZ5.Prob (projLat F I l hn)
          (scale F mm (qf F l (matOne F) ψ))
    -- QZCtx
    theorem ctx_not_refuted {v : Nat → V}
        (hv : ∀ n, v n = Z)
        (B : List (List Nat)) (hB : NonEmpty B) :
        ¬ refutedR v (ctx B)
    -- QZCtxL
    theorem ctx_true_in_lattice
        (nc : ∀ x, L.le (L.meet (L.neg x) x) L.bot)
        (val : Nat → α) :
        ∀ B, Good L val B →
          L.le L.top (qe L val (ctx B))
    -- ZFineFull
    theorem fine_full (I : QZ12.Inv F) (B : NS α) :
        (∃ m, IsMix F B m) ↔
          Positive F B ∧ CHSH F (corr B)
    -- QZ30
    theorem weight_evolve (hn : NoDup l) {W : Mat α}
        (h1 : meq l (matMul F l W (tr W)) (matOne F))
        (h2 : meq l (matMul F l (tr W) W) (matOne F))
        (Xs Ys : List (Mat α)) (ψ : Vec α) :
        weight F l (Xs ++ Ys.map (pull F l W)) ψ
          = weight F l (Xs ++ W :: Ys) ψ
    -- QZ31
    theorem peres (v : Nat → Nat → Cx α) :
        ∀ L, Pos F L →
          F.le F.zero (form (ofCR F) v (pt (mix (ofCR F) L))).re

In `peres`, `mix L` is the sum of the products `(a a†) ⊗ (b b†)` in the list `L` with their weights, `Pos F L` says
every weight is non-negative, `pt` is the partial transpose on the second qubit and `form v` is `Σ conj(v_ik)·ρ(ik, jl)·v_jl`.
`born_prob_all` is a definition whose type is the statement: the scaled Born weight is a `QZ5.Prob` on the lattice of
projections. In `ctx_true_in_lattice`, `Good` carries the hypothesis that each group is pairwise orthogonal and fills
the space.

## Appendix B. The 57 modules

    QZ1, QZ3 ... QZ26, QZ28 ... QZ32      30
      (QZ2 deleted 2026-12-13; there is no plain QZ27)
    QZ19Q3  QZ19Q5  QZ21R2
    QZ27A  QZ27B  QZ27P  QZ27S  QZ27W
    QZ27C  QZ27C2  QZ28C  QZ29C           12
    QZCtx  QZCtxL  QZCtxS  QZCtxKS18C
    QZLG  QZTower                          6
    QZ17N                                  1
    QZLiar  QZCarousel  QZLoop  QZInfinity 4
    QOF  Sqrt2  ZFine  ZFineFull           4
                                          --
                                          57

## References

- Abramsky, S., Brandenburger, A. (2011). The sheaf-theoretic structure of non-locality and contextuality. *New J. Phys.* 13, 113036.
- Aharonov, Y., Bergmann, P. G., Lebowitz, J. L. (1964). Time symmetry in the quantum process of measurement. *Phys. Rev.* 134, B1410.
- Aharonov, Y., Vaidman, L. (1991). Complete description of a quantum system at a given time. *J. Phys. A* 24, 2315.
- Aharonov, Y., Popescu, S., Rohrlich, D., Skrzypczyk, P. (2013). Quantum Cheshire Cats. *New J. Phys.* 15, 113015.
- Aharonov, Y., Colombo, F., Popescu, S., Sabadini, I., Struppa, D. C., Tollaksen, J. (2016). Quantum violation of the pigeonhole principle and the nature of quantum correlations. *PNAS* 113, 532.
- Aharonov, Y. et al. (2021). Failed attempt to escape from the quantum pigeon conundrum. arXiv:2103.09570.
- Bell, J. S. (1964). On the Einstein Podolsky Rosen paradox. *Physics* 1, 195.
- Bennett, C. H., DiVincenzo, D. P., Smolin, J. A., Wootters, W. K. (1996). Mixed-state entanglement and quantum error correction. *Phys. Rev. A* 54, 3824.
- Birkhoff, G., von Neumann, J. (1936). The logic of quantum mechanics. *Ann. Math.* 37, 823.
- Boyer-Kassem, T., Duchêne, S., Guerci, E. (2016). Testing quantum-like models of judgment for question order effect. *Math. Soc. Sci.* 80, 33.
- Bruns, G., Godefroid, P. (1999). Model checking partial state spaces with 3-valued temporal logics. *CAV 1999*, LNCS 1633.
- Cabello, A., Estebaranz, J. M., García-Alcaine, G. (1996). Bell–Kochen–Specker theorem: a proof with 18 vectors. *Phys. Lett. A* 212, 183.
- Cleve, R., Høyer, P., Toner, B., Watrous, J. (2004). Consequences and limits of nonlocal strategies. *Proc. 19th IEEE Conf. on Computational Complexity*, 236.
- Clauser, J. F., Horne, M. A., Shimony, A., Holt, R. A. (1969). Proposed experiment to test local hidden-variable theories. *Phys. Rev. Lett.* 23, 880.
- Dunn, J. M., Zhou, C. (2005). Negation in the context of gaggle theory. *Studia Logica* 80, 235.
- Elitzur, A. C., Vaidman, L. (1993). Quantum mechanical interaction-free measurements. *Found. Phys.* 23, 987.
- Fine, A. (1982). Hidden variables, joint probability, and the Bell inequalities. *Phys. Rev. Lett.* 48, 291.
- Frauchiger, D., Renner, R. (2018). Quantum theory cannot consistently describe the use of itself. *Nat. Commun.* 9, 3711.
- Gottesman, D. (1997). Stabilizer codes and quantum error correction. PhD thesis, Caltech (arXiv:quant-ph/9705052).
- Greenberger, D. M., Horne, M. A., Zeilinger, A. (1989). Going beyond Bell's theorem. In *Bell's Theorem, Quantum Theory and Conceptions of the Universe*, Kluwer, 69.
- Hardegree, G. M. (1981). An axiom system for orthomodular quantum logic. *Studia Logica* 40, 1.
- Hardy, L. (1993). Nonlocality for two particles without inequalities for almost all entangled states. *Phys. Rev. Lett.* 71, 1665.
- Hoeffding, W. (1963). Probability inequalities for sums of bounded random variables. *J. Am. Stat. Assoc.* 58, 13.
- Holliday, W. H. (2023). A fundamental non-classical logic. *Logics* 1, 36.
- Horodecki, M., Horodecki, P., Horodecki, R. (1996). Separability of mixed states: necessary and sufficient conditions. *Phys. Lett. A* 223, 1.
- Kalmbach, G. (1983). *Orthomodular Lattices.* Academic Press.
- Kirchmair, G. et al. (2009). State-independent experimental test of quantum contextuality. *Nature* 460, 494.
- Klyachko, A. A., Can, M. A., Binicioğlu, S., Shumovsky, A. S. (2008). Simple test for hidden variables in spin-1 systems. *Phys. Rev. Lett.* 101, 020403.
- Kochen, S., Specker, E. P. (1967). The problem of hidden variables in quantum mechanics. *J. Math. Mech.* 17, 59.
- Kunstatter, G., Ziprick, J., McNab, V., Rennie, A., Speidel, C., Toews, J. (2020). Escape from the quantum pigeon conundrum. *Phys. Lett. A* 384, 126686 (arXiv:2002.01876).
- Laflamme, R., Miquel, C., Paz, J. P., Zurek, W. H. (1996). Perfect quantum error correcting code. *Phys. Rev. Lett.* 77, 198.
- Leggett, A. J., Garg, A. (1985). Quantum mechanics versus macroscopic realism. *Phys. Rev. Lett.* 54, 857.
- Lüders, G. (1951). Über die Zustandsänderung durch den Messprozess. *Ann. Phys.* 443, 322.
- Mermin, N. D. (1990). Extreme quantum entanglement in a superposition of macroscopically distinct states. *Phys. Rev. Lett.* 65, 1838.
- Mermin, N. D. (1990b). Simple unified form for the major no-hidden-variables theorems. *Phys. Rev. Lett.* 65, 3373.
- Moore, D. W. (2002). Measuring new types of question-order effects. *Public Opin. Q.* 66, 80.
- Peres, A. (1990). Incompatible results of quantum measurements. *Phys. Lett. A* 151, 107.
- Peres, A. (1991). Two simple proofs of the Kochen–Specker theorem. *J. Phys. A* 24, L175.
- Peres, A. (1996). Separability criterion for density matrices. *Phys. Rev. Lett.* 77, 1413.
- Reznik, V. (2026). ZTL — Zero-Trust Logic, preprint v2.1.7. Zenodo, 10.5281/zenodo.24729956.
- Sasaki, U. (1954). Orthocomplemented lattices satisfying the exchange axiom. *J. Sci. Hiroshima Univ. A* 17, 293.
- Specker, E. P. (1960). Die Logik nicht gleichzeitig entscheidbarer Aussagen. *Dialectica* 14, 239.
- Steane, A. M. (1996). Error correcting codes in quantum theory. *Phys. Rev. Lett.* 77, 793.
- Svensson, B. E. Y. (2016). Even quantum pigeons may thrive together. *PNAS* 113, E3052.
- Tsirelson, B. S. (1980). Quantum generalizations of Bell's inequality. *Lett. Math. Phys.* 4, 93.
- Wang, Z., Busemeyer, J. R. (2013). A quantum question order model supported by empirical tests of an a priori and precise prediction. *Top. Cogn. Sci.* 5, 689.
- Yu, S., Oh, C. H. (2012). State-independent proof of Kochen–Specker theorem with 13 rays. *Phys. Rev. Lett.* 108, 030402.
