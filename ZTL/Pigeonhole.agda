-- ZTL.Pigeonhole — the quantum pigeonhole paradox (Aharonov, Colombo, Popescu, Sabadini, Struppa, Tollaksen, PNAS 113,
-- 532, 2016) through the ZTL lens, and what it says about our OWN grounding rule. (2026-11-26, the curator: "исследуем
-- какой-то парадокс из физики и напишем теорему по результатам".)
--
-- THE SETUP. Three particles, two boxes (0, 1). Pre-selected each in |0⟩+|1⟩, post-selected each in |0⟩+i|1⟩. Exact,
-- unnormalised, in Gaussian integers: ⟨post|0⟩ = 1, ⟨post|1⟩ = −i. By the ABL rule an intermediate projective
-- measurement with projectors Π_k gives outcome k with weight |⟨post|Π_k|pre⟩|².
-- THE PARADOX. Ask any ONE pair "same box?": the weight of "same" is 0 — the pair is CERTAINLY in different boxes; and
-- this holds for every pair. Yet no record of three particles in two boxes has all three pairs different (pigeonhole).
--
-- WHAT IS PROVED HERE (all by computation, refl / decide):
-- (1) physics: post-selection is possible (amplitude −2−2i ≠ 0); each pair asked alone has weight 0 on "same" and the
--     whole weight on "different"; no box record has all pairs different; asked TOGETHER, two pairs give four joint
--     outcomes of weight 2 each — "both different" has probability 1/4 and P(23 differs | 12 differs) = 1/2.
-- (2) the rule. Hardy's rule (ZTL.Hardy) reads "an atom about the other, NON-COMMUTING question is Z". There the two
--     formulations "unasked ↦ Z" and "unasked and non-commuting ↦ Z" coincide (one question per party). Here every pair
--     question is diagonal in the box basis — they all COMMUTE — so the two formulations PART:
--     * R-asked (unasked ↦ Z, whatever commutes): in a run asking pair 12, "pair 12 differs" is EARNED and "all three
--       differ" is OPEN — neither earned nor refuted. No contradiction.
--     * R-commuting (an unasked but commuting atom keeps the value it is certain to have when asked alone): in the
--       same run "all three differ" is EARNED — and every box record REFUTES it. And the value R-commuting grants
--       ("23 differs", certain) is not what asking 23 alongside 12 gives (1/2).
--     So commutation is not the criterion; being ASKED is. The premise of ZTL.Hardy is sharpened, not overturned: its
--     verdicts are the same under either reading.
-- (3) THE JUDGE (ztljudge, zfl.run; documents and output: research/pigeonhole/). Run asking pair 12, unasked pairs
--     unverified: "d12" EARNED, "d23" OPEN, "all differ" OPEN — as R-asked. Unasked pairs marked verified on the
--     ground "ABL certain if asked alone": "all differ" EARNED — as R-commuting; the same document with a ground
--     registry admitting only measurements: OPEN again. So R-asked is, in the judge, a REGISTRY OF GROUNDS: only an
--     act of measurement grounds an atom. And the pigeonhole itself (pairs defined as xor of three unverified boxes) is
--     REFUTED IF STABLE, not REFUTED: it fails only if each particle is in ONE box at every place it is mentioned —
--     pigeonhole-stable / pigeonhole-not-refuted below. The paradox needs exactly that stability; the pair questions,
--     each read in its own run, do not supply it.
-- NOT CLAIMED: new physics. That the ABL rule should not be applied counterfactually to unperformed measurements has been argued
-- (Sharp & Shanks 1993; Kastner 1999, on the three-box paradox; the 2016 authors themselves discuss the disturbance).
-- What is ours: the ZTL verdicts, and the pigeonhole as the witness that separates the two readings of our own rule.
-- Lean twin: ../ZTL/lean/Pigeonhole.lean (17 names, zero axioms).
module ZTL.Pigeonhole where

open import Prelude.Base
open import Prelude.Int
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide; refute)
open import ZTL.ZRead using (earnedR; refutedR; stableF; clEval; cleans)
open import ZTL.ZForced using (leqb)
open import ZTL.ZTopology using (earned; refuted; refines; forced-sub-earned)
open import ZTL.ZMajority using (mark)

------------------------------------------------------------------------
-- Gaussian integers

record G : Set where
  constructor _+i_
  field
    re im : ℤ
open G

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : G → G → G
(a +i b) ⊕ (c +i d) = (a +ℤ c) +i (b +ℤ d)
(a +i b) ⊗ (c +i d) = (a *ℤ c -ℤ b *ℤ d) +i (a *ℤ d +ℤ b *ℤ c)

-- |z|² (an integer, here always ≥ 0).
weight : G → ℤ
weight (a +i b) = a *ℤ a +ℤ b *ℤ b

g0 : G
g0 = pos 0 +i pos 0

------------------------------------------------------------------------
-- The physics

-- A box record: which box (false = 0, true = 1) each particle is in.
-- ⟨post|box⟩ for one particle (the pre-selected amplitude is 1 on both boxes).
cpost : Bool → G
cpost false = pos 1 +i pos 0
cpost true = pos 0 +i negsuc 0

private
  sel : Bool → G → G
  sel true z = z
  sel false _ = g0

  term : (Bool → Bool → Bool → Bool) → Bool → Bool → Bool → G
  term P x y z = sel (P x y z) (cpost x ⊗ cpost y ⊗ cpost z)

-- ⟨post|Π_P|pre⟩ for the projector onto the box records satisfying P.
amp : (Bool → Bool → Bool → Bool) → G
amp P = term P false false false ⊕ term P false false true ⊕ term P false true false ⊕ term P false true true
      ⊕ term P true false false ⊕ term P true false true ⊕ term P true true false ⊕ term P true true true

differ : Bool → Bool → Bool
differ a b = a !=B b

same : Bool → Bool → Bool
same a b = a ==B b

-- Post-selection is possible: ⟨post|pre⟩ = −2 − 2i, weight 8.
post-possible : (amp (λ _ _ _ → true) ≡ negsuc 1 +i negsuc 1) × (weight (amp (λ _ _ _ → true)) ≡ pos 8)
post-possible = refl , refl

-- Each pair asked ALONE: "same box" has amplitude 0, "different" carries the whole weight.
pair12-alone : (amp (λ x y z → same x y) ≡ g0) × (weight (amp (λ x y z → differ x y)) ≡ pos 8)
pair12-alone = refl , refl

pair23-alone : (amp (λ x y z → same y z) ≡ g0) × (weight (amp (λ x y z → differ y z)) ≡ pos 8)
pair23-alone = refl , refl

pair13-alone : (amp (λ x y z → same x z) ≡ g0) × (weight (amp (λ x y z → differ x z)) ≡ pos 8)
pair13-alone = refl , refl

-- The pigeonhole holds in every record: three particles, two boxes, some pair shares a box.
pigeonhole : (x y z : Bool) → (differ x y && differ y z && differ x z) ≡ false
pigeonhole = decide

-- …so "all three pairs differ", asked of all three, has amplitude 0: it never happens.
all-differ-never : amp (λ x y z → differ x y && differ y z && differ x z) ≡ g0
all-differ-never = refl

-- Asked TOGETHER (pairs 12 and 23, commuting): four joint outcomes, each of weight 2.
joint-12-23 :
  (weight (amp (λ x y z → differ x y && differ y z)) ≡ pos 2) ×
  (weight (amp (λ x y z → differ x y && same y z)) ≡ pos 2) ×
  (weight (amp (λ x y z → same x y && differ y z)) ≡ pos 2) ×
  (weight (amp (λ x y z → same x y && same y z)) ≡ pos 2)
joint-12-23 = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- The ZTL reading

-- Atoms: 0 = "pair 12 differs", 1 = "pair 23 differs", 2 = "pair 13 differs".
allDiffer : Fm
allDiffer = conj (conj (atom 0) (atom 1)) (atom 2)

-- The record's own marking: every atom read off the boxes.
record3 : Bool → Bool → Bool → ℕ → V
record3 x y z = mark (ofB (differ x y)) (ofB (differ y z)) (ofB (differ x z))
  where
  ofB : Bool → V
  ofB true = T
  ofB false = F

-- Every box record refutes "all three differ".
every-record-refutes : (x y z : Bool) → evalF (record3 x y z) allDiffer ≡ F
every-record-refutes = decide

-- The run that asks pair 12 (and gets the only possible answer, "different").
-- R-asked: the unasked atoms are Z.  R-commuting: they keep their certain-when-asked-alone value, T.
runAsked runCommuting : ℕ → V
runAsked = mark T Z Z
runCommuting = mark T T T

-- R-asked: "pair 12 differs" is earned…
asked-pair-earned : earned (atom 0) runAsked
asked-pair-earned = forced-sub-earned {atom 0} {runAsked} refl

private
  ref-TFF : refines runAsked (mark T F F)
  ref-TFF zero = refl
  ref-TFF (suc zero) = refl
  ref-TFF (suc (suc _)) = refl

  ref-TTT : refines runAsked (mark T T T)
  ref-TTT zero = refl
  ref-TTT (suc zero) = refl
  ref-TTT (suc (suc _)) = refl

-- …and "all three differ" is OPEN: one refinement makes it false, another true.
asked-all-open : ¬ earned allDiffer runAsked × ¬ refuted allDiffer runAsked
asked-all-open = (λ h → F≢T (h (mark T F F) ref-TFF)) , (λ h → T≢F (h (mark T T T) ref-TTT))
  where
  F≢T : ¬ (F ≡ T)
  F≢T ()
  T≢F : ¬ (T ≡ F)
  T≢F ()

-- R-commuting: "all three differ" is EARNED in the same run — the claim every record refutes.
commuting-earns-the-impossible : earned allDiffer runCommuting × ((x y z : Bool) → evalF (record3 x y z) allDiffer ≡ F)
commuting-earns-the-impossible = forced-sub-earned {allDiffer} {runCommuting} refl , every-record-refutes

------------------------------------------------------------------------
-- The pigeonhole itself, as the judge reads it (measured with ztljudge / zfl.run, 26.11: document C, the three pair
-- atoms DEFINED from three unverified boxes, claim "d12 & d23 & d13" → REFUTED IF STABLE, not REFUTED)

-- Atoms: 0, 1, 2 = the box of particle 1, 2, 3 (unverified); the claim "all three pairs in different boxes".
boxesDiffer : Fm
boxesDiffer = conj (conj (xor (atom 0) (atom 1)) (xor (atom 1) (atom 2))) (xor (atom 0) (atom 2))

unverifiedBoxes : ℕ → V
unverifiedBoxes _ = Z

private
  three : (x y z : Bool) → ((x !=B y) && (y !=B z)) && (x !=B z) ≡ false
  three = decide

-- REFUTED IF STABLE: false in every cleaning — each particle in ONE box at all the places it is mentioned.
pigeonhole-stable : stableF unverifiedBoxes boxesDiffer
pigeonhole-stable c _ = three (c 0) (c 1) (c 2)

-- …and NOT refuted: read occurrence by occurrence (each pair question reading the boxes anew) it can come out true.
pigeonhole-not-refuted : ¬ refutedR unverifiedBoxes boxesDiffer
pigeonhole-not-refuted ()

-- THE THEOREM. In the pigeonhole every pair question commutes with every other, each is certain when asked alone, and
-- the conjunction is impossible in every record. Granting an unasked COMMUTING atom its certain value earns that
-- impossible conjunction; reading every unasked atom as Z leaves it OPEN and earns exactly the asked pair. And when the
-- second pair IS asked, its certainty is gone (weight 2 of 4 given 12 differs). So the grounding criterion is
-- "asked", not "non-commuting".
pigeonhole-verdict :
  -- physics
  (weight (amp (λ _ _ _ → true)) ≡ pos 8) ×
  (amp (λ x y z → same x y) ≡ g0) × (amp (λ x y z → same y z) ≡ g0) × (amp (λ x y z → same x z) ≡ g0) ×
  (amp (λ x y z → differ x y && differ y z && differ x z) ≡ g0) ×
  (weight (amp (λ x y z → differ x y && differ y z)) ≡ weight (amp (λ x y z → differ x y && same y z))) ×
  -- R-asked
  earned (atom 0) runAsked × ¬ earned allDiffer runAsked × ¬ refuted allDiffer runAsked ×
  -- R-commuting
  earned allDiffer runCommuting × ((x y z : Bool) → evalF (record3 x y z) allDiffer ≡ F) ×
  -- the pigeonhole is REFUTED IF STABLE, not REFUTED (the judge's disposition)
  stableF unverifiedBoxes boxesDiffer × ¬ refutedR unverifiedBoxes boxesDiffer
pigeonhole-verdict =
  snd post-possible , (fst pair12-alone , (fst pair23-alone , (fst pair13-alone , (all-differ-never , (refl ,
  (asked-pair-earned , (fst asked-all-open , (snd asked-all-open , (fst commuting-earns-the-impossible ,
  (snd commuting-earns-the-impossible , (pigeonhole-stable , pigeonhole-not-refuted)))))))))))
