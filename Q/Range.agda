-- Q.Range — QZ, layer 3: the range that ORDER ALONE gives holds for every probability.
-- A probability on the lattice is asked for two things only: it is monotone, and it turns negation into complement
-- (bounded, 1 at the top, 0 at the bottom). Additivity, a joint distribution of the questions, the distributive law:
-- not asked. The degrees live in any ordered scale with a complement, a least and a greatest element, minimum and
-- maximum (Scale) — no real numbers. The Born probability of a state on the subspaces of a quantum system is such a
-- probability (standard, not proved here); so is any classical probability; so is a two-valued truth assignment.
--   ¬φ  [1 − hi, 1 − lo]     φ ∧ ψ  [0, min]     φ ∨ ψ  [max, 1]     φ → ψ  [max(1 − hi φ, lo ψ), 1]     ⊕, ↔  [0, 1]
-- range-sound: if every atom's probability lies in its range, so does every formula's.
-- earned-prob-one / refuted-prob-zero: what the ZTL kernel calls EARNED has probability 1 and what it calls REFUTED has
-- probability 0 in every state the knowledge is sure of — through Q.Bridge.
-- PRIOR WORK (2026-11-27: what the sources say, and how far each was read).
--   Pitowsky, "George Boole's 'Conditions of Possible Experience' and the Quantum Puzzle", BJPS 1994: Bell
--   inequalities are a special case of Boole's conditions, and a violation needs frequencies not measured on one sample
--   (abstract and secondary sources only; the paper not read). Abramsky and Barbosa, arXiv 2011.03064, Definition 6
--   (read): a state on a partial Boolean algebra has ν(¬x) = 1 − ν(x) and is additive on commeasurable pairs.
--   The order-only range is elementary; no source for it as a named result was looked for.
-- Twin of research/qz/QZ5.lean (2026-11-27); the one-qubit witness `qubit` and `fréchet-fails-across` are in Q.MO2. Arrows: Q imports ZTL; ZTL never imports Q. Written with AI.
module Q.Range where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import Q.Bridge

-- an ordered scale of degrees
record Scale (D : Set) : Set₁ where
  field
    _⊑_ : D → D → Set
    zr on : D
    co : D → D
    mn mx : D → D → D
    ⊑-trans : {a b c : D} → a ⊑ b → b ⊑ c → a ⊑ c
    co-anti : {a b : D} → a ⊑ b → co b ⊑ co a
    ⊑-mn : {a x y : D} → a ⊑ x → a ⊑ y → a ⊑ mn x y
    mx-⊑ : {a x y : D} → x ⊑ a → y ⊑ a → mx x y ⊑ a
    ⊑-zero-of : (p : D) → on ⊑ co p → p ⊑ zr

module Range {A D : Set} (L : NLat A) (S : Scale D) where
  open NLat L
  open Scale S
  open Bridge L

  -- a probability on the lattice
  record Prob : Set where
    field
      μ : A → D
      mono : {x y : A} → x ≤ y → μ x ⊑ μ y
      neg-le : (x : A) → μ (ng x) ⊑ co (μ x)
      neg-ge : (x : A) → co (μ x) ⊑ μ (ng x)
      zero-le : (x : A) → zr ⊑ μ x
      le-one : (x : A) → μ x ⊑ on
      top-ge : on ⊑ μ tp
      bot-le : μ bt ⊑ zr

  -- the range that order alone gives
  rng : (ℕ → D) → (ℕ → D) → Fm → D × D
  rng lo hi (atom n) = lo n , hi n
  rng lo hi top = on , on
  rng lo hi bot = zr , zr
  rng lo hi (neg φ) = co (snd (rng lo hi φ)) , co (fst (rng lo hi φ))
  rng lo hi (conj φ ψ) = zr , mn (snd (rng lo hi φ)) (snd (rng lo hi ψ))
  rng lo hi (disj φ ψ) = mx (fst (rng lo hi φ)) (fst (rng lo hi ψ)) , on
  rng lo hi (imp φ ψ) = mx (co (snd (rng lo hi φ))) (fst (rng lo hi ψ)) , on
  rng lo hi (xor φ ψ) = zr , on
  rng lo hi (xnor φ ψ) = zr , on

  module _ (P : Prob) where
    open Prob P

    -- QZ 5. The probability of every formula lies in its order-only range.
    range-sound : (val : ℕ → A) (lo hi : ℕ → D) →
      ((n : ℕ) → (lo n ⊑ μ (val n)) × (μ (val n) ⊑ hi n)) →
      (φ : Fm) → (fst (rng lo hi φ) ⊑ μ (qe val φ)) × (μ (qe val φ) ⊑ snd (rng lo hi φ))
    range-sound val lo hi h (atom n) = h n
    range-sound val lo hi h top = top-ge , le-one _
    range-sound val lo hi h bot = zero-le _ , bot-le
    range-sound val lo hi h (neg φ) =
      ⊑-trans (co-anti (snd (range-sound val lo hi h φ))) (neg-ge _) ,
      ⊑-trans (neg-le _) (co-anti (fst (range-sound val lo hi h φ)))
    range-sound val lo hi h (conj φ ψ) =
      zero-le _ ,
      ⊑-mn (⊑-trans (mono (meet-le-l _ _)) (snd (range-sound val lo hi h φ)))
           (⊑-trans (mono (meet-le-r _ _)) (snd (range-sound val lo hi h ψ)))
    range-sound val lo hi h (disj φ ψ) =
      mx-⊑ (⊑-trans (fst (range-sound val lo hi h φ)) (mono (le-join-l _ _)))
           (⊑-trans (fst (range-sound val lo hi h ψ)) (mono (le-join-r _ _))) ,
      le-one _
    range-sound val lo hi h (imp φ ψ) =
      mx-⊑ (⊑-trans (⊑-trans (co-anti (snd (range-sound val lo hi h φ))) (neg-ge _)) (mono (le-join-l _ _)))
           (⊑-trans (fst (range-sound val lo hi h ψ)) (mono (le-join-r _ _))) ,
      le-one _
    range-sound val lo hi h (xor φ ψ) = zero-le _ , le-one _
    range-sound val lo hi h (xnor φ ψ) = zero-le _ , le-one _

    -- The layers meet (1). EARNED by the kernel: probability 1 in every state the knowledge is sure of.
    earned-prob-one : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (φ : Fm) → earnedR v φ →
      on ⊑ μ s → on ⊑ μ (qe val φ)
    earned-prob-one s v val ag φ e sure = ⊑-trans sure (mono (earned-sound s v val ag φ e))

    -- The layers meet (2). REFUTED by the kernel: probability 0 there.
    refuted-prob-zero : (s : A) (v : ℕ → V) (val : ℕ → A) → Agrees s v val → (φ : Fm) → refutedR v φ →
      on ⊑ μ s → μ (qe val φ) ⊑ zr
    refuted-prob-zero s v val ag φ r sure =
      ⊑-zero-of _ (⊑-trans (⊑-trans sure (mono (refuted-sound s v val ag φ r))) (neg-le _))
