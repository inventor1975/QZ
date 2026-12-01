-- Q.Count — QZ, layer 3 inside a context: the count of a formula IS a classical count.
-- The ZTL kernel's degree calculus (the Boole–Fréchet range) is defined over every joint distribution of the atoms.
-- This module proves that inside one context such a distribution EXISTS and gives every formula its true count.
--   A count on the lattice ("how many of N"; natural numbers, as in the kernel's ZDegrees) is asked to be monotone,
--   never to give two exclusive parts of y more than y, and to be additive along a split:
--       s ≤ (s ∧ a) ∨ (s ∧ ¬a)  ⇒  c s = c (s ∧ a) + c (s ∧ ¬a).
--   The Born probability of a state, times N, has these properties (standard, not proved here).
--   Splitting the state along the listed atoms cuts it into cells; massT adds the counts of the cells in which the
--   formula is classically true.
-- count-is-classical: where the state splits along the formula's dirty atoms,  c (s ∧ ⟦φ⟧) ≡ massT.
-- Applied to a single atom it gives the marginals, so the cell weights are a joint distribution of the atoms that
-- reproduces the count of every formula over them.
-- no-joint-across: on the qubit of Q.MO2 (a: 2 of 2, b: 1 of 2, a ∧ b: 0) no table of four weights has those
-- marginals and that mass — Boole's condition failing across contexts.
-- BOUNDARY (Logik2's condition). "The true probability lies between the two ends the kernel's linear program
-- returns" needs one more thing than this theorem: the cell weights must be a feasible point of that very program —
-- the same events, and marginals inside the intervals the document wrote for the atoms. Granted that, it holds by the
-- definition of the ends, which the kernel certifies call by call; that step is NOT re-proved here.
-- Known mathematics: a probability on a Boolean algebra is a classical probability (the cells are its atoms);
-- Pitowsky 1994 for the failure across contexts (abstract and secondary sources only; not read).
-- Twin of research/qz/QZ6.lean (2026-11-27). Arrows: Q imports ZTL; ZTL never imports Q. Written with AI.
module Q.Count where

open import Prelude.Base
open import Prelude.Nat renaming (_≤_ to _≤ℕ_)
open import Prelude.NatRing using (interchange; +-mono)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import Q.Bridge
open import Q.Stable

≤-antisym : {a b : ℕ} → a ≤ℕ b → b ≤ℕ a → a ≡ b
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

cancelˡ : (k a b : ℕ) → k + a ≤ℕ k + b → a ≤ℕ b
cancelˡ zero a b h = h
cancelˡ (suc k) a b (s≤s h) = cancelˡ k a b h

module Counting {A : Set} (L : NLat A) where
  open NLat L
  open Bridge L
  open Stable L

  -- a count on the lattice ("how many of N")
  record Count : Set where
    field
      c : A → ℕ
      mono : {x y : A} → x ≤ y → c x ≤ℕ c y
      super : {u u' y : A} → u ≤ y → u' ≤ y → u ≤ ng u' → c u + c u' ≤ℕ c y
      split : (s a : A) → s ≤ join (meet s a) (meet s (ng a)) → c s ≡ c (meet s a) + c (meet s (ng a))

  module _ (K : Count) (val : ℕ → A) (φ : Fm) (rfl : (a : A) → a ≤ a) where
    open Count K

    -- the count of the cells of s (cut along the list) in which the formula is classically true / false
    massT massF : List ℕ → A → (ℕ → V) → ℕ
    massT [] s v = if clEval (cl v) φ then c s else zero
    massT (k ∷ zs) s v = massT zs (meet s (val k)) (set v k T) + massT zs (meet s (ng (val k))) (set v k F)
    massF [] s v = if clEval (cl v) φ then zero else c s
    massF (k ∷ zs) s v = massF zs (meet s (val k)) (set v k T) + massF zs (meet s (ng (val k))) (set v k F)

    Three : List ℕ → A → (ℕ → V) → Set
    Three zs s v = (massT zs s v ≤ℕ c (meet s (qe val φ))) ×
                   ((massF zs s v ≤ℕ c (meet s (ng (qe val φ)))) × (massT zs s v + massF zs s v ≡ c s))

    -- a state with no dirty atom of the formula left: the formula is settled there
    cell : (s : A) (v : ℕ → V) → AgreesOn s v val φ → Clean v φ → (b : Bool) → clEval (cl v) φ ≡ b →
      ((if b then c s else zero) ≤ℕ c (meet s (qe val φ))) ×
      (((if b then zero else c s) ≤ℕ c (meet s (ng (qe val φ)))) ×
       ((if b then c s else zero) + (if b then zero else c s) ≡ c s))
    cell s v ag cln true hb =
      mono (le-meet (rfl s) (earned-sound-on s v val φ ag (trans (cong snd (definite v φ cln)) (cong not hb)))) ,
      z≤n , +-zero (c s)
    cell s v ag cln false hb =
      z≤n ,
      mono (le-meet (rfl s) (refuted-sound-on s v val φ ag (trans (cong fst (definite v φ cln)) hb))) , refl

    -- two exclusive parts of s ∧ y: the part under val k and the part under its negation
    two : (s : A) (k : ℕ) (y : A) → c (meet (meet s (val k)) y) + c (meet (meet s (ng (val k))) y) ≤ℕ c (meet s y)
    two s k y =
      super (le-meet (le-trans (meet-le-l _ _) (meet-le-l _ _)) (meet-le-r _ _))
            (le-meet (le-trans (meet-le-l _ _) (meet-le-l _ _)) (meet-le-r _ _))
            (le-trans (le-trans (meet-le-l _ _) (meet-le-r _ _))
                      (le-trans (le-nn _) (anti (le-trans (meet-le-l _ _) (meet-le-r _ _)))))

    cells : (zs : List ℕ) (s : A) (v : ℕ → V) → AgreesOn s v val φ → DirtyIn v zs φ → Splits s (mapL val zs) →
      Three zs s v
    cells [] s v ag hz sp = cell s v ag (clean-of-nil v φ hz) (clEval (cl v) φ) refl
    cells (k ∷ zs) s v ag hz sp =
      ≤-trans (+-mono (fst h1) (fst h2)) (two s k _) ,
      ≤-trans (+-mono (fst (snd h1)) (fst (snd h2))) (two s k _) ,
      trans (interchange (massT zs _ (set v k T)) (massT zs _ (set v k F)) (massF zs _ (set v k T)) (massF zs _ (set v k F)))
            (trans (cong₂ _+_ (snd (snd h1)) (snd (snd h2))) (sym (split s (val k) (fst sp))))
      where
        h1 : Three zs (meet s (val k)) (set v k T)
        h1 = cells zs _ (set v k T) (on-setT s v val k φ ag) (dirty-set v k zs T T≢Z φ hz) (fst (snd sp))
        h2 : Three zs (meet s (ng (val k))) (set v k F)
        h2 = cells zs _ (set v k F) (on-setF s v val k φ ag) (dirty-set v k zs F F≢Z φ hz) (snd (snd sp))

    -- QZ 6. Where the state splits along the dirty atoms of the formula, the count of the formula is the classical
    -- count over the cells.
    count-is-classical : (zs : List ℕ) (s : A) (v : ℕ → V) → AgreesOn s v val φ → DirtyIn v zs φ →
      Splits s (mapL val zs) → c (meet s (qe val φ)) ≡ massT zs s v
    count-is-classical zs s v ag hz sp = ≤-antisym up (fst three)
      where
        three : Three zs s v
        three = cells zs s v ag hz sp
        mT mF cx cnx : ℕ
        mT = massT zs s v
        mF = massF zs s v
        cx = c (meet s (qe val φ))
        cnx = c (meet s (ng (qe val φ)))
        -- the formula's part and its negation's part are two exclusive parts of the state
        both : cx + cnx ≤ℕ c s
        both = super (meet-le-l _ _) (meet-le-l _ _) (le-trans (meet-le-r _ _) (le-trans (le-nn _) (anti (meet-le-r _ _))))
        step1 : cx + mF ≤ℕ c s
        step1 = ≤-trans (+-mono (≤-refl {cx}) (fst (snd three))) both
        step2 : cx + mF ≤ℕ mT + mF
        step2 = subst (λ z → cx + mF ≤ℕ z) (sym (snd (snd three))) step1
        step3 : mF + cx ≤ℕ mF + mT
        step3 = subst (λ z → mF + cx ≤ℕ z) (+-comm mT mF) (subst (λ z → z ≤ℕ mT + mF) (+-comm cx mF) step2)
        up : cx ≤ℕ mT
        up = cancelˡ mF cx mT step3

-- Across contexts no joint exists: no table of four weights (a and b; a, not b; not a, b; neither) has the marginals
-- of the qubit of Q.MO2 counted out of two (a: 2, b: 1, not a: 0) and its count of a ∧ b (which is 0).
no-joint-help : (ft ff : ℕ) → ft ≡ 1 → ft + ff ≡ 0 → ⊥
no-joint-help .1 ff refl ()

no-joint-across : (tt tf ft ff : ℕ) → tt + tf ≡ 2 → tt + ft ≡ 1 → ft + ff ≡ 0 → tt ≡ 0 → ⊥
no-joint-across .0 tf ft ff ha hb hna refl = no-joint-help ft ff hb hna
