-- ZTL.ZMajority — what a coalition needs to capture a tree of triples. The no-centre layer of the accountability kit
-- decides a fact by a tree of triples: 3^d seats in threes, each triple decided 2-of-3, up to one verdict. Leaves:
-- T an honest statement, F a lie, Z an empty seat. A triple says T or F only on two equal voices, else Z.
-- Proved: (1) triple-T-iff-earned / triple-F-iff-refuted — the triple table is the ZTL judge's DISPOSITION of the
-- majority formula (a∧b)∨(a∧c)∨(b∧c) (hereditary T / F, ZTopology), and by maj3-forcedT / -forcedF also the forced
-- reading; NOT its value (13 of 27 cells are undecided, the value there is F). (2) lie-needs — a tree of depth d says F
-- only if at least 2^d leaves lie (empty seats never help a lie); truth-needs, the mirror. (3) lie-suffices — 2^d lies,
-- placed right, are enough. (4) depth4 — 16 seats of 81 capture the verdict over 65 honest ones. Plainly: the tree on
-- its own is WEAKER than a flat majority against an adversary who chooses the seats; its protection comes from seats
-- drawn by public randomness and the contested-triple alarm — probabilistic, measured in the kit, not proved here.
-- Twin of ../ZTL/lean/ZMajority.lean.
module ZTL.ZMajority where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-+-r; ≤-+-l; +-zero; suc≰)
open import Prelude.NatRing using (+-mono)
open import Prelude.RingTactic using (ring)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (earnedR; refutedR)
open import ZTL.ZForced using (leqb)
open import ZTL.Decide using (decide)
open import ZTL.ZTopology using (earned; refuted; forced-sub-earned; forced-sub-refuted)

------------------------------------------------------------------------
-- The triple

-- Two equal voices decide a triple; otherwise it is undecided (written out in full, as in Lean).
maj3 : V → V → V → V
maj3 T T T = T
maj3 T T F = T
maj3 T T Z = T
maj3 T F T = T
maj3 T F F = F
maj3 T F Z = Z
maj3 T Z T = T
maj3 T Z F = Z
maj3 T Z Z = Z
maj3 F T T = T
maj3 F T F = F
maj3 F T Z = Z
maj3 F F T = F
maj3 F F F = F
maj3 F F Z = F
maj3 F Z T = Z
maj3 F Z F = F
maj3 F Z Z = Z
maj3 Z T T = T
maj3 Z T F = Z
maj3 Z T Z = Z
maj3 Z F T = Z
maj3 Z F F = F
maj3 Z F Z = Z
maj3 Z Z T = Z
maj3 Z Z F = Z
maj3 Z Z Z = Z

-- A triple says F only if two of its three voices are F.
maj3-F : (a b c : V) → maj3 a b c ≡ F → ((a ≡ F) × (b ≡ F)) ⊎ ((a ≡ F) × (c ≡ F)) ⊎ ((b ≡ F) × (c ≡ F))
maj3-F = decide

-- A triple says T only if two of its three voices are T.
maj3-T : (a b c : V) → maj3 a b c ≡ T → ((a ≡ T) × (b ≡ T)) ⊎ ((a ≡ T) × (c ≡ T)) ⊎ ((b ≡ T) × (c ≡ T))
maj3-T = decide

------------------------------------------------------------------------
-- The triple is the judge's disposition of the majority formula

-- (a0 ∧ a1) ∨ (a0 ∧ a2) ∨ (a1 ∧ a2) — the formula the kit hands to the judge.
majF : Fm
majF = disj (disj (conj (atom 0) (atom 1)) (conj (atom 0) (atom 2))) (conj (atom 1) (atom 2))

-- The marking of three voices: atom 0, 1, 2.
mark : V → V → V → ℕ → V
mark a b c zero = a
mark a b c (suc zero) = b
mark a b c (suc (suc _)) = c

-- The triple table is the forced reading of the majority formula.
maj3-forcedT : (a b c : V) → maj3 a b c ≡ T → earnedR (mark a b c) majF
maj3-forcedT = decide

maj3-forcedF : (a b c : V) → maj3 a b c ≡ F → refutedR (mark a b c) majF
maj3-forcedF = decide

-- Every unknown made false / made true: a refinement.
toF toT : V → V
toF T = T
toF F = F
toF Z = F
toT T = T
toT F = F
toT Z = T

le-toF : (x : V) → leqb x (toF x) ≡ true
le-toF = decide

le-toT : (x : V) → leqb x (toT x) ≡ true
le-toT = decide

private
  back-T : (a b c : V) → evalF (λ n → toF (mark a b c n)) majF ≡ T → maj3 a b c ≡ T
  back-T = decide

  back-F : (a b c : V) → evalF (λ n → toT (mark a b c n)) majF ≡ F → maj3 a b c ≡ F
  back-F = decide

triple-T-iff-earned : (a b c : V) → (maj3 a b c ≡ T) ↔ earned majF (mark a b c)
triple-T-iff-earned a b c =
  mk↔ (λ h → forced-sub-earned {majF} {mark a b c} (maj3-forcedT a b c h))
      (λ h → back-T a b c (h (λ n → toF (mark a b c n)) (λ n → le-toF (mark a b c n))))

triple-F-iff-refuted : (a b c : V) → (maj3 a b c ≡ F) ↔ refuted majF (mark a b c)
triple-F-iff-refuted a b c =
  mk↔ (λ h → forced-sub-refuted {majF} {mark a b c} (maj3-forcedF a b c h))
      (λ h → back-F a b c (h (λ n → toT (mark a b c n)) (λ n → le-toT (mark a b c n))))

------------------------------------------------------------------------
-- The tree

-- A full tree of triples of depth d: 3^d seats.
data Tree : ℕ → Set where
  leaf : V → Tree 0
  node : {d : ℕ} → Tree d → Tree d → Tree d → Tree (suc d)

-- The verdict: every triple decided 2-of-3, bottom up.
fold : {d : ℕ} → Tree d → V
fold (leaf v) = v
fold (node a b c) = maj3 (fold a) (fold b) (fold c)

-- Indicator of a lie, and of an honest voice.
isF isT : V → ℕ
isF T = 0
isF F = 1
isF Z = 0
isT T = 1
isT F = 0
isT Z = 0

lies honest seats : {d : ℕ} → Tree d → ℕ
lies (leaf v) = isF v
lies (node a b c) = lies a + lies b + lies c
honest (leaf v) = isT v
honest (node a b c) = honest a + honest b + honest c
seats (leaf _) = 1
seats (node a b c) = seats a + seats b + seats c

-- 2^d and 3^d, by addition only.
pow2 pow3 : ℕ → ℕ
pow2 zero = 1
pow2 (suc n) = pow2 n + pow2 n
pow3 zero = 1
pow3 (suc n) = pow3 n + pow3 n + pow3 n

seats-eq : {d : ℕ} (t : Tree d) → seats t ≡ pow3 d
seats-eq (leaf _) = refl
seats-eq (node a b c) = cong₂ _+_ (cong₂ _+_ (seats-eq a) (seats-eq b)) (seats-eq c)

------------------------------------------------------------------------
-- A lie needs 2^d seats

-- Two summands each at least p make at least p + p, whichever two they are.
two-of-three : {x y z p : ℕ} → ((p ≤ x) × (p ≤ y)) ⊎ ((p ≤ x) × (p ≤ z)) ⊎ ((p ≤ y) × (p ≤ z)) → p + p ≤ x + y + z
two-of-three {x} {y} {z} (inl (hx , hy)) = ≤-trans (+-mono hx hy) (≤-+-r (x + y) z)
two-of-three {x} {y} {z} (inr (inl (hx , hz))) = ≤-trans (+-mono hx hz) (+-mono (≤-+-r x y) (≤-refl {z}))
two-of-three {x} {y} {z} (inr (inr (hy , hz))) = ≤-trans (+-mono hy hz) (+-mono (≤-+-l x y) (≤-refl {z}))

-- A tree of depth d says F only if at least 2^d of its leaves lie.
lie-needs : {d : ℕ} (t : Tree d) → fold t ≡ F → pow2 d ≤ lies t
lie-needs (leaf T) ()
lie-needs (leaf F) _ = s≤s z≤n
lie-needs (leaf Z) ()
lie-needs (node a b c) h with maj3-F (fold a) (fold b) (fold c) h
... | inl (ha , hb) = two-of-three (inl (lie-needs a ha , lie-needs b hb))
... | inr (inl (ha , hc)) = two-of-three (inr (inl (lie-needs a ha , lie-needs c hc)))
... | inr (inr (hb , hc)) = two-of-three (inr (inr (lie-needs b hb , lie-needs c hc)))

-- The same bound for the truth.
truth-needs : {d : ℕ} (t : Tree d) → fold t ≡ T → pow2 d ≤ honest t
truth-needs (leaf T) _ = s≤s z≤n
truth-needs (leaf F) ()
truth-needs (leaf Z) ()
truth-needs (node a b c) h with maj3-T (fold a) (fold b) (fold c) h
... | inl (ha , hb) = two-of-three (inl (truth-needs a ha , truth-needs b hb))
... | inr (inl (ha , hc)) = two-of-three (inr (inl (truth-needs a ha , truth-needs c hc)))
... | inr (inr (hb , hc)) = two-of-three (inr (inr (truth-needs b hb , truth-needs c hc)))

-- Fewer than 2^d lies can never produce the lie.
few-lies-safe : {d : ℕ} (t : Tree d) → suc (lies t) ≤ pow2 d → ¬ (fold t ≡ F)
few-lies-safe t h hf = suc≰ (≤-trans h (lie-needs t hf))

------------------------------------------------------------------------
-- And 2^d lies suffice

-- Every seat honest.
allT : (d : ℕ) → Tree d
allT zero = leaf T
allT (suc d) = node (allT d) (allT d) (allT d)

allT-fold : (d : ℕ) → fold (allT d) ≡ T
allT-fold zero = refl
allT-fold (suc d) = cong (λ x → maj3 x x x) (allT-fold d)

allT-lies : (d : ℕ) → lies (allT d) ≡ 0
allT-lies zero = refl
allT-lies (suc d) = cong (λ x → x + x + x) (allT-lies d)

allT-honest : (d : ℕ) → honest (allT d) ≡ pow3 d
allT-honest zero = refl
allT-honest (suc d) = cong (λ x → x + x + x) (allT-honest d)

-- The capture: lies in two branches of every triple on one path, all else honest.
capture : (d : ℕ) → Tree d
capture zero = leaf F
capture (suc d) = node (capture d) (capture d) (allT d)

capture-fold : (d : ℕ) → fold (capture d) ≡ F
capture-fold zero = refl
capture-fold (suc d) = cong₂ (λ x y → maj3 x x y) (capture-fold d) (allT-fold d)

capture-lies : (d : ℕ) → lies (capture d) ≡ pow2 d
capture-lies zero = refl
capture-lies (suc d) =
  trans (cong₂ (λ x y → x + x + y) (capture-lies d) (allT-lies d)) (+-zero (pow2 d + pow2 d))

private
  rearrange : (L H p : ℕ) → (L + L + 0) + (H + H + p) ≡ (L + H) + (L + H) + p
  rearrange L H p = ring

-- In the capture every seat that does not lie is honest: no empty seat is needed.
capture-full : (d : ℕ) → lies (capture d) + honest (capture d) ≡ pow3 d
capture-full zero = refl
capture-full (suc d) =
  trans (cong₂ (λ x y → (L + L + x) + (H + H + y)) (allT-lies d) (allT-honest d))
  (trans (rearrange L H (pow3 d)) (cong (λ t → t + t + pow3 d) (capture-full d)))
  where
  L = lies (capture d)
  H = honest (capture d)

-- 2^d lies suffice, and that is tight with lie-needs.
lie-suffices : (d : ℕ) → Σ (Tree d) (λ t → (fold t ≡ F) × (lies t ≡ pow2 d) × (lies t + honest t ≡ pow3 d))
lie-suffices d = capture d , (capture-fold d , (capture-lies d , capture-full d))

-- At depth 4: 16 lies of 81 seats capture the verdict over 65 honest ones.
depth4 : (pow2 4 ≡ 16) × (pow3 4 ≡ 81) × (fold (capture 4) ≡ F) × (lies (capture 4) ≡ 16) × (honest (capture 4) ≡ 65)
depth4 = refl , (refl , (capture-fold 4 , (capture-lies 4 , refl)))
