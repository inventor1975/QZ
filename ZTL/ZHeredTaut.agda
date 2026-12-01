-- ZTL.ZHeredTaut — there is no structural criterion for the hereditary grade: checking it IS checking a tautology.
-- The guard G_N = ∧_{i<N}(xᵢ ∨ ¬xᵢ) is a METER (F while any guarded atom is dirty, T once all are verified) — the refuted
-- excluded middle as the instrument that says "everything has been checked". For a classical ψ over atoms below N,
-- Φ_ψ = G_N → ψ reads T at the all-marked start, and its T is HEREDITARY exactly when ψ is a tautology
-- (hereditary-iff-taut). In prose (not formalised): the grade is coNP-HARD; membership in coNP is not claimed.
-- Twin of ../ZTL/lean/ZHeredTaut.lean (Lean's `i < N` is `suc i ≤ N`).
module ZTL.ZHeredTaut where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-split)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true)
open import ZTL.ZTime
open import ZTL.ZFenceDepth

-- Three-valued facts.
lem-Z : zor Z (znot Z) ≡ F
lem-Z = refl

lem-grounded : (x : V) → ¬ (x ≡ Z) → zor x (znot x) ≡ T
lem-grounded T _ = refl
lem-grounded F _ = refl
lem-grounded Z h = ⊥-elim (h refl)

and-F-left : (x : V) → zand F x ≡ F
and-F-left T = refl
and-F-left F = refl
and-F-left Z = refl

imp-T-left : (x : V) → ¬ (x ≡ Z) → zimp T x ≡ x
imp-T-left T _ = refl
imp-T-left F _ = refl
imp-T-left Z h = ⊥-elim (h refl)

cls-ne-Z : {x : V} → (x ≡ T) ⊎ (x ≡ F) → ¬ (x ≡ Z)
cls-ne-Z (inl refl) ()
cls-ne-Z (inr refl) ()

-- A compound never reads Z.
lift1-ne-Z : (f : Bool → Bool) (x : V) → ¬ (lift1 f x ≡ Z)
lift1-ne-Z f x = cls-ne-Z (lift1-classical f x)

lift2-ne-Z : (f : Bool → Bool → Bool) (x y : V) → ¬ (lift2 f x y ≡ Z)
lift2-ne-Z f x y = cls-ne-Z (lift2-classical f x y)

-- On a marking without marks, no formula reads Z.
evalF-ne-Z : (c : Marking) → ((n : ℕ) → ¬ (c n ≡ Z)) → (φ : Fm) → ¬ (evalF c φ ≡ Z)
evalF-ne-Z c hc (atom n) = hc n
evalF-ne-Z c hc top ()
evalF-ne-Z c hc bot ()
evalF-ne-Z c hc (neg φ) = lift1-ne-Z not (evalF c φ)
evalF-ne-Z c hc (conj φ ψ) = lift2-ne-Z _&&_ (evalF c φ) (evalF c ψ)
evalF-ne-Z c hc (disj φ ψ) = lift2-ne-Z _||_ (evalF c φ) (evalF c ψ)
evalF-ne-Z c hc (imp φ ψ) = lift2-ne-Z (λ a b → not a || b) (evalF c φ) (evalF c ψ)
evalF-ne-Z c hc (xor φ ψ) = lift2-ne-Z _!=B_ (evalF c φ) (evalF c ψ)
evalF-ne-Z c hc (xnor φ ψ) = lift2-ne-Z _==B_ (evalF c φ) (evalF c ψ)

------------------------------------------------------------------------
-- The guard and the witness

lemAt : ℕ → Fm
lemAt i = disj (atom i) (neg (atom i))

guard : ℕ → Fm
guard zero = top
guard (suc n) = conj (guard n) (lemAt n)

witness : ℕ → Fm → Fm
witness N ψ = imp (guard N) ψ

lemAt-Z : (m : Marking) (i : ℕ) → m i ≡ Z → evalF m (lemAt i) ≡ F
lemAt-Z m i h = cong (λ x → zor x (znot x)) h

lemAt-T : (m : Marking) (i : ℕ) → ¬ (m i ≡ Z) → evalF m (lemAt i) ≡ T
lemAt-T m i h = lem-grounded (m i) h

-- The guard is F while some guarded atom is marked.
guard-F : (m : Marking) (N i : ℕ) → suc i ≤ N → m i ≡ Z → evalF m (guard N) ≡ F
guard-F m zero i () hz
guard-F m (suc n) i (s≤s hi) hz with ≤-split hi
... | inl refl = trans (cong (zand (evalF m (guard i))) (lemAt-Z m i hz)) (and-F-right (evalF m (guard i)))
... | inr hlt = trans (cong (λ x → zand x (evalF m (lemAt n))) (guard-F m n i hlt hz)) (and-F-left (evalF m (lemAt n)))

-- …and T once every guarded atom is verified.
guard-T : (m : Marking) (N : ℕ) → ((i : ℕ) → suc i ≤ N → ¬ (m i ≡ Z)) → evalF m (guard N) ≡ T
guard-T m zero _ = refl
guard-T m (suc n) h = cong₂ zand (guard-T m n (λ i hi → h i (≤-trans hi ≤-suc))) (lemAt-T m n (h n ≤-refl))

-- At the all-marked start the witness reads T.
witness-allZ : (n : ℕ) (ψ : Fm) → evalF allZ (witness (suc n) ψ) ≡ T
witness-allZ n ψ = trans (cong (λ x → zimp x (evalF allZ ψ)) (guard-F allZ (suc n) 0 (s≤s z≤n) refl)) (imp-F-left (evalF allZ ψ))

orT : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
orT true b _ = inl refl
orT false b h = inr h

-- The guard looks only at the atoms it guards.
dependsOn-guard : (N a : ℕ) → dependsOn (guard N) a ≡ true → suc a ≤ N
dependsOn-guard zero a ()
dependsOn-guard (suc n) a h with orT (dependsOn (guard n) a) _ h
... | inl h1 = ≤-trans (dependsOn-guard n a h1) ≤-suc
... | inr h2 with orT (eqb n a) (eqb n a) h2
...   | inl h3 rewrite eqb-true n a h3 = ≤-refl
...   | inr h3 rewrite eqb-true n a h3 = ≤-refl

------------------------------------------------------------------------
-- Deciding "some guarded atom is still marked", without classical logic

hasMark : Marking → ℕ → Bool
hasMark m zero = false
hasMark m (suc n) = hasMark m n || (m n ==V Z)

hasMark-true : (m : Marking) (N : ℕ) → hasMark m N ≡ true → Σ ℕ (λ i → (suc i ≤ N) × (m i ≡ Z))
hasMark-true m zero ()
hasMark-true m (suc n) h with orT (hasMark m n) _ h
... | inl h1 with hasMark-true m n h1
...   | i , hi , hz = i , ≤-trans hi ≤-suc , hz
hasMark-true m (suc n) h | inr h2 = n , ≤-refl , ==V-sound _ _ h2

orF : (a b : Bool) → (a || b) ≡ false → (a ≡ false) × (b ≡ false)
orF false false _ = refl , refl
orF true b ()
orF false true ()

eqZ-false : (x : V) → (x ==V Z) ≡ false → ¬ (x ≡ Z)
eqZ-false T _ ()
eqZ-false F _ ()
eqZ-false Z ()

hasMark-false : (m : Marking) (N : ℕ) → hasMark m N ≡ false → (i : ℕ) → suc i ≤ N → ¬ (m i ≡ Z)
hasMark-false m zero _ i ()
hasMark-false m (suc n) h i (s≤s hi) with orF (hasMark m n) _ h | ≤-split hi
... | h1 , h2 | inl refl = eqZ-false (m i) h2
... | h1 , h2 | inr hlt = hasMark-false m n h1 i hlt

------------------------------------------------------------------------
-- The theorem

-- HEREDITY OF THE WITNESS IS TAUTOLOGY-HOOD OF ψ.
hereditary-iff-taut : (n : ℕ) (ψ : Fm) → ((a : ℕ) → dependsOn ψ a ≡ true → suc a ≤ suc n) →
  Hereditary (witness (suc n) ψ) allZ ↔ ((c : Marking) → ((a : ℕ) → ¬ (c a ≡ Z)) → evalF c ψ ≡ T)
hereditary-iff-taut n ψ hψ = mk↔ fwd bwd
  where
  fwd : Hereditary (witness (suc n) ψ) allZ → (c : Marking) → ((a : ℕ) → ¬ (c a ≡ Z)) → evalF c ψ ≡ T
  fwd h c hc = trans (sym (imp-T-left (evalF c ψ) (evalF-ne-Z c hc ψ)))
    (trans (cong (λ x → zimp x (evalF c ψ)) (sym (guard-T c (suc n) (λ i _ → hc i))))
      (trans (h c (λ a ha → ⊥-elim (ha refl))) (witness-allZ n ψ)))
  bwd : ((c : Marking) → ((a : ℕ) → ¬ (c a ≡ Z)) → evalF c ψ ≡ T) → Hereditary (witness (suc n) ψ) allZ
  bwd htaut m' _ = trans (go (hasMark m' (suc n)) refl) (sym (witness-allZ n ψ))
    where
    go : (b : Bool) → hasMark m' (suc n) ≡ b → evalF m' (witness (suc n) ψ) ≡ T
    go true hm with hasMark-true m' (suc n) hm
    ... | i , hi , hz = trans (cong (λ x → zimp x (evalF m' ψ)) (guard-F m' (suc n) i hi hz)) (imp-F-left (evalF m' ψ))
    go false hm = trans (sym hagree)
      (trans (cong (λ x → zimp x (evalF (close m') ψ)) (guard-T (close m') (suc n) (λ i _ → close-grounded m' i)))
        (trans (imp-T-left _ (evalF-ne-Z (close m') (close-grounded m') ψ)) (htaut (close m') (close-grounded m'))))
      where
      hall : (i : ℕ) → suc i ≤ suc n → ¬ (m' i ≡ Z)
      hall = hasMark-false m' (suc n) hm
      hagree : evalF (close m') (witness (suc n) ψ) ≡ evalF m' (witness (suc n) ψ)
      hagree = evalF-congr-dep (witness (suc n) ψ) (λ a ha → close-fixes m' a (hall a (lt a ha)))
        where
        lt : (a : ℕ) → dependsOn (witness (suc n) ψ) a ≡ true → suc a ≤ suc n
        lt a ha with orT (dependsOn (guard (suc n)) a) (dependsOn ψ a) ha
        ... | inl h1 = dependsOn-guard (suc n) a h1
        ... | inr h2 = hψ a h2

-- A ψ that is NOT a tautology gives a T verdict that some refinement revokes.
not-taut-revocable : (n : ℕ) (ψ : Fm) → ((a : ℕ) → dependsOn ψ a ≡ true → suc a ≤ suc n) →
  (c : Marking) → ((a : ℕ) → ¬ (c a ≡ Z)) → ¬ (evalF c ψ ≡ T) → ¬ Hereditary (witness (suc n) ψ) allZ
not-taut-revocable n ψ hψ c hc hF h = hF (to (hereditary-iff-taut n ψ hψ) h c hc)
