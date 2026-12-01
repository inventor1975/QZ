-- VR.Continuum.Model — the operational register of functionals: a neighbourhood function (associate) φ on
-- performed segments, total along branches; its value is read at the LEAST decided segment, and continuity is a
-- THEOREM here (no hypothesis). Twin of ../VR/VRCycle/VR/Continuum/Model.lean. Lean's eval is noncomputable (it
-- extracts from an ∃ in Prop); here eval is a function — the bar is data.
module VR.Continuum.Model where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Find
open import VR.Continuum.Branch
open import VR.Continuum.UniformContinuity

isJust : {A : Set} → Maybe A → Bool
isJust nothing = false
isJust (just _) = true

get : {A : Set} (x : Maybe A) → isJust x ≡ true → A
get nothing ()
get (just a) _ = a

get-just : {A : Set} (x : Maybe A) (h : isJust x ≡ true) → just (get x h) ≡ x
get-just nothing ()
get-just (just a) _ = refl

decT : (b : Bool) → Dec (b ≡ true)
decT true = yes refl
decT false = no (λ ())

record NbhdFun : Set where
  field
    φ : List Bool → Maybe ℕ
    bar : (α : Branch) → Σ ℕ (λ n → isJust (φ (take' α n)) ≡ true)
open NbhdFun public

least : (F : NbhdFun) (α : Branch) → ℕ
least F α = find (λ k → decT (isJust (φ F (take' α k)))) (bar F α)

least-spec : (F : NbhdFun) (α : Branch) → isJust (φ F (take' α (least F α))) ≡ true
least-spec F α = find-spec (λ k → decT (isJust (φ F (take' α k)))) (bar F α)

least-min : (F : NbhdFun) (α : Branch) {m : ℕ} → suc m ≤ least F α → ¬ (isJust (φ F (take' α m)) ≡ true)
least-min F α = find-min (λ k → decT (isJust (φ F (take' α k)))) (bar F α)

-- The value: read at the least decided performed segment.
eval : NbhdFun → Branch → ℕ
eval F α = get (φ F (take' α (least F α))) (least-spec F α)

some-eval : (F : NbhdFun) (α : Branch) → just (eval F α) ≡ φ F (take' α (least F α))
some-eval F α = get-just (φ F (take' α (least F α))) (least-spec F α)

-- Continuity of an operational functional — a theorem, not a hypothesis.
continuity-of-nbhd : (F : NbhdFun) (α : Branch) → Σ ℕ (λ n → (β : Branch) → take' α n ≡ take' β n → eval F α ≡ eval F β)
continuity-of-nbhd F α = mα , λ β hβ → just-inj (trans (some-eval F α) (sym (step β hβ)))
  where
  mα : ℕ
  mα = least F α
  step : (β : Branch) → take' α mα ≡ take' β mα → just (eval F β) ≡ φ F (take' α mα)
  step β hβ = trans (some-eval F β) (trans (cong (λ m → φ F (take' β m)) hfind) (cong (φ F) (sym hβ)))
    where
    hagree : (j : ℕ) → j ≤ mα → take' α j ≡ take' β j
    hagree j hj = take-le-eq hj hβ
    hfind : least F β ≡ mα
    hfind with cmp (least F β) mα
    ... | inl hlt = ⊥-elim (least-min F α hlt (subst (λ s → isJust (φ F s) ≡ true) (sym (hagree (least F β) (≤-trans ≤-suc hlt))) (least-spec F β)))
    ... | inr (inl e) = e
    ... | inr (inr hgt) = ⊥-elim (least-min F β hgt (subst (λ s → isJust (φ F s) ≡ true) (hagree mα ≤-refl) (least-spec F α)))
