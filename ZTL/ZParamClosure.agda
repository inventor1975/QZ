-- ZTL.ZParamClosure — a closed branch has no model. With satisfaction a relation, "one formula, one value" is a
-- theorem (holds-det), proved constructively: for ∀ the two specifications are played against each other (a T one
-- forces the universal, which forces the other to T), with no case analysis on the undecidable universal.
-- Twin of ../ZTL/lean/ZParamClosure.lean.
module ZTL.ZParamClosure where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.TableauCert using (Sign; SignT; SignF; SignN; vT; vN; vN-neq)
open import ZTL.ZParamSyntax
open import ZTL.ZParamTableau

TF : ¬ (T ≡ F)
TF ()

-- The two-valued specification of a quantifier determines its value.
spec-det : {P : Set} {v w : V} → ((v ≡ T) ↔ P) × ((v ≡ T) ⊎ (v ≡ F)) → ((w ≡ T) ↔ P) × ((w ≡ T) ⊎ (w ≡ F)) → v ≡ w
spec-det (i1 , inl h1) (i2 , inl h2) = trans h1 (sym h2)
spec-det (i1 , inl h1) (i2 , inr h2) = ⊥-elim (TF (trans (sym (from i2 (to i1 h1))) h2))
spec-det (i1 , inr h1) (i2 , inl h2) = ⊥-elim (TF (trans (sym (from i1 (to i2 h2))) h1))
spec-det (i1 , inr h1) (i2 , inr h2) = trans h1 (sym h2)

-- One formula, one value.
holds-det : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (φ : QFm) (η : List α) (v w : V) →
  Holds I ρ d η φ v → Holds I ρ d η φ w → v ≡ w
holds-det I ρ d (atom P ts) η v w hv hw = trans (sym hv) hw
holds-det I ρ d (neg φ) η v w (u1 , h1 , e1) (u2 , h2 , e2) = trans (sym e1) (trans (cong znot (holds-det I ρ d φ η u1 u2 h1 h2)) e2)
holds-det I ρ d (conj φ ψ) η v w (a1 , b1 , ha1 , hb1 , e1) (a2 , b2 , ha2 , hb2 , e2) =
  trans (sym e1) (trans (cong₂ zand (holds-det I ρ d φ η a1 a2 ha1 ha2) (holds-det I ρ d ψ η b1 b2 hb1 hb2)) e2)
holds-det I ρ d (disj φ ψ) η v w (a1 , b1 , ha1 , hb1 , e1) (a2 , b2 , ha2 , hb2 , e2) =
  trans (sym e1) (trans (cong₂ zor (holds-det I ρ d φ η a1 a2 ha1 ha2) (holds-det I ρ d ψ η b1 b2 hb1 hb2)) e2)
holds-det I ρ d (imp φ ψ) η v w (a1 , b1 , ha1 , hb1 , e1) (a2 , b2 , ha2 , hb2 , e2) =
  trans (sym e1) (trans (cong₂ zimp (holds-det I ρ d φ η a1 a2 ha1 ha2) (holds-det I ρ d ψ η b1 b2 hb1 hb2)) e2)
holds-det I ρ d (qall φ) η v w hv hw = spec-det hv hw
holds-det I ρ d (qex φ) η v w hv hw = spec-det hv hw

-- Two signs clash when no value meets both.
clash : Sign → Sign → Set
clash s t = (v : V) → ¬ ((s v ≡ true) × (t v ≡ true))

-- A branch is closed when it carries two clashing signs on one formula.
Closed : Branch → Set
Closed b = Σ Sign (λ s → Σ Sign (λ t → Σ QFm (λ φ → ((s , φ) ∈ b) × ((t , φ) ∈ b) × clash s t)))

-- A CLOSED BRANCH HAS NO MODEL.
closed-unsat : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) → Closed b → ¬ satBranch I ρ d b
closed-unsat I ρ d b (s , t , φ , hs , ht , hcl) hb with hb (s , φ) hs | hb (t , φ) ht
... | v , hv , hsv | w , hw , htw = hcl w (subst' (holds-det I ρ d φ [] v w hv hw) hsv , htw)
  where
  subst' : {x y : V} → x ≡ y → s x ≡ true → s y ≡ true
  subst' refl h = h

-- The signs clash as they should: T against F, T against N.
clash-T-F : clash SignT SignF
clash-T-F T (_ , ())
clash-T-F F (() , _)
clash-T-F Z (() , _)

clash-T-N : clash SignT SignN
clash-T-N v (h1 , h2) = to (vN-neq v) (to (vN v) h2) (to (vT v) h1)
