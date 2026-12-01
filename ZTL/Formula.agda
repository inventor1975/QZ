-- ZTL.Formula — the formula language, evaluation, greediness, substitution.
-- Twin of ../ZTL/lean/ZTL.lean (Part III: Fm, evalF, evalF_classical) and ../ZTL/lean/ZAlgebra.lean (substF,
-- evalF_subst).  Evaluation is congruent POINTWISE in the valuation — no function extensionality anywhere.
module ZTL.Formula where

open import Prelude.Base
open import ZTL.Values

data Fm : Set where
  atom : ℕ → Fm
  neg : Fm → Fm
  conj disj imp xor xnor : Fm → Fm → Fm
  top bot : Fm

evalF : (ℕ → V) → Fm → V
evalF v (atom n) = v n
evalF v (neg φ) = znot (evalF v φ)
evalF v (conj φ ψ) = zand (evalF v φ) (evalF v ψ)
evalF v (disj φ ψ) = zor (evalF v φ) (evalF v ψ)
evalF v (imp φ ψ) = zimp (evalF v φ) (evalF v ψ)
evalF v (xor φ ψ) = zxor (evalF v φ) (evalF v ψ)
evalF v (xnor φ ψ) = zxnor (evalF v φ) (evalF v ψ)
evalF v top = T
evalF v bot = F

-- Pillar 1. Greediness over the whole language: every COMPOUND formula is classical — Z lives only on atoms.
evalF-classical : (v : ℕ → V) (φ : Fm) → Σ ℕ (λ n → φ ≡ atom n) ⊎ (evalF v φ ≡ T) ⊎ (evalF v φ ≡ F)
evalF-classical v (atom n) = inl (n , refl)
evalF-classical v (neg φ) = inr (lift1-classical not (evalF v φ))
evalF-classical v (conj φ ψ) = inr (lift2-classical _&&_ (evalF v φ) (evalF v ψ))
evalF-classical v (disj φ ψ) = inr (lift2-classical _||_ (evalF v φ) (evalF v ψ))
evalF-classical v (imp φ ψ) = inr (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ))
evalF-classical v (xor φ ψ) = inr (lift2-classical _!=B_ (evalF v φ) (evalF v ψ))
evalF-classical v (xnor φ ψ) = inr (lift2-classical _==B_ (evalF v φ) (evalF v ψ))
evalF-classical v top = inr (inl refl)
evalF-classical v bot = inr (inr refl)

-- Evaluation depends on the valuation pointwise (no funext).
evalF-congr : {v w : ℕ → V} → ((n : ℕ) → v n ≡ w n) → (χ : Fm) → evalF v χ ≡ evalF w χ
evalF-congr h (atom n) = h n
evalF-congr h (neg φ) = cong znot (evalF-congr h φ)
evalF-congr h (conj φ ψ) = cong₂ zand (evalF-congr h φ) (evalF-congr h ψ)
evalF-congr h (disj φ ψ) = cong₂ zor (evalF-congr h φ) (evalF-congr h ψ)
evalF-congr h (imp φ ψ) = cong₂ zimp (evalF-congr h φ) (evalF-congr h ψ)
evalF-congr h (xor φ ψ) = cong₂ zxor (evalF-congr h φ) (evalF-congr h ψ)
evalF-congr h (xnor φ ψ) = cong₂ zxnor (evalF-congr h φ) (evalF-congr h ψ)
evalF-congr h top = refl
evalF-congr h bot = refl

-- Uniform substitution.
substF : (ℕ → Fm) → Fm → Fm
substF σ (atom n) = σ n
substF σ (neg φ) = neg (substF σ φ)
substF σ (conj φ ψ) = conj (substF σ φ) (substF σ ψ)
substF σ (disj φ ψ) = disj (substF σ φ) (substF σ ψ)
substF σ (imp φ ψ) = imp (substF σ φ) (substF σ ψ)
substF σ (xor φ ψ) = xor (substF σ φ) (substF σ ψ)
substF σ (xnor φ ψ) = xnor (substF σ φ) (substF σ ψ)
substF σ top = top
substF σ bot = bot

evalF-subst : (σ : ℕ → Fm) (v : ℕ → V) (φ : Fm) → evalF v (substF σ φ) ≡ evalF (λ n → evalF v (σ n)) φ
evalF-subst σ v (atom n) = refl
evalF-subst σ v (neg φ) = cong znot (evalF-subst σ v φ)
evalF-subst σ v (conj φ ψ) = cong₂ zand (evalF-subst σ v φ) (evalF-subst σ v ψ)
evalF-subst σ v (disj φ ψ) = cong₂ zor (evalF-subst σ v φ) (evalF-subst σ v ψ)
evalF-subst σ v (imp φ ψ) = cong₂ zimp (evalF-subst σ v φ) (evalF-subst σ v ψ)
evalF-subst σ v (xor φ ψ) = cong₂ zxor (evalF-subst σ v φ) (evalF-subst σ v ψ)
evalF-subst σ v (xnor φ ψ) = cong₂ zxnor (evalF-subst σ v φ) (evalF-subst σ v ψ)
evalF-subst σ v top = refl
evalF-subst σ v bot = refl
