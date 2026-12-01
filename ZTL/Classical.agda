-- ZTL.Classical — conservativity: on a valuation that carries no mark, ZTL agrees with classical logic.
-- Twin of ../ZTL/lean/ClassicalAgreement.lean.
module ZTL.Classical where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

-- A classical truth value seen as a ZTL value: the mark never appears.
emb : Bool → V
emb true = T
emb false = F

-- Classical evaluation of the same formula language.
cval : (ℕ → Bool) → Fm → Bool
cval b (atom n) = b n
cval b (neg φ) = not (cval b φ)
cval b (conj φ ψ) = cval b φ && cval b ψ
cval b (disj φ ψ) = cval b φ || cval b ψ
cval b (imp φ ψ) = not (cval b φ) || cval b ψ
cval b (xor φ ψ) = cval b φ !=B cval b ψ
cval b (xnor φ ψ) = cval b φ ==B cval b ψ
cval b top = true
cval b bot = false

-- On embedded values the lift IS the classical connective.
lift1-emb : (f : Bool → Bool) (a : Bool) → lift1 f (emb a) ≡ emb (f a)
lift1-emb f true with f true
... | true = refl
... | false = refl
lift1-emb f false with f false
... | true = refl
... | false = refl

lift2-emb : (f : Bool → Bool → Bool) (a c : Bool) → lift2 f (emb a) (emb c) ≡ emb (f a c)
lift2-emb f true true with f true true
... | true = refl
... | false = refl
lift2-emb f true false with f true false
... | true = refl
... | false = refl
lift2-emb f false true with f false true
... | true = refl
... | false = refl
lift2-emb f false false with f false false
... | true = refl
... | false = refl

-- Conservativity, for every formula of the language.
evalF-agrees : (b : ℕ → Bool) (φ : Fm) → evalF (λ n → emb (b n)) φ ≡ emb (cval b φ)
evalF-agrees b (atom n) = refl
evalF-agrees b (neg φ) = trans (cong znot (evalF-agrees b φ)) (lift1-emb not (cval b φ))
evalF-agrees b (conj φ ψ) =
  trans (cong₂ zand (evalF-agrees b φ) (evalF-agrees b ψ)) (lift2-emb _&&_ (cval b φ) (cval b ψ))
evalF-agrees b (disj φ ψ) =
  trans (cong₂ zor (evalF-agrees b φ) (evalF-agrees b ψ)) (lift2-emb _||_ (cval b φ) (cval b ψ))
evalF-agrees b (imp φ ψ) =
  trans (cong₂ zimp (evalF-agrees b φ) (evalF-agrees b ψ)) (lift2-emb (λ a c → not a || c) (cval b φ) (cval b ψ))
evalF-agrees b (xor φ ψ) =
  trans (cong₂ zxor (evalF-agrees b φ) (evalF-agrees b ψ)) (lift2-emb _!=B_ (cval b φ) (cval b ψ))
evalF-agrees b (xnor φ ψ) =
  trans (cong₂ zxnor (evalF-agrees b φ) (evalF-agrees b ψ)) (lift2-emb _==B_ (cval b φ) (cval b ψ))
evalF-agrees b top = refl
evalF-agrees b bot = refl

emb-T : (x : Bool) → emb x ≡ T → x ≡ true
emb-T true _ = refl
emb-T false ()

-- No new laws: a formula valid in ZTL under every valuation is valid classically.
ztl-taut-is-classical : (φ : Fm) → ((v : ℕ → V) → evalF v φ ≡ T) → (b : ℕ → Bool) → cval b φ ≡ true
ztl-taut-is-classical φ h b = emb-T (cval b φ) (trans (sym (evalF-agrees b φ)) (h (λ n → emb (b n))))

excl : (x : Bool) → (not x || x) ≡ true
excl true = refl
excl false = refl

-- And strictly so: p → p is classically valid and fails here on a marked atom.
not-conversely : ((b : ℕ → Bool) → cval b (imp (atom 0) (atom 0)) ≡ true) ×
                 ¬ ((v : ℕ → V) → evalF v (imp (atom 0) (atom 0)) ≡ T)
not-conversely = (λ b → excl (b 0)) , (λ h → diff F T refl (h (λ _ → Z)))
