-- ZTL.ZDescent — a Thing brought down to acts: the descent π and conservativity, in ZTL's own logic. Two registers
-- share one formula language: OPERATIONAL atoms and FORMAL atoms (Things — a cardinal, choice, an actual infinity, any
-- posit; Fo n says atom n is one). The DESCENT replaces each Thing by its operational meaning tr n; operational atoms
-- stay. VR-Forms proves this shape for CLASSICAL Hilbert provability (Peirce among its axioms); ZTL is the wider frame,
-- so the classical proof does not carry over by itself. Proved here, with ZTL's three-valued evaluation and no proof
-- system: descend-eval (one substitution lemma); conservative (if the descent of every formal axiom follows
-- operationally, the formal register adds no operational knowledge); every-base-is-not-knowledge (the curator's
-- control: "A or not A" is T under every base that SETTLES A, and is NOT a ZTL consequence — the base that has not
-- settled A counts; that is the classical supervaluation move, refused). Twin of ../ZTL/lean/ZDescent.lean.
module ZTL.ZDescent where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

-- The descent: each formal atom (a Thing) becomes its operational meaning; everything else is kept.
descend : (ℕ → Bool) → (ℕ → Fm) → Fm → Fm
descend Fo tr (atom n) = if Fo n then tr n else atom n
descend Fo tr top = top
descend Fo tr bot = bot
descend Fo tr (neg φ) = neg (descend Fo tr φ)
descend Fo tr (conj φ ψ) = conj (descend Fo tr φ) (descend Fo tr ψ)
descend Fo tr (disj φ ψ) = disj (descend Fo tr φ) (descend Fo tr ψ)
descend Fo tr (imp φ ψ) = imp (descend Fo tr φ) (descend Fo tr ψ)
descend Fo tr (xor φ ψ) = xor (descend Fo tr φ) (descend Fo tr ψ)
descend Fo tr (xnor φ ψ) = xnor (descend Fo tr φ) (descend Fo tr ψ)

-- A formula of the operational register: no Thing occurs in it.
Op : (ℕ → Bool) → Fm → Set
Op Fo (atom n) = Fo n ≡ false
Op Fo top = ⊤
Op Fo bot = ⊤
Op Fo (neg φ) = Op Fo φ
Op Fo (conj φ ψ) = Op Fo φ × Op Fo ψ
Op Fo (disj φ ψ) = Op Fo φ × Op Fo ψ
Op Fo (imp φ ψ) = Op Fo φ × Op Fo ψ
Op Fo (xor φ ψ) = Op Fo φ × Op Fo ψ
Op Fo (xnor φ ψ) = Op Fo φ × Op Fo ψ

-- The valuation a descent induces: a Thing takes the value of its operational meaning.
lifted : (ℕ → Bool) → (ℕ → Fm) → (ℕ → V) → ℕ → V
lifted Fo tr v n = if Fo n then evalF v (tr n) else v n

private
  atom-case : (v : ℕ → V) (t : Fm) (n : ℕ) (b : Bool) →
              evalF v (if b then t else atom n) ≡ (if b then evalF v t else v n)
  atom-case v t n true = refl
  atom-case v t n false = refl

  off-case : {x y : V} (b : Bool) → b ≡ false → (if b then x else y) ≡ y
  off-case false refl = refl

descend-eval : (Fo : ℕ → Bool) (tr : ℕ → Fm) (v : ℕ → V) (φ : Fm) → evalF v (descend Fo tr φ) ≡ evalF (lifted Fo tr v) φ
descend-eval Fo tr v (atom n) = atom-case v (tr n) n (Fo n)
descend-eval Fo tr v top = refl
descend-eval Fo tr v bot = refl
descend-eval Fo tr v (neg φ) = cong znot (descend-eval Fo tr v φ)
descend-eval Fo tr v (conj φ ψ) = cong₂ zand (descend-eval Fo tr v φ) (descend-eval Fo tr v ψ)
descend-eval Fo tr v (disj φ ψ) = cong₂ zor (descend-eval Fo tr v φ) (descend-eval Fo tr v ψ)
descend-eval Fo tr v (imp φ ψ) = cong₂ zimp (descend-eval Fo tr v φ) (descend-eval Fo tr v ψ)
descend-eval Fo tr v (xor φ ψ) = cong₂ zxor (descend-eval Fo tr v φ) (descend-eval Fo tr v ψ)
descend-eval Fo tr v (xnor φ ψ) = cong₂ zxnor (descend-eval Fo tr v φ) (descend-eval Fo tr v ψ)

-- An operational formula does not see the Things: the lifted valuation reads it as the original does.
op-eval : (Fo : ℕ → Bool) (tr : ℕ → Fm) (v : ℕ → V) (φ : Fm) → Op Fo φ → evalF (lifted Fo tr v) φ ≡ evalF v φ
op-eval Fo tr v (atom n) h = off-case (Fo n) h
op-eval Fo tr v top _ = refl
op-eval Fo tr v bot _ = refl
op-eval Fo tr v (neg φ) h = cong znot (op-eval Fo tr v φ h)
op-eval Fo tr v (conj φ ψ) h = cong₂ zand (op-eval Fo tr v φ (fst h)) (op-eval Fo tr v ψ (snd h))
op-eval Fo tr v (disj φ ψ) h = cong₂ zor (op-eval Fo tr v φ (fst h)) (op-eval Fo tr v ψ (snd h))
op-eval Fo tr v (imp φ ψ) h = cong₂ zimp (op-eval Fo tr v φ (fst h)) (op-eval Fo tr v ψ (snd h))
op-eval Fo tr v (xor φ ψ) h = cong₂ zxor (op-eval Fo tr v φ (fst h)) (op-eval Fo tr v ψ (snd h))
op-eval Fo tr v (xnor φ ψ) h = cong₂ zxnor (op-eval Fo tr v φ (fst h)) (op-eval Fo tr v ψ (snd h))

-- ZTL consequence: every valuation making every member of Γ true makes φ true.
Cons : (Fm → Set) → Fm → Set
Cons Γ φ = (v : ℕ → V) → ((γ : Fm) → Γ γ → evalF v γ ≡ T) → evalF v φ ≡ T

-- CONSERVATIVITY IN ZTL.
conservative : (Fo : ℕ → Bool) (tr : ℕ → Fm) (T₁ T₀ : Fm → Set) →
               ((α : Fm) → T₁ α → Cons T₀ (descend Fo tr α)) →
               (φ : Fm) → Op Fo φ → Cons T₁ φ → Cons T₀ φ
conservative Fo tr T₁ T₀ harmless φ hop h v hv =
  trans (sym (op-eval Fo tr v φ hop)) (h (lifted Fo tr v) m₁)
  where
  m₁ : (α : Fm) → T₁ α → evalF (lifted Fo tr v) α ≡ T
  m₁ α hα = trans (sym (descend-eval Fo tr v α)) (harmless α hα v hv)

-- "A or not A".
em : ℕ → Fm
em n = disj (atom n) (neg (atom n))

-- THE CONTROL. Under every base that settles A, "A or not A" is T; yet it is not a ZTL consequence of nothing.
every-base-is-not-knowledge : (n : ℕ) →
  ((evalF (λ _ → T) (em n) ≡ T) × (evalF (λ _ → F) (em n) ≡ T)) × ¬ Cons (λ _ → ⊥) (em n)
every-base-is-not-knowledge n = (refl , refl) , refuse
  where
  refuse : ¬ Cons (λ _ → ⊥) (em n)
  refuse h with h (λ _ → Z) (λ _ ())
  ... | ()
