-- ZTL.Layering — folding a compound into a fresh atom: the value is kept exactly, and the atom is never marked.
-- Twin of ../ZTL/lean/Layering.lean (Logik2, 2026-11-28). upd by eqb (Lean: if n = k).
module ZTL.Layering where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-refl)
open import ZTL.LabelExact using (eqb-false)

occurs : ℕ → Fm → Set
occurs n (atom m) = n ≡ m
occurs n (neg φ) = occurs n φ
occurs n (conj φ ψ) = occurs n φ ⊎ occurs n ψ
occurs n (disj φ ψ) = occurs n φ ⊎ occurs n ψ
occurs n (imp φ ψ) = occurs n φ ⊎ occurs n ψ
occurs n (xor φ ψ) = occurs n φ ⊎ occurs n ψ
occurs n (xnor φ ψ) = occurs n φ ⊎ occurs n ψ
occurs n top = ⊥
occurs n bot = ⊥

IsCompound : Fm → Set
IsCompound (atom _) = ⊥
IsCompound top = ⊥
IsCompound bot = ⊥
IsCompound (neg _) = ⊤
IsCompound (conj _ _) = ⊤
IsCompound (disj _ _) = ⊤
IsCompound (imp _ _) = ⊤
IsCompound (xor _ _) = ⊤
IsCompound (xnor _ _) = ⊤

upd : (ℕ → V) → ℕ → V → ℕ → V
upd v k x n = if eqb n k then x else v n

fold-unmarked : (v : ℕ → V) (ψ : Fm) → IsCompound ψ → (evalF v ψ ≡ T) ⊎ (evalF v ψ ≡ F)
fold-unmarked v (atom _) ()
fold-unmarked v top ()
fold-unmarked v bot ()
fold-unmarked v (neg φ) _ = lift1-classical not (evalF v φ)
fold-unmarked v (conj φ ψ) _ = lift2-classical _&&_ (evalF v φ) (evalF v ψ)
fold-unmarked v (disj φ ψ) _ = lift2-classical _||_ (evalF v φ) (evalF v ψ)
fold-unmarked v (imp φ ψ) _ = lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)
fold-unmarked v (xor φ ψ) _ = lift2-classical _!=B_ (evalF v φ) (evalF v ψ)
fold-unmarked v (xnor φ ψ) _ = lift2-classical _==B_ (evalF v φ) (evalF v ψ)

upd-other : (v : ℕ → V) (k n : ℕ) (x : V) → ¬ (n ≡ k) → upd v k x n ≡ v n
upd-other v k n x h rewrite eqb-false h = refl

upd-same : (v : ℕ → V) (k : ℕ) (x : V) → upd v k x k ≡ x
upd-same v k x rewrite eqb-refl k = refl

eval-upd-not-occurs : (v : ℕ → V) (k : ℕ) (x : V) (φ : Fm) → ¬ occurs k φ → evalF (upd v k x) φ ≡ evalF v φ
eval-upd-not-occurs v k x (atom n) h = upd-other v k n x (λ e → h (sym e))
eval-upd-not-occurs v k x (neg φ) h = cong znot (eval-upd-not-occurs v k x φ h)
eval-upd-not-occurs v k x (conj φ ψ) h = cong₂ zand (eval-upd-not-occurs v k x φ (λ c → h (inl c))) (eval-upd-not-occurs v k x ψ (λ c → h (inr c)))
eval-upd-not-occurs v k x (disj φ ψ) h = cong₂ zor (eval-upd-not-occurs v k x φ (λ c → h (inl c))) (eval-upd-not-occurs v k x ψ (λ c → h (inr c)))
eval-upd-not-occurs v k x (imp φ ψ) h = cong₂ zimp (eval-upd-not-occurs v k x φ (λ c → h (inl c))) (eval-upd-not-occurs v k x ψ (λ c → h (inr c)))
eval-upd-not-occurs v k x (xor φ ψ) h = cong₂ zxor (eval-upd-not-occurs v k x φ (λ c → h (inl c))) (eval-upd-not-occurs v k x ψ (λ c → h (inr c)))
eval-upd-not-occurs v k x (xnor φ ψ) h = cong₂ zxnor (eval-upd-not-occurs v k x φ (λ c → h (inl c))) (eval-upd-not-occurs v k x ψ (λ c → h (inr c)))
eval-upd-not-occurs v k x top h = refl
eval-upd-not-occurs v k x bot h = refl

fold-value-conj : (v : ℕ → V) (k : ℕ) (φ ψ : Fm) → ¬ occurs k ψ →
                  evalF (upd v k (evalF v φ)) (conj (atom k) ψ) ≡ evalF v (conj φ ψ)
fold-value-conj v k φ ψ hk = cong₂ zand (upd-same v k (evalF v φ)) (eval-upd-not-occurs v k (evalF v φ) ψ hk)

fold-value-disj : (v : ℕ → V) (k : ℕ) (φ ψ : Fm) → ¬ occurs k ψ →
                  evalF (upd v k (evalF v φ)) (disj (atom k) ψ) ≡ evalF v (disj φ ψ)
fold-value-disj v k φ ψ hk = cong₂ zor (upd-same v k (evalF v φ)) (eval-upd-not-occurs v k (evalF v φ) ψ hk)

fold-value-imp : (v : ℕ → V) (k : ℕ) (φ ψ : Fm) → ¬ occurs k ψ →
                 evalF (upd v k (evalF v φ)) (imp (atom k) ψ) ≡ evalF v (imp φ ψ)
fold-value-imp v k φ ψ hk = cong₂ zimp (upd-same v k (evalF v φ)) (eval-upd-not-occurs v k (evalF v φ) ψ hk)

fold-exact-and-unmarked : (v : ℕ → V) (k : ℕ) (φ ψ : Fm) → ¬ occurs k ψ → IsCompound φ →
                          (evalF (upd v k (evalF v φ)) (conj (atom k) ψ) ≡ evalF v (conj φ ψ))
                          × ((upd v k (evalF v φ) k ≡ T) ⊎ (upd v k (evalF v φ) k ≡ F))
fold-exact-and-unmarked v k φ ψ hk hφ = fold-value-conj v k φ ψ hk , side (fold-unmarked v φ hφ)
  where
  e = upd-same v k (evalF v φ)
  side : (evalF v φ ≡ T) ⊎ (evalF v φ ≡ F) → (upd v k (evalF v φ) k ≡ T) ⊎ (upd v k (evalF v φ) k ≡ F)
  side (inl h) = inl (trans e h)
  side (inr h) = inr (trans e h)

fold-never-marks : (v : ℕ → V) (k : ℕ) (φ : Fm) → IsCompound φ → ¬ (upd v k (evalF v φ) k ≡ Z)
fold-never-marks v k φ hφ e with fold-unmarked v φ hφ
... | inl h = TZ (trans (sym h) (trans (sym (upd-same v k (evalF v φ))) e))
  where TZ : ¬ (T ≡ Z)
        TZ ()
... | inr h = FZ (trans (sym h) (trans (sym (upd-same v k (evalF v φ))) e))
  where FZ : ¬ (F ≡ Z)
        FZ ()
