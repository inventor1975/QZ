-- ZTL.Origin — the order of birth Z → F → T: truth is never made from doubt directly, only through a falsehood.
-- Twin of ../ZTL/lean/ZOrigin.lean.
--   doubt-gives-F      one connective over doubt alone gives F, every time (all six)
--   T-through-F        a formula over pure doubt is T only if some PROPER subformula is F
--   T-second           and it is made that way: ¬¬p is T when p is Z (depth 2, via ¬Z = F)
--   no-T-at-depth-one  no single connective over doubtful atoms yields T
--   birth-order        the three together
module ZTL.Origin where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

-- Built from atoms alone (no top / bot).
Pure : Fm → Set
Pure (atom n) = ⊤
Pure (neg φ) = Pure φ
Pure (conj φ ψ) = Pure φ × Pure ψ
Pure (disj φ ψ) = Pure φ × Pure ψ
Pure (imp φ ψ) = Pure φ × Pure ψ
Pure (xor φ ψ) = Pure φ × Pure ψ
Pure (xnor φ ψ) = Pure φ × Pure ψ
Pure top = ⊥
Pure bot = ⊥

-- Some PROPER subformula is F.
ThroughF : (ℕ → V) → Fm → Set
ThroughF v (atom n) = ⊥
ThroughF v (neg φ) = (evalF v φ ≡ F) ⊎ ThroughF v φ
ThroughF v (conj φ ψ) = ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
ThroughF v (disj φ ψ) = ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
ThroughF v (imp φ ψ) = ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
ThroughF v (xor φ ψ) = ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
ThroughF v (xnor φ ψ) = ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
ThroughF v top = ⊥
ThroughF v bot = ⊥

AllZ : (ℕ → V) → Set
AllZ v = (n : ℕ) → v n ≡ Z

doubt-gives-F : (znot Z ≡ F) × (zand Z Z ≡ F) × (zor Z Z ≡ F) × (zimp Z Z ≡ F) × (zxor Z Z ≡ F) × (zxnor Z Z ≡ F)
doubt-gives-F = refl , refl , refl , refl , refl , refl

bin-origin : (op : V → V → V) → ¬ (op Z Z ≡ T) → (a b : V) → op a b ≡ T →
             (a ≡ F) ⊎ (b ≡ F) ⊎ (a ≡ T) ⊎ (b ≡ T)
bin-origin op hzz T b h = inr (inr (inl refl))
bin-origin op hzz F b h = inl refl
bin-origin op hzz Z T h = inr (inr (inr refl))
bin-origin op hzz Z F h = inr (inl refl)
bin-origin op hzz Z Z h = ⊥-elim (hzz h)

bin-step : (v : ℕ → V) (op : V → V → V) → ¬ (op Z Z ≡ T) → (φ ψ : Fm) →
           (Pure φ → evalF v φ ≡ T → ThroughF v φ) → (Pure ψ → evalF v ψ ≡ T → ThroughF v ψ) →
           Pure φ × Pure ψ → op (evalF v φ) (evalF v ψ) ≡ T →
           ((evalF v φ ≡ F) ⊎ ThroughF v φ) ⊎ ((evalF v ψ ≡ F) ⊎ ThroughF v ψ)
bin-step v op hzz φ ψ ihφ ihψ hp h with bin-origin op hzz (evalF v φ) (evalF v ψ) h
... | inl h1 = inl (inl h1)
... | inr (inl h2) = inr (inl h2)
... | inr (inr (inl h3)) = inl (inr (ihφ (fst hp) h3))
... | inr (inr (inr h4)) = inr (inr (ihψ (snd hp) h4))

znot-T : (a : V) → znot a ≡ T → a ≡ F
znot-T T ()
znot-T F _ = refl
znot-T Z ()

T-through-F : (v : ℕ → V) → AllZ v → (φ : Fm) → Pure φ → evalF v φ ≡ T → ThroughF v φ
T-through-F v hz (atom n) _ h = ⊥-elim (diff Z T refl (trans (sym (hz n)) h))
T-through-F v hz (neg φ) _ h = inl (znot-T (evalF v φ) h)
T-through-F v hz (conj φ ψ) hp h = bin-step v zand (λ ()) φ ψ (T-through-F v hz φ) (T-through-F v hz ψ) hp h
T-through-F v hz (disj φ ψ) hp h = bin-step v zor (λ ()) φ ψ (T-through-F v hz φ) (T-through-F v hz ψ) hp h
T-through-F v hz (imp φ ψ) hp h = bin-step v zimp (λ ()) φ ψ (T-through-F v hz φ) (T-through-F v hz ψ) hp h
T-through-F v hz (xor φ ψ) hp h = bin-step v zxor (λ ()) φ ψ (T-through-F v hz φ) (T-through-F v hz ψ) hp h
T-through-F v hz (xnor φ ψ) hp h = bin-step v zxnor (λ ()) φ ψ (T-through-F v hz φ) (T-through-F v hz ψ) hp h
T-through-F v hz top hp h = ⊥-elim hp
T-through-F v hz bot hp h = ⊥-elim hp

notT : {a : V} → a ≡ F → ¬ (a ≡ T)
notT e h = diff F T refl (trans (sym e) h)

no-T-at-depth-one : (v : ℕ → V) → AllZ v → (m n : ℕ) →
  ¬ (evalF v (neg (atom n)) ≡ T) × ¬ (evalF v (conj (atom m) (atom n)) ≡ T) ×
  ¬ (evalF v (disj (atom m) (atom n)) ≡ T) × ¬ (evalF v (imp (atom m) (atom n)) ≡ T) ×
  ¬ (evalF v (xor (atom m) (atom n)) ≡ T) × ¬ (evalF v (xnor (atom m) (atom n)) ≡ T)
no-T-at-depth-one v hz m n =
  notT (cong znot (hz n)) , notT (cong₂ zand (hz m) (hz n)) , notT (cong₂ zor (hz m) (hz n)) ,
  notT (cong₂ zimp (hz m) (hz n)) , notT (cong₂ zxor (hz m) (hz n)) , notT (cong₂ zxnor (hz m) (hz n))

T-second : (v : ℕ → V) → AllZ v → (evalF v (neg (atom 0)) ≡ F) × (evalF v (neg (neg (atom 0))) ≡ T)
T-second v hz = cong znot (hz 0) , cong (λ x → znot (znot x)) (hz 0)

birth-order : (v : ℕ → V) → AllZ v →
  ((φ : Fm) → Σ ℕ (λ n → φ ≡ atom n) ⊎ (evalF v φ ≡ T) ⊎ (evalF v φ ≡ F)) ×
  (evalF v (neg (atom 0)) ≡ F) ×
  ((φ : Fm) → Pure φ → evalF v φ ≡ T → ThroughF v φ)
birth-order v hz = evalF-classical v , fst (T-second v hz) , T-through-F v hz
