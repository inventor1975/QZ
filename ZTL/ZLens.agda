-- ZTL.ZLens — the LENS: the dirty reading is exact on checked (two-valued) data, sound for every classical filling
-- of the marks, monotone, and strict (→ under a mark is classically valid yet not earned); it adds no truth.
-- Twin of ../ZTL/lean/ZLens.lean.
module ZTL.ZLens where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Classical using (emb; cval)
open import ZTL.ZRead

comb-emb : (g : Bool → Bool → Bool) (x y : Bool) → comb g (x , not x) (y , not y) ≡ (g x y , not (g x y))
comb-emb g true true with g true true
... | true = refl
... | false = refl
comb-emb g true false with g true false
... | true = refl
... | false = refl
comb-emb g false true with g false true
... | true = refl
... | false = refl
comb-emb g false false with g false false
... | true = refl
... | false = refl

ev : (ℕ → Bool) → ℕ → V
ev b n = emb (b n)

-- THE LENS IS EXACT ON CHECKED DATA.
lens-exact-on-checked : (b : ℕ → Bool) (φ : Fm) → rd (ev b) φ ≡ (cval b φ , not (cval b φ))
lens-exact-on-checked b (atom n) with b n
... | true = refl
... | false = refl
lens-exact-on-checked b top = refl
lens-exact-on-checked b bot = refl
lens-exact-on-checked b (neg φ) rewrite lens-exact-on-checked b φ with cval b φ
... | true = refl
... | false = refl
lens-exact-on-checked b (conj φ ψ) rewrite lens-exact-on-checked b φ | lens-exact-on-checked b ψ = comb-emb _&&_ (cval b φ) (cval b ψ)
lens-exact-on-checked b (disj φ ψ) rewrite lens-exact-on-checked b φ | lens-exact-on-checked b ψ = comb-emb _||_ (cval b φ) (cval b ψ)
lens-exact-on-checked b (imp φ ψ) rewrite lens-exact-on-checked b φ | lens-exact-on-checked b ψ = comb-emb (λ a c → not a || c) (cval b φ) (cval b ψ)
lens-exact-on-checked b (xor φ ψ) rewrite lens-exact-on-checked b φ | lens-exact-on-checked b ψ = comb-emb _!=B_ (cval b φ) (cval b ψ)
lens-exact-on-checked b (xnor φ ψ) rewrite lens-exact-on-checked b φ | lens-exact-on-checked b ψ = comb-emb _==B_ (cval b φ) (cval b ψ)

-- b fills v: agrees with v wherever v is decided.
Fills : (ℕ → V) → (ℕ → Bool) → Set
Fills v b = (n : ℕ) → ¬ (v n ≡ Z) → v n ≡ emb (b n)

fills-refinesR : (v : ℕ → V) (b : ℕ → Bool) → Fills v b → refinesR v (ev b)
fills-refinesR v b h n hn = sym (h n hn)

-- SOUND: an earned verdict is classically true in every filling of the marks.
lens-sound : (v : ℕ → V) (φ : Fm) → earnedR v φ → (b : ℕ → Bool) → Fills v b → cval b φ ≡ true
lens-sound v φ h b hb with trans (sym (cong snd (lens-exact-on-checked b φ))) (earnedR-open {v} {ev b} {φ} (fills-refinesR v b hb) h)
... | m with cval b φ
...   | true = refl
...   | false = ⊥-elim (tf m)
  where tf : ¬ (true ≡ false)
        tf ()

lens-sound-F : (v : ℕ → V) (φ : Fm) → refutedR v φ → (b : ℕ → Bool) → Fills v b → cval b φ ≡ false
lens-sound-F v φ h b hb = trans (sym (cong fst (lens-exact-on-checked b φ))) (refutedR-open {v} {ev b} {φ} (fills-refinesR v b hb) h)

lens-mono : (v w : ℕ → V) → refinesR v w → (φ : Fm) → earnedR v φ → earnedR w φ
lens-mono v w hr φ h = earnedR-open {v} {w} {φ} hr h

lens-mono-F : (v w : ℕ → V) → refinesR v w → (φ : Fm) → refutedR v φ → refutedR w φ
lens-mono-F v w hr φ h = refutedR-open {v} {w} {φ} hr h

-- STRICT: a → a under a mark is classically valid in every filling, yet not earned.
lens-strict : ((b : ℕ → Bool) → Fills (λ _ → Z) b → cval b (imp (atom 0) (atom 0)) ≡ true) × ¬ earnedR (λ _ → Z) (imp (atom 0) (atom 0))
lens-strict = (λ b _ → nor (b 0)) , (λ ())
  where
  nor : (x : Bool) → (not x || x) ≡ true
  nor true = refl
  nor false = refl

-- NO NEW TRUTH: what is earned with every atom marked is a classical tautology.
lens-no-new-truth : (φ : Fm) → earnedR (λ _ → Z) φ → (b : ℕ → Bool) → cval b φ ≡ true
lens-no-new-truth φ h b = lens-sound (λ _ → Z) φ h b (λ _ hn → ⊥-elim (hn refl))

-- THE LENS, in one statement.
lens : (v : ℕ → V) (φ : Fm) →
  (earnedR v φ → (b : ℕ → Bool) → Fills v b → cval b φ ≡ true) ×
  (refutedR v φ → (b : ℕ → Bool) → Fills v b → cval b φ ≡ false) ×
  ((w : ℕ → V) → refinesR v w → earnedR v φ → earnedR w φ) ×
  ((w : ℕ → V) → refinesR v w → refutedR v φ → refutedR w φ) ×
  ((b : ℕ → Bool) → rd (ev b) φ ≡ (cval b φ , not (cval b φ)))
lens v φ = lens-sound v φ , lens-sound-F v φ , (λ w hr → lens-mono v w hr φ) , (λ w hr → lens-mono-F v w hr φ) , (λ b → lens-exact-on-checked b φ)
