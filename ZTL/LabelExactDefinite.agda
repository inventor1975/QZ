-- ZTL.LabelExactDefinite — the label is exact with DEFINITE witnesses: on a linear marking, an atom the label names is
-- pivotal by two completions that are definite on every atom of the claim (no witness hides behind a mark).
-- Twin of ../ZTL/lean/LabelExactDefinite.lean (Logik2, 2026-11-28). decide (n = a) is _≟ℕ_ / eqb.
-- fillV and fillV-ne-Z are ZTL.ZReceiptHard's (the same definition). Ph's t f n are in scope: no variable named so.
module ZTL.LabelExactDefinite where

open import Prelude.Base
open import Prelude.Nat using (_≤_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZGround using (Ph; t; f; n)
open import ZTL.ZForced using (foC; leqb; foC-t-mono; foC-f-mono; foC-def-mono)
open import ZTL.ContextClosure using (eqb; occurs; setA; setA-self)
open import ZTL.Linear using (occCount)
open import ZTL.LabelExact using (fills; pivotal; linMarks; eqb-false; drivable; pivotal-occurs; label-exact-linear)
open import ZTL.Receipt using (labF; setA-miss)
open import ZTL.ZReceiptHard using (fillV; fillV-ne-Z; leqb-T-eq)

TZ : ¬ (T ≡ Z)
TZ ()
FZ : ¬ (F ≡ Z)
FZ ()

leqb-refl : (a : V) → leqb a a ≡ true
leqb-refl T = refl
leqb-refl F = refl
leqb-refl Z = refl

definiteOn : (ℕ → V) → Fm → Set
definiteOn w φ = (k : ℕ) → occurs k φ ≡ true → ¬ (w k ≡ Z)

pivotalD : (ℕ → V) → Fm → ℕ → Set
pivotalD v φ a = Σ (ℕ → V) (λ w1 → Σ (ℕ → V) (λ w2 → fills v w1 φ × fills v w2 φ × definiteOn w1 φ × definiteOn w2 φ ×
  (w1 a ≡ T) × (w2 a ≡ F) × ((k : ℕ) → ¬ (k ≡ a) → w1 k ≡ w2 k) × ¬ (foC w1 φ ≡ foC w2 φ)))

pivotalD-pivotal : (v : ℕ → V) (φ : Fm) (a : ℕ) → pivotalD v φ a → pivotal v φ a
pivotalD-pivotal v φ a (w1 , w2 , hf1 , hf2 , _ , _ , ha1 , ha2 , hd , hne) = w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne

fills-trans : (v w u : ℕ → V) (φ : Fm) → fills v w φ → fills w u φ → fills v u φ
fills-trans v w u φ hvw hwu =
  (λ k hk → trans (fst hwu k (λ e → hk (trans (sym (fst hvw k hk)) e))) (fst hvw k hk)) ,
  (λ k hk → trans (snd hwu k hk) (snd hvw k hk))

linMarks-of-fills : (v w : ℕ → V) (φ : Fm) → linMarks v φ → fills v w φ → linMarks w φ
linMarks-of-fills v w φ hlin hf k hz = go (v k) refl
  where
  go : (x : V) → v k ≡ x → occCount k φ ≤ 1
  go Z e = hlin k e
  go T e = ⊥-elim (TZ (trans (sym e) (trans (sym (fst hf k (λ e' → TZ (trans (sym e) e')))) hz)))
  go F e = ⊥-elim (FZ (trans (sym e) (trans (sym (fst hf k (λ e' → FZ (trans (sym e) e')))) hz)))

leqb-Z-left : (x : V) → leqb Z x ≡ true
leqb-Z-left T = refl
leqb-Z-left F = refl
leqb-Z-left Z = refl

leqb-F-eq : (y : V) → leqb F y ≡ true → y ≡ F
leqb-F-eq F _ = refl
leqb-F-eq T ()
leqb-F-eq Z ()

def-of-leqb : (x y : V) → ¬ (x ≡ Z) → leqb x y ≡ true → y ≡ x
def-of-leqb T y _ h = leqb-T-eq y h
def-of-leqb F y _ h = leqb-F-eq y h
def-of-leqb Z y hx _ = ⊥-elim (hx refl)

leqb-of-fills : (w u : ℕ → V) (φ : Fm) → fills w u φ → (k : ℕ) → leqb (w k) (u k) ≡ true
leqb-of-fills w u φ hf k = go (w k) refl
  where
  go : (x : V) → w k ≡ x → leqb (w k) (u k) ≡ true
  go Z e rewrite e = leqb-Z-left (u k)
  go T e = trans (cong (leqb (w k)) (fst hf k (λ e' → TZ (trans (sym e) e')))) (leqb-refl (w k))
  go F e = trans (cong (leqb (w k)) (fst hf k (λ e' → FZ (trans (sym e) e')))) (leqb-refl (w k))

fills-setA : (v u : ℕ → V) (φ : Fm) (a : ℕ) (x : V) → v a ≡ Z → occurs a φ ≡ true → fills v u φ → fills v (setA a x u) φ
fills-setA v u φ a x hva ho hf =
  (λ k hk → trans (setA-miss a x u k (eqb-false (λ e → hk (trans (cong v e) hva)))) (fst hf k hk)) ,
  (λ k hk → trans (setA-miss a x u k (eqb-false (λ e → true≢false (trans (sym ho) (trans (cong (λ j → occurs j φ) (sym e)) hk))))) (snd hf k hk))

leqb-setA-of : (w u : ℕ → V) (a : ℕ) (x : V) → w a ≡ x → ((k : ℕ) → ¬ (k ≡ a) → leqb (w k) (u k) ≡ true) →
               (k : ℕ) → leqb (w k) (setA a x u k) ≡ true
leqb-setA-of w u a x hwa hoff k with k ≟ℕ a
... | yes refl rewrite setA-self k x u | hwa = leqb-refl x
... | no ne rewrite setA-miss a x u k (eqb-false ne) = hoff k ne

fillV-of-ne-Z : (x : V) → ¬ (x ≡ Z) → fillV x ≡ x
fillV-of-ne-Z T _ = refl
fillV-of-ne-Z F _ = refl
fillV-of-ne-Z Z h = ⊥-elim (h refl)

fillOn : Fm → (ℕ → V) → ℕ → V
fillOn φ w k = if occurs k φ then fillV (w k) else w k

fillOn-occ : (φ : Fm) (w : ℕ → V) (k : ℕ) → occurs k φ ≡ true → fillOn φ w k ≡ fillV (w k)
fillOn-occ φ w k h rewrite h = refl

fillOn-nocc : (φ : Fm) (w : ℕ → V) (k : ℕ) → occurs k φ ≡ false → fillOn φ w k ≡ w k
fillOn-nocc φ w k h rewrite h = refl

fills-fillOn : (w : ℕ → V) (φ : Fm) → fills w (fillOn φ w) φ
fills-fillOn w φ = (λ k hk → go k hk (occurs k φ) refl) , (λ k hk → fillOn-nocc φ w k hk)
  where
  go : (k : ℕ) → ¬ (w k ≡ Z) → (b : Bool) → occurs k φ ≡ b → fillOn φ w k ≡ w k
  go k hk true e = trans (fillOn-occ φ w k e) (fillV-of-ne-Z (w k) hk)
  go k hk false e = fillOn-nocc φ w k e

definiteOn-fillOn : (w : ℕ → V) (φ : Fm) → definiteOn (fillOn φ w) φ
definiteOn-fillOn w φ k hk e = fillV-ne-Z (w k) (trans (sym (fillOn-occ φ w k hk)) e)

fillOn-agree : (φ : Fm) (w1 w2 : ℕ → V) (a : ℕ) → ((k : ℕ) → ¬ (k ≡ a) → w1 k ≡ w2 k) →
               (k : ℕ) → ¬ (k ≡ a) → fillOn φ w1 k ≡ fillOn φ w2 k
fillOn-agree φ w1 w2 a hd k hk = go (occurs k φ) refl
  where
  go : (b : Bool) → occurs k φ ≡ b → fillOn φ w1 k ≡ fillOn φ w2 k
  go true e = trans (fillOn-occ φ w1 k e) (trans (cong fillV (hd k hk)) (sym (fillOn-occ φ w2 k e)))
  go false e = trans (fillOn-nocc φ w1 k e) (trans (hd k hk) (sym (fillOn-nocc φ w2 k e)))

fillOn-at : (φ : Fm) (w : ℕ → V) (a : ℕ) (x : V) → occurs a φ ≡ true → ¬ (x ≡ Z) → w a ≡ x → fillOn φ w a ≡ x
fillOn-at φ w a x ho hx hw = trans (fillOn-occ φ w a ho) (trans (cong fillV hw) (fillV-of-ne-Z x hx))

pivotalD-of-pair : (v : ℕ → V) (φ : Fm) (a : ℕ) (u1 u2 : ℕ → V) → occurs a φ ≡ true → fills v u1 φ → fills v u2 φ →
  u1 a ≡ T → u2 a ≡ F → ((k : ℕ) → ¬ (k ≡ a) → u1 k ≡ u2 k) →
  (x y : Ph) → ¬ (x ≡ n) → ¬ (y ≡ n) → ¬ (x ≡ y) → foC u1 φ ≡ x → foC u2 φ ≡ y → pivotalD v φ a
pivotalD-of-pair v φ a u1 u2 ho hf1 hf2 ha1 ha2 hd x y hx hy hxy h1 h2 =
  fillOn φ u1 , fillOn φ u2 ,
  fills-trans v u1 (fillOn φ u1) φ hf1 (fills-fillOn u1 φ) , fills-trans v u2 (fillOn φ u2) φ hf2 (fills-fillOn u2 φ) ,
  definiteOn-fillOn u1 φ , definiteOn-fillOn u2 φ ,
  fillOn-at φ u1 a T ho TZ ha1 , fillOn-at φ u2 a F ho FZ ha2 ,
  fillOn-agree φ u1 u2 a hd , (λ e → hxy (trans (sym e1) (trans e e2)))
  where
  e1 : foC (fillOn φ u1) φ ≡ x
  e1 = foC-def-mono {u1} {fillOn φ u1} (leqb-of-fills u1 (fillOn φ u1) φ (fills-fillOn u1 φ)) {φ} {x} hx h1
  e2 : foC (fillOn φ u2) φ ≡ y
  e2 = foC-def-mono {u2} {fillOn φ u2} (leqb-of-fills u2 (fillOn φ u2) φ (fills-fillOn u2 φ)) {φ} {y} hy h2

label-exact-linear-definite : (v : ℕ → V) (a : ℕ) (φ : Fm) → linMarks v φ → labF v φ a ≡ true → pivotalD v φ a
label-exact-linear-definite v a φ hlin hl with label-exact-linear v a φ hlin hl
... | (w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne) = case (foC w1 φ) (foC w2 φ) refl refl
  where
  ho : occurs a φ ≡ true
  ho = pivotal-occurs v φ a (w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne)
  TF : ¬ (T ≡ F)
  TF ()
  gva : (x : V) → v a ≡ x → v a ≡ Z
  gva Z e = e
  gva T e = ⊥-elim (TF (trans (sym ha1) (trans (fst hf1 a (λ e' → TZ (trans (sym e) e'))) (trans (sym (fst hf2 a (λ e' → TZ (trans (sym e) e')))) ha2))))
  gva F e = ⊥-elim (TF (trans (sym ha1) (trans (fst hf1 a (λ e' → FZ (trans (sym e) e'))) (trans (sym (fst hf2 a (λ e' → FZ (trans (sym e) e')))) ha2))))
  hva : v a ≡ Z
  hva = gva (v a) refl
  hlin1 = linMarks-of-fills v w1 φ hlin hf1
  hlin2 = linMarks-of-fills v w2 φ hlin hf2
  hvu1 : (u : ℕ → V) → fills w1 u φ → fills v u φ
  hvu1 u hu = fills-trans v w1 u φ hf1 hu
  hvu2 : (u : ℕ → V) → fills w2 u φ → fills v u φ
  hvu2 u hu = fills-trans v w2 u φ hf2 hu
  tf : ¬ (t ≡ f)
  tf ()
  ft : ¬ (f ≡ t)
  ft ()
  tn : ¬ (t ≡ n)
  tn ()
  fn : ¬ (f ≡ n)
  fn ()
  -- w2 is open (n): drive it to the value opposite to w1's, keep a at F
  from2 : (u : ℕ → V) → fills w2 u φ → (u a ≡ F) × ((k : ℕ) → ¬ (k ≡ a) → leqb (w1 k) (u k) ≡ true)
  from2 u hfu = trans (fst hfu a (λ e → FZ (trans (sym ha2) e))) ha2 ,
                (λ k hk → subst' (λ q → leqb q (u k) ≡ true) (sym (hd k hk)) (leqb-of-fills w2 u φ hfu k))
    where subst' : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
          subst' P refl p = p
  from1 : (u : ℕ → V) → fills w1 u φ → (u a ≡ T) × ((k : ℕ) → ¬ (k ≡ a) → leqb (w2 k) (u k) ≡ true)
  from1 u hfu = trans (fst hfu a (λ e → TZ (trans (sym ha1) e))) ha1 ,
                (λ k hk → subst' (λ q → leqb q (u k) ≡ true) (hd k hk) (leqb-of-fills w1 u φ hfu k))
    where subst' : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
          subst' P refl p = p
  case : (x y : Ph) → foC w1 φ ≡ x → foC w2 φ ≡ y → pivotalD v φ a
  case t t h1 h2 = ⊥-elim (hne (trans h1 (sym h2)))
  case f f h1 h2 = ⊥-elim (hne (trans h1 (sym h2)))
  case n n h1 h2 = ⊥-elim (hne (trans h1 (sym h2)))
  case t f h1 h2 = pivotalD-of-pair v φ a w1 w2 ho hf1 hf2 ha1 ha2 hd t f tn fn tf h1 h2
  case f t h1 h2 = pivotalD-of-pair v φ a w1 w2 ho hf1 hf2 ha1 ha2 hd f t fn tn ft h1 h2
  case t n h1 h2 with snd (drivable w2 φ hlin2 h2)
  ... | (u , hfu , hu) = pivotalD-of-pair v φ a (setA a T u) u ho (fills-setA v u φ a T hva ho (hvu2 u hfu)) (hvu2 u hfu)
          (setA-self a T u) (fst (from2 u hfu)) (λ k hk → setA-miss a T u k (eqb-false hk)) t f tn fn tf
          (foC-t-mono (leqb-setA-of w1 u a T ha1 (snd (from2 u hfu))) {φ} h1) hu
  case f n h1 h2 with fst (drivable w2 φ hlin2 h2)
  ... | (u , hfu , hu) = pivotalD-of-pair v φ a (setA a T u) u ho (fills-setA v u φ a T hva ho (hvu2 u hfu)) (hvu2 u hfu)
          (setA-self a T u) (fst (from2 u hfu)) (λ k hk → setA-miss a T u k (eqb-false hk)) f t fn tn ft
          (foC-f-mono (leqb-setA-of w1 u a T ha1 (snd (from2 u hfu))) {φ} h1) hu
  case n t h1 h2 with snd (drivable w1 φ hlin1 h1)
  ... | (u , hfu , hu) = pivotalD-of-pair v φ a u (setA a F u) ho (hvu1 u hfu) (fills-setA v u φ a F hva ho (hvu1 u hfu))
          (fst (from1 u hfu)) (setA-self a F u) (λ k hk → sym (setA-miss a F u k (eqb-false hk))) f t fn tn ft
          hu (foC-t-mono (leqb-setA-of w2 u a F ha2 (snd (from1 u hfu))) {φ} h2)
  case n f h1 h2 with fst (drivable w1 φ hlin1 h1)
  ... | (u , hfu , hu) = pivotalD-of-pair v φ a u (setA a F u) ho (hvu1 u hfu) (fills-setA v u φ a F hva ho (hvu1 u hfu))
          (fst (from1 u hfu)) (setA-self a F u) (λ k hk → sym (setA-miss a F u k (eqb-false hk))) t f tn fn tf
          hu (foC-f-mono (leqb-setA-of w2 u a F ha2 (snd (from1 u hfu))) {φ} h2)
