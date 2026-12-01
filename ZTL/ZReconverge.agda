-- ZTL.ZReconverge — reconvergence: eligibility of a joined bundle is exactly the eligibility of both parts (the verdict
-- of a concatenation is the meet of the verdicts), so reconverging grounds moves the VERDICT (Z to F), never the
-- eligibility; the greedy over-grant recombines neutrally.
-- Twin of ../ZTL/lean/ZReconverge.lean (Logik2, 2026-11-28).
module ZTL.ZReconverge where

open import Prelude.Base
open import Prelude.List using (_++_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide)
open import ZTL.RelianceBridge using (bundle; verdict; eligible; proofValid)

zand-assoc : (x y z : V) → zand (zand x y) z ≡ zand x (zand y z)
zand-assoc = decide

append-nil' : (l : List Fm) → l ++ [] ≡ l
append-nil' [] = refl
append-nil' (a ∷ l) = cong (a ∷_) (append-nil' l)

eligible-nil : (m : ℕ → V) → eligible m [] ≡ true
eligible-nil m = refl

zand-eq-T : (x y : V) → (zand x y ≡ T) ↔ ((x ≡ T) × (y ≡ T))
zand-eq-T = decide

T-of-beq : (x : V) → (x ==V T) ≡ true → x ≡ T
T-of-beq = decide

beq-of-T : (x : V) → x ≡ T → (x ==V T) ≡ true
beq-of-T = decide

verdict-append : (m : ℕ → V) (Γ₁ Γ₂ : List Fm) → ¬ (Γ₁ ≡ []) → ¬ (Γ₂ ≡ []) →
                 verdict m (Γ₁ ++ Γ₂) ≡ zand (verdict m Γ₁) (verdict m Γ₂)
verdict-append m [] Γ₂ h1 _ = ⊥-elim (h1 refl)
verdict-append m (φ ∷ []) [] _ h2 = ⊥-elim (h2 refl)
verdict-append m (φ ∷ []) (ψ ∷ r') _ _ = refl
verdict-append m (φ ∷ ψ ∷ r') Γ₂ _ h2 =
  trans (cong (zand (evalF m φ)) (verdict-append m (ψ ∷ r') Γ₂ (λ ()) h2))
        (sym (zand-assoc (evalF m φ) (verdict m (ψ ∷ r')) (verdict m Γ₂)))

eligible-append-iff : (m : ℕ → V) (Γ₁ Γ₂ : List Fm) → (eligible m (Γ₁ ++ Γ₂) ≡ true) ↔ ((eligible m Γ₁ ≡ true) × (eligible m Γ₂ ≡ true))
eligible-append-iff m [] Γ₂ = mk↔ (λ h → refl , h) snd
eligible-append-iff m (φ ∷ r) [] rewrite append-nil' (φ ∷ r) = mk↔ (λ h → h , refl) fst
eligible-append-iff m (φ ∷ r) (ψ ∷ r') = mk↔ fwd bwd
  where
  app = verdict-append m (φ ∷ r) (ψ ∷ r') (λ ()) (λ ())
  fwd : eligible m ((φ ∷ r) ++ (ψ ∷ r')) ≡ true → (eligible m (φ ∷ r) ≡ true) × (eligible m (ψ ∷ r') ≡ true)
  fwd h with _↔_.to (zand-eq-T (verdict m (φ ∷ r)) (verdict m (ψ ∷ r'))) (trans (sym app) (T-of-beq _ h))
  ... | (a , b) = beq-of-T _ a , beq-of-T _ b
  bwd : (eligible m (φ ∷ r) ≡ true) × (eligible m (ψ ∷ r') ≡ true) → eligible m ((φ ∷ r) ++ (ψ ∷ r')) ≡ true
  bwd h = beq-of-T _ (trans app (cong₂ zand (T-of-beq _ (fst h)) (T-of-beq _ (snd h))))

no-reconvergence-witness : (m : ℕ → V) (Γ₁ Γ₂ : List Fm) → eligible m Γ₁ ≡ true → eligible m Γ₂ ≡ true → eligible m (Γ₁ ++ Γ₂) ≡ true
no-reconvergence-witness m Γ₁ Γ₂ h1 h2 = _↔_.from (eligible-append-iff m Γ₁ Γ₂) (h1 , h2)

reconvergence-moves-the-verdict-not-eligibility :
  (verdict (λ _ → Z) (proofValid ∷ []) ≡ Z) × (verdict (λ _ → Z) (proofValid ∷ proofValid ∷ []) ≡ F)
  × (eligible (λ _ → Z) (proofValid ∷ []) ≡ false) × (eligible (λ _ → Z) (proofValid ∷ proofValid ∷ []) ≡ false)
reconvergence-moves-the-verdict-not-eligibility = refl , refl , refl , refl

overgrant-recombines-neutrally :
  (eligible (λ _ → Z) (neg (neg proofValid) ∷ []) ≡ true) × (eligible (λ _ → Z) (neg (neg proofValid) ∷ neg (neg proofValid) ∷ []) ≡ true)
overgrant-recombines-neutrally = refl , refl
