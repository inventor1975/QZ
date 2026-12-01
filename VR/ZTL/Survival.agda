{-# OPTIONS --guardedness #-}
-- VR.ZTL.Survival — what of SetsOp survives on ZTL: membership verdicts with certificates (the twin of EqVerdict);
-- the vn membership register total and classical; membership transported along earned identity; strong
-- extensionality and AFA uniqueness MOVED as rules that construct identity certificates.
-- Twin of ../VR/VRCycle/VR/ZTL/Survival.lean. Names: MemVerdict's val/sound are mval/msound-T/msound-F.
module VR.ZTL.Survival where

open import Prelude.Base
open import Prelude.Level using (Level; Σℓ; _,_; _↔ℓ_)
import Prelude.Level as L
open import Prelude.Nat using (_≤_; z≤n; s≤s; subst)
open import ZTL.Values using (T; F; Z) renaming (V to ZV)
open import VR.Sets.Op.Pointed using (OpSet; Equiv; Mem)
open import VR.Sets.Op.Closure using (mem-congr)
open import VR.Sets.Op.Omega using (vn)
open import VR.Sets.Op.Extensionality using (ext)
open import VR.Sets.Op.Becoming using (_<_; vn-lt-mem; vn-mem-iff; vn-inj)
open import VR.Sets.Op.AFA using (IsDecoration; decoration-unique)
open import VR.ZTL.Atoms using (EqVerdict; earnedT; val; sound-T)

-- A verdict on the membership atom x ∈ y, carried with its certificate.
data MemVerdict {ℓ : Level} (x y : OpSet ℓ) : Set ℓ where
  mearnedT : Mem x y → MemVerdict x y
  mearnedF : (Mem x y → ⊥) → MemVerdict x y
  munexamined : MemVerdict x y

mval : {ℓ : Level} {x y : OpSet ℓ} → MemVerdict x y → ZV
mval (mearnedT _) = T
mval (mearnedF _) = F
mval munexamined = Z

msound-T : {ℓ : Level} {x y : OpSet ℓ} (v : MemVerdict x y) → mval v ≡ T → Mem x y
msound-T (mearnedT w) _ = w
msound-T (mearnedF _) ()
msound-T munexamined ()

msound-F : {ℓ : Level} {x y : OpSet ℓ} (v : MemVerdict x y) → mval v ≡ F → Mem x y → ⊥
msound-F (mearnedF w) _ = w
msound-F (mearnedT _) ()
msound-F munexamined ()

decLt : (k m : ℕ) → Dec (k < m)
decLt k zero = no (λ ())
decLt zero (suc m) = yes (s≤s z≤n)
decLt (suc k) (suc m) with decLt k m
... | yes h = yes (s≤s h)
... | no h = no (λ { (s≤s h') → h h' })

-- THE vn MEMBERSHIP REGISTER IS TOTAL AND CLASSICAL.
vnMemVerdict : (k m : ℕ) → MemVerdict (vn k) (vn m)
vnMemVerdict k m with decLt k m
... | yes h = mearnedT (vn-lt-mem h)
... | no h = mearnedF refute
  where
  refute : Mem (vn k) (vn m) → ⊥
  refute hmem with L.to (vn-mem-iff (vn k) m) hmem
  ... | j , hj , he = h (subst (λ i → i < m) (sym (vn-inj he)) hj)

vnMemVerdict-ne-Z : (k m : ℕ) → ¬ (mval (vnMemVerdict k m) ≡ Z)
vnMemVerdict-ne-Z k m with decLt k m
... | yes h = λ ()
... | no h = λ ()

vnMemVerdict-T-iff : (k m : ℕ) → (mval (vnMemVerdict k m) ≡ T) ↔ (k < m)
vnMemVerdict-T-iff k m with decLt k m
... | yes h = mk↔ (λ _ → h) (λ _ → refl)
... | no h = mk↔ (λ ()) (λ hk → ⊥-elim (h hk))

-- Earned membership transports along earned identity: two certificates yield the third.
memCongrVerdict : {ℓ : Level} {x y z : OpSet ℓ} (v : EqVerdict x y) (w : MemVerdict z x) → val v ≡ T → mval w ≡ T → MemVerdict z y
memCongrVerdict v w hv hw = mearnedT (mem-congr (sound-T v hv) (msound-T w hw))

memCongrVerdict-val : {ℓ : Level} {x y z : OpSet ℓ} (v : EqVerdict x y) (w : MemVerdict z x) (hv : val v ≡ T) (hw : mval w ≡ T) →
  mval (memCongrVerdict v w hv hw) ≡ T
memCongrVerdict-val v w hv hw = refl

-- STRONG EXTENSIONALITY, MOVED: from member-matching data the identity certificate is constructed.
extVerdict : {ℓ : Level} {x y : OpSet ℓ} → ((z : OpSet ℓ) → Mem z x ↔ℓ Mem z y) → EqVerdict x y
extVerdict h = earnedT (ext h)

extVerdict-val : {ℓ : Level} {x y : OpSet ℓ} (h : (z : OpSet ℓ) → Mem z x ↔ℓ Mem z y) → val (extVerdict h) ≡ T
extVerdict-val h = refl

-- AFA UNIQUENESS, MOVED: two decorations of one graph carry EARNED identity at every vertex.
afaVerdict : {ℓ : Level} {G : Set ℓ} {E : G → G → Set ℓ} {d d' : G → OpSet ℓ} → IsDecoration E d → IsDecoration E d' → (v : G) → EqVerdict (d v) (d' v)
afaVerdict hd hd' v = earnedT (decoration-unique hd hd' v)

afaVerdict-val : {ℓ : Level} {G : Set ℓ} {E : G → G → Set ℓ} {d d' : G → OpSet ℓ} (hd : IsDecoration E d) (hd' : IsDecoration E d') (v : G) →
  val (afaVerdict hd hd' v) ≡ T
afaVerdict-val hd hd' v = refl
