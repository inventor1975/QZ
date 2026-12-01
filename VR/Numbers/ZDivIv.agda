-- VR.Numbers.ZDivIv — the reciprocal interval, computed then CHECKED. Twin of ../ZTL/lean/ZDivIv.lean (2026-11-27).
-- 1/x on [l, h] with l > 0: guesses q₁ ≈ 1/h, q₂ ≈ 1/l, then the kernel CHECKS 0 ≤ q₁, q₁·h ≤ 1, 0 ≤ q₂, q₂·l ≥ 1
-- (a negative interval goes through the sign). mem-inv: with x·t = 1, t lies in the result — proved through
-- le-of-not-pos (q₁ > t would make (q₁ − t)·x > 0, against q₁·x ≤ q₁·h ≤ 1). The GUESSER is a parameter (g₁ g₂ : D → D):
-- soundness rests on the checks, not on how the guesses were made; Lean's recipD (Nat division) is one guesser.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZDivIv where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dmul; dneg; dle; ble; ble-sound; and-split)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZIv using (Iv)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (blt; zeroD; oneD)
import VR.Numbers.ZAff as ZA

posX negX : D → Bool
posX d = blt (BZ.n (D.m d)) (BZ.p (D.m d))
negX d = blt (BZ.p (D.m d)) (BZ.n (D.m d))

negIv : Iv → Iv
negIv J = dneg (snd J) , dneg (fst J)

mapN : Maybe Iv → Maybe Iv
mapN nothing = nothing
mapN (just J) = just (negIv J)

module Reading (g1 g2 : D → D) where
  -- 1/x on [l, h], l > 0: [q₁, q₂] with 0 ≤ q₁, q₁·h ≤ 1, 0 ≤ q₂, q₂·l ≥ 1 CHECKED
  invChk : Iv → Bool
  invChk I = posX (fst I) && (dle zeroD (g1 (snd I)) && (dle (dmul (g1 (snd I)) (snd I)) oneD &&
             (dle zeroD (g2 (fst I)) && dle oneD (dmul (g2 (fst I)) (fst I)))))

  ivInvPos : Iv → Maybe Iv
  ivInvPos I = if invChk I then just (g1 (snd I) , g2 (fst I)) else nothing

  ivInv : Iv → Maybe Iv
  ivInv I = if posX (fst I) then ivInvPos I else (if negX (snd I) then mapN (ivInvPos (negIv I)) else nothing)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half) (g1 g2 : D → D) where
    open ZF.CFLaws LW
    open ZF.Field S half half-spec LW using (ap; pos-one)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-mul; dv-neg; dle-sound; nI; nI-le; zv; hp)
    open ZI.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) using (Mem; le-mul-left')
    open ZA.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) using (dv-zeroD; dv-oneD)
    open Reading g1 g2

    E : List A → ℕ → A
    E = envOf zer

    pos-hp : (k : ℕ) → pos (hp k)
    pos-hp zero = pos-one
    pos-hp (suc k) = pos-mul pos-half (pos-hp k)

    pos-of-posX : (d : D) → posX d ≡ true → pos (dv d)
    pos-of-posX d h = pos-mul (pos-mono pos-one (lin (envOf zer (P ∷ N ∷ [])) (((padd pone (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pone (padd (atom 0) (pneg (atom 1))) (l , tt) refl)) (pos-hp (D.e d))
      where
      P = nI (BZ.p (D.m d)) ; N = nI (BZ.n (D.m d))
      l : le (add one N) P
      l = nI-le (ble-sound (suc (BZ.n (D.m d))) (BZ.p (D.m d)) h)

    mem-congr : {x y : A} {K : Iv} → r x y → Mem y K → Mem x K
    mem-congr e (h1 , h2) = le-respects (r-refl _) (r-symm e) h1 , le-respects (r-symm e) (r-refl _) h2

    -- the checked bounds read, given the five checks
    mem-inv-chk : {x t : A} {I : Iv} → Mem x I → invChk I ≡ true → r (mul x t) one → Mem t (g1 (snd I) , g2 (fst I))
    mem-inv-chk {x} {t} {I} hx hb ht =
      le-of-not-pos {Q1} {t} (λ H → pos-not-le (pos-mul H px) (lin (envOf zer (Q1 ∷ t ∷ x ∷ h ∷ [])) (((pmul (atom 0) (atom 2)) , (pmul (atom 0) (atom 3))) ∷ ((pmul (atom 0) (atom 3)) , pone) ∷ ((pmul (atom 2) (atom 1)) , pone) ∷ (pone , (pmul (atom 2) (atom 1))) ∷ []) (1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 0) (pneg (atom 1))) (atom 2)) pzero (m1 , b1 , t1 , t2 , tt) refl)) ,
      le-of-not-pos {t} {Q2} (λ H → pos-not-le (pos-mul H px) (lin (envOf zer (Q2 ∷ t ∷ x ∷ l ∷ [])) (((pmul (atom 0) (atom 3)) , (pmul (atom 0) (atom 2))) ∷ (pone , (pmul (atom 0) (atom 3))) ∷ ((pmul (atom 2) (atom 1)) , pone) ∷ (pone , (pmul (atom 2) (atom 1))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (pmul (padd (atom 1) (pneg (atom 0))) (atom 2)) pzero (m2 , b2 , t1 , t2 , tt) refl))
      where
      q1 = g1 (snd I) ; q2 = g2 (fst I) ; Q1 = dv q1 ; Q2 = dv q2 ; l = dv (fst I) ; h = dv (snd I)
      s1 = and-split (posX (fst I)) _ hb
      s2 = and-split (dle zeroD q1) _ (snd s1)
      s3 = and-split (dle (dmul q1 (snd I)) oneD) _ (snd s2)
      s4 = and-split (dle zeroD q2) _ (snd s3)
      px : pos x
      px = pos-mono (pos-of-posX (fst I) (fst s1)) (fst hx)
      z1 : le zer Q1
      z1 = le-respects dv-zeroD (r-refl _) (dle-sound {zeroD} {q1} (fst s2))
      z2 : le zer Q2
      z2 = le-respects dv-zeroD (r-refl _) (dle-sound {zeroD} {q2} (fst s4))
      b1 : le (mul Q1 h) one
      b1 = le-respects (dv-mul q1 (snd I)) dv-oneD (dle-sound {dmul q1 (snd I)} {oneD} (fst s3))
      b2 : le one (mul Q2 l)
      b2 = le-respects dv-oneD (dv-mul q2 (fst I)) (dle-sound {oneD} {dmul q2 (fst I)} (snd s4))
      t1 : le (mul x t) one
      t1 = le-respects (r-refl _) ht (le-refl (mul x t))
      t2 : le one (mul x t)
      t2 = le-respects ht (r-refl _) (le-refl (mul x t))
      m1 : le (mul Q1 x) (mul Q1 h)
      m1 = le-mul-left' (snd hx) z1
      m2 : le (mul Q2 l) (mul Q2 x)
      m2 = le-mul-left' (fst hx) z2

    mem-inv-pos : {x t : A} {I J : Iv} → Mem x I → ivInvPos I ≡ just J → r (mul x t) one → Mem t J
    mem-inv-pos {x} {t} {I} {J} hx h ht = go (invChk I) refl h
      where
      go : (b : Bool) → b ≡ invChk I → (if b then just (g1 (snd I) , g2 (fst I)) else nothing) ≡ just J → Mem t J
      go true e h' = subst (Mem t) (just-inj h') (mem-inv-chk hx (sym e) ht)
      go false e ()

    mem-inv-neg : {x t : A} {I J' : Iv} → Mem x I → ivInvPos (negIv I) ≡ just J' → r (mul x t) one → Mem t (negIv J')
    mem-inv-neg {x} {t} {I} {J'} hx hJ ht =
      le-respects (r-symm (dv-neg (snd J'))) (r-refl t) (lin (envOf zer (t ∷ B ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((snd m) , tt) refl) , le-respects (r-refl t) (r-symm (dv-neg (fst J'))) (lin (envOf zer (t ∷ A0 ∷ [])) (((atom 1) , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) (pneg (atom 1)) ((fst m) , tt) refl)
      where
      u = dv (snd I) ; l = dv (fst I)
      hx' : Mem (neg x) (negIv I)
      hx' = le-respects (r-symm (dv-neg (snd I))) (r-refl _) (lin (envOf zer (x ∷ u ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) ((snd hx) , tt) refl) , le-respects (r-refl _) (r-symm (dv-neg (fst I))) (lin (envOf zer (x ∷ l ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (pneg (atom 1)) ((fst hx) , tt) refl)
      ht' : r (mul (neg x) (neg t)) one
      ht' = r-trans (eq-of-normC (E (x ∷ t ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) refl) ht
      m = mem-inv-pos hx' hJ ht'
      B = dv (snd J') ; A0 = dv (fst J')

    -- t with x·t = 1 lies in the reciprocal interval of any interval holding x
    mem-inv : {x t : A} {I J : Iv} → Mem x I → ivInv I ≡ just J → r (mul x t) one → Mem t J
    mem-inv {x} {t} {I} {J} hx h ht = go1 (posX (fst I)) (negX (snd I)) h
      where
      go2 : (o : Maybe Iv) → o ≡ ivInvPos (negIv I) → mapN o ≡ just J → Mem t J
      go2 nothing e ()
      go2 (just J') e h' = subst (Mem t) (just-inj h') (mem-inv-neg hx (sym e) ht)
      go1 : (b1 b2 : Bool) → (if b1 then ivInvPos I else (if b2 then mapN (ivInvPos (negIv I)) else nothing)) ≡ just J → Mem t J
      go1 true b2 h' = mem-inv-pos hx h' ht
      go1 false true h' = go2 (ivInvPos (negIv I)) refl h'
      go1 false false ()

    -- the quotient's value: with vb·v = va and vb·t = 1, v = va·t
    quot-val : {va vb v t : A} → ap vb → r (mul vb v) va → r (mul vb t) one → r v (mul va t)
    quot-val {va} {vb} {v} {t} hb hv ht =
      r-trans (r-symm (r-trans (mul-congr ht (r-refl v)) (one-mul v)))
        (r-trans (eq-of-normC (E (vb ∷ t ∷ v ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (pmul (atom 0) (atom 2)) (atom 1)) refl)
          (mul-congr hv (r-refl t)))

-- [1, 2] with the guesses 1/2, 1: CHECKED and accepted; [−2, −1] through the sign; a bad guess (1 for 1/h) refused
private
  half' one' two' : D
  half' = dy (bz 1 0) 1
  one' = dy (bz 1 0) 0
  two' = dy (bz 2 0) 0
  isJust : Maybe Iv → Bool
  isJust nothing = false
  isJust (just _) = true

example-pos : isJust (Reading.ivInv (λ _ → half') (λ _ → one') (one' , two')) ≡ true
example-pos = refl

example-neg : isJust (Reading.ivInv (λ _ → half') (λ _ → one') (dneg two' , dneg one')) ≡ true
example-neg = refl

example-refused : isJust (Reading.ivInv (λ _ → one') (λ _ → one') (one' , two')) ≡ false
example-refused = refl
