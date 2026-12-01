-- VR.Numbers.ZAff — the AFFINE reading of a polynomial expression over a box, computed by the kernel. Twin of
-- ../ZTL/lean/ZAff.lean (2026-11-27), a tail of the Lean-checked check_none. A form is c + Σ sᵢ·(xᵢ − mᵢ) ± e, mᵢ the
-- midpoint of variable i's interval in the box (computed from the box, not stored — so equal variables MERGE and
-- x − x cancels, which the interval reading cannot do: example-cancel / example-interval-cannot below). + and − are
-- exact on the linear part; × keeps c₁c₂ + c₁L₂ + c₂L₁ and bounds the rest by |c₁|e₂ + |c₂|e₁ + (R₁ + e₁)(R₂ + e₂),
-- Rᵢ = Σ |s|·rᵢ (ZIv.mul-lower / mul-upper on [−A, A] × [−B, B]). The interval of a form is [c − R − e, c + R + e].
-- afE-sound / afIvE-sound: in every constructive ordered field. The rounding is a PARAMETER with its soundness
-- (rd d ≤ d ≤ ru d), as in ZIv. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZAff where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle; beq; ble; beq-sound; ble-sound)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZPoly using (PX; xvar; xcst; xadd; xsub; xmul; xpow)
import VR.Numbers.ZPoly as ZP
open import VR.Numbers.ZIv using (Iv; Box)
import VR.Numbers.ZIv as ZI

-- ── forms and the kernel's operations on them ──
record AF : Set where
  constructor af
  field c : D ; L : List (ℕ × D) ; er : D

halfD : D → D
halfD d = dy (D.m d) (suc (D.e d))

-- (lo + hi)/2 and (hi − lo)/2, exact
mid rad : Iv → D
mid I = halfD (dadd (fst I) (snd I))
rad I = halfD (dadd (snd I) (dneg (fst I)))

blt : ℕ → ℕ → Bool
blt a b = ble (suc a) b

mutual
  insertL : ℕ × D → List (ℕ × D) → List (ℕ × D)
  insertL t [] = t ∷ []
  insertL t (u ∷ L) = insH t u L (beq (fst t) (fst u)) (blt (fst t) (fst u))

  insH : ℕ × D → ℕ × D → List (ℕ × D) → Bool → Bool → List (ℕ × D)
  insH t u L true b = (fst u , dadd (snd t) (snd u)) ∷ L
  insH t u L false true = t ∷ (u ∷ L)
  insH t u L false false = u ∷ insertL t L

addL : List (ℕ × D) → List (ℕ × D) → List (ℕ × D)
addL [] M = M
addL (t ∷ L) M = insertL t (addL L M)

scaleL : D → List (ℕ × D) → List (ℕ × D)
scaleL c [] = []
scaleL c (t ∷ L) = (fst t , dmul c (snd t)) ∷ scaleL c L

negL : List (ℕ × D) → List (ℕ × D)
negL [] = []
negL (t ∷ L) = (fst t , dneg (snd t)) ∷ negL L

isNeg : D → Bool
isNeg d = blt (BZ.p (D.m d)) (BZ.n (D.m d))

dabs : D → D
dabs d = if isNeg d then dneg d else d

zeroD oneD : D
zeroD = dy (bz 0 0) 0
oneD = dy (bz 1 0) 0

-- Σ |sᵢ|·rᵢ over the box (none if a variable has no interval)
radH : D → Maybe Iv → Maybe D → Maybe D
radH s nothing m = nothing
radH s (just I) nothing = nothing
radH s (just I) (just R) = just (dadd (dmul (dabs s) (rad I)) R)

radL : Box → List (ℕ × D) → Maybe D
radL B [] = just zeroD
radL B (t ∷ L) = radH (snd t) (B (fst t)) (radL B L)

varH : ℕ → Maybe Iv → Maybe AF
varH i nothing = nothing
varH i (just I) = just (af (mid I) ((i , oneD) ∷ []) zeroD)

afCst : D → AF
afCst c = af c [] zeroD

afAdd afSub : AF → AF → AF
afAdd F G = af (dadd (AF.c F) (AF.c G)) (addL (AF.L F) (AF.L G)) (dadd (AF.er F) (AF.er G))
afSub F G = af (dadd (AF.c F) (dneg (AF.c G))) (addL (AF.L F) (negL (AF.L G))) (dadd (AF.er F) (AF.er G))

mulH : AF → AF → Maybe D → Maybe D → Maybe AF
mulH F G nothing m = nothing
mulH F G (just R1) nothing = nothing
mulH F G (just R1) (just R2) = just (af (dmul (AF.c F) (AF.c G)) (addL (scaleL (AF.c F) (AF.L G)) (scaleL (AF.c G) (AF.L F)))
  (dadd (dadd (dmul (dabs (AF.c F)) (AF.er G)) (dmul (dabs (AF.c G)) (AF.er F))) (dmul (dadd R1 (AF.er F)) (dadd R2 (AF.er G)))))

afMul : Box → AF → AF → Maybe AF
afMul B F G = mulH F G (radL B (AF.L F)) (radL B (AF.L G))

bind2 : (AF → AF → Maybe AF) → Maybe AF → Maybe AF → Maybe AF
bind2 f nothing _ = nothing
bind2 f (just _) nothing = nothing
bind2 f (just a) (just b) = f a b

bind2-sound : {f : AF → AF → Maybe AF} {H : AF} {P : Set} (oa ob : Maybe AF) → bind2 f oa ob ≡ just H →
  ((x y : AF) → oa ≡ just x → ob ≡ just y → f x y ≡ just H → P) → P
bind2-sound nothing ob () k
bind2-sound (just x) nothing () k
bind2-sound (just x) (just y) h k = k x y refl refl h

-- a refused (1 + a) ≤ b means b ≤ a
ble-suc-false : (a b : ℕ) → ble (suc a) b ≡ false → b ≤ a
ble-suc-false a zero _ = z≤n
ble-suc-false zero (suc b) ()
ble-suc-false (suc a) (suc b) h = s≤s (ble-suc-false a b h)

module Reading (rd ru : D → D) where
  -- rounding of the constant and the error (the shift goes into the error)
  afRnd : AF → AF
  afRnd F = af (rd (AF.c F)) (AF.L F) (ru (dadd (AF.er F) (dabs (dadd (AF.c F) (dneg (rd (AF.c F)))))))

  mapR : Maybe AF → Maybe AF
  mapR nothing = nothing
  mapR (just F) = just (afRnd F)

  -- the interval of a form: [c − R − e, c + R + e], rounded outward
  ivH : AF → Maybe D → Maybe Iv
  ivH F nothing = nothing
  ivH F (just R) = just (rd (dadd (AF.c F) (dneg (dadd R (AF.er F)))) , ru (dadd (AF.c F) (dadd R (AF.er F))))

  afIv : Box → AF → Maybe Iv
  afIv B F = ivH F (radL B (AF.L F))

  powH : Box → AF → Maybe AF → Maybe AF
  powH B F nothing = nothing
  powH B F (just G) = mapR (afMul B F G)

  afPow : Box → AF → ℕ → Maybe AF
  afPow B F zero = just (afCst oneD)
  afPow B F (suc n) = powH B F (afPow B F n)

  epow : Box → Maybe AF → ℕ → Maybe AF
  epow B nothing k = nothing
  epow B (just F) k = afPow B F k

  -- the kernel's affine reading of an expression over a box
  afE : Box → PX → Maybe AF
  afE B (xvar i) = varH i (B i)
  afE B (xcst c) = just (afCst c)
  afE B (xadd a b) = bind2 (λ x y → just (afAdd x y)) (afE B a) (afE B b)
  afE B (xsub a b) = bind2 (λ x y → just (afSub x y)) (afE B a) (afE B b)
  afE B (xmul a b) = mapR (bind2 (afMul B) (afE B a) (afE B b))
  afE B (xpow a k) = epow B (afE B a) k

  ivE2 : Box → Maybe AF → Maybe Iv
  ivE2 B nothing = nothing
  ivE2 B (just F) = afIv B F

  -- the affine reading as an interval
  afIvE : Box → PX → Maybe Iv
  afIvE B ex = ivE2 B (afE B ex)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half) (rd ru : D → D) where
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-mul; dv-neg; le-mul-right; half-nonneg; nI; nI-le; zv; hp; hp-nonneg)
    open ZP.Sound S half half-spec mul-nonneg using (eval; powS)
    open ZI.Sound S half half-spec mul-nonneg LW rd ru using (mul-lower; mul-upper; InBox; Mem)
    open Reading rd ru

    E : List A → ℕ → A
    E = envOf zer

    dv-half : (d : D) → r (dv (halfD d)) (mul half (dv d))
    dv-half d = eq-of-normC (E (zv (D.m d) ∷ half ∷ hp (D.e d) ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl

    dv-zeroD : r (dv zeroD) zer
    dv-zeroD = eq-of-normC (E []) (pmul (padd pzero (pneg pzero)) pone) pzero refl
    dv-oneD : r (dv oneD) one
    dv-oneD = eq-of-normC (E []) (pmul (padd (padd pone pzero) (pneg pzero)) pone) pone refl
    nz-zeroD : r (neg (dv zeroD)) zer
    nz-zeroD = r-trans (neg-congr dv-zeroD) neg-zero

    -- ── the meaning of a form at a point ──
    midH : (ℕ → A) → ℕ → Maybe Iv → A
    midH pt i nothing = zer
    midH pt i (just I) = add (pt i) (neg (dv (mid I)))

    midv : Box → (ℕ → A) → ℕ → A
    midv B pt i = midH pt i (B i)

    -- the linear part at a point: Σ sᵢ·(pᵢ − mᵢ)
    linv : Box → (ℕ → A) → List (ℕ × D) → A
    linv B pt [] = zer
    linv B pt (t ∷ L) = add (mul (dv (snd t)) (midv B pt (fst t))) (linv B pt L)

    Xof : Box → (ℕ → A) → A → AF → A
    Xof B pt v F = add v (neg (add (dv (AF.c F)) (linv B pt (AF.L F))))

    -- v is within e of the form at pt
    Enc : Box → (ℕ → A) → A → AF → Set
    Enc B pt v F = le (neg (dv (AF.er F))) (Xof B pt v F) × le (Xof B pt v F) (dv (AF.er F))

    midv-some : {B : Box} {pt : ℕ → A} {i : ℕ} {I : Iv} → B i ≡ just I → r (midv B pt i) (add (pt i) (neg (dv (mid I))))
    midv-some {B} {pt} {i} {I} h = subst (λ o → r (midH pt i o) (add (pt i) (neg (dv (mid I))))) (sym h) (r-refl _)

    -- a point of the box is within the radius of the midpoint
    near-mid : {B : Box} {pt : ℕ → A} → InBox B pt → {i : ℕ} {I : Iv} → B i ≡ just I →
      le (neg (dv (rad I))) (add (pt i) (neg (dv (mid I)))) × le (add (pt i) (neg (dv (mid I)))) (dv (rad I))
    near-mid {B} {pt} hb {i} {I} hI =
      le-respects (neg-congr (r-symm er)) (add-congr (r-refl x) (neg-congr (r-symm em))) (lin (envOf zer (x ∷ l ∷ u ∷ h ∷ [])) (((pmul (atom 1) (atom 3)) , (pmul (atom 0) (atom 3))) ∷ ((padd (pmul (atom 3) (atom 0)) (pmul (atom 3) (atom 0))) , (atom 0)) ∷ ((atom 0) , (padd (pmul (atom 3) (atom 0)) (pmul (atom 3) (atom 0)))) ∷ []) (2 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (pmul (atom 3) (padd (atom 2) (pneg (atom 1))))) (padd (atom 0) (pneg (pmul (atom 3) (padd (atom 1) (atom 2))))) (q1 , p2a , p2b , tt) refl) ,
      le-respects (add-congr (r-refl x) (neg-congr (r-symm em))) (r-symm er) (lin (envOf zer (x ∷ l ∷ u ∷ h ∷ [])) (((pmul (atom 0) (atom 3)) , (pmul (atom 2) (atom 3))) ∷ ((padd (pmul (atom 3) (atom 0)) (pmul (atom 3) (atom 0))) , (atom 0)) ∷ ((atom 0) , (padd (pmul (atom 3) (atom 0)) (pmul (atom 3) (atom 0)))) ∷ []) (2 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (pmul (atom 3) (padd (atom 1) (atom 2))))) (pmul (atom 3) (padd (atom 2) (pneg (atom 1)))) (q2 , p2a , p2b , tt) refl)
      where
      x = pt i ; l = dv (fst I) ; u = dv (snd I) ; h = half
      m0 = hb i I hI
      em : r (dv (mid I)) (mul h (add l u))
      em = r-trans (dv-half (dadd (fst I) (snd I))) (mul-congr (r-refl h) (dv-add (fst I) (snd I)))
      er : r (dv (rad I)) (mul h (add u (neg l)))
      er = r-trans (dv-half (dadd (snd I) (dneg (fst I))))
             (mul-congr (r-refl h) (r-trans (dv-add (snd I) (dneg (fst I))) (add-congr (r-refl u) (dv-neg (fst I)))))
      p2 : r (add (mul h x) (mul h x)) x
      p2 = r-trans (eq-of-normC (E (h ∷ x ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (padd (atom 0) (atom 0)) (atom 1)) refl)
             (r-trans (mul-congr half-spec (r-refl x)) (one-mul x))
      p2a : le (add (mul h x) (mul h x)) x
      p2a = le-respects (r-refl _) p2 (le-refl (add (mul h x) (mul h x)))
      p2b : le x (add (mul h x) (mul h x))
      p2b = le-respects p2 (r-refl _) (le-refl (add (mul h x) (mul h x)))
      q1 : le (mul l h) (mul x h)
      q1 = le-mul-right (fst m0) half-nonneg
      q2 : le (mul x h) (mul u h)
      q2 = le-mul-right (snd m0) half-nonneg

    -- ── the linear part: merge, scale, negate ──
    mutual
      insertL-sound : (B : Box) (pt : ℕ → A) (t : ℕ × D) (L : List (ℕ × D)) →
        r (linv B pt (insertL t L)) (add (mul (dv (snd t)) (midv B pt (fst t))) (linv B pt L))
      insertL-sound B pt t [] = r-refl _
      insertL-sound B pt t (u ∷ L) = insH-sound B pt t u L (beq (fst t) (fst u)) (blt (fst t) (fst u)) refl

      insH-sound : (B : Box) (pt : ℕ → A) (t u : ℕ × D) (L : List (ℕ × D)) (b1 b2 : Bool) → b1 ≡ beq (fst t) (fst u) →
        r (linv B pt (insH t u L b1 b2)) (add (mul (dv (snd t)) (midv B pt (fst t))) (linv B pt (u ∷ L)))
      insH-sound B pt t u L true b2 e =
        r-trans (add-congr (mul-congr (dv-add (snd t) (snd u)) (r-refl Mu)) (r-refl LL))
          (r-trans (eq-of-normC (E (St ∷ Su ∷ Mu ∷ LL ∷ [])) (padd (pmul (padd (atom 0) (atom 1)) (atom 2)) (atom 3))
                     (padd (pmul (atom 0) (atom 2)) (padd (pmul (atom 1) (atom 2)) (atom 3))) refl)
            (add-congr (mul-congr (r-refl St) (r-symm mt)) (r-refl _)))
        where
        St = dv (snd t) ; Su = dv (snd u) ; Mt = midv B pt (fst t) ; Mu = midv B pt (fst u) ; LL = linv B pt L
        mt : r Mt Mu
        mt = subst (λ k → r Mt (midv B pt k)) (beq-sound (fst t) (fst u) (sym e)) (r-refl Mt)
      insH-sound B pt t u L false true e = r-refl _
      insH-sound B pt t u L false false e =
        r-trans (add-congr (r-refl (mul Su Mu)) (insertL-sound B pt t L))
          (eq-of-normC (E (St ∷ Mt ∷ Su ∷ Mu ∷ LL ∷ [])) (padd (pmul (atom 2) (atom 3)) (padd (pmul (atom 0) (atom 1)) (atom 4)))
            (padd (pmul (atom 0) (atom 1)) (padd (pmul (atom 2) (atom 3)) (atom 4))) refl)
        where
        St = dv (snd t) ; Su = dv (snd u) ; Mt = midv B pt (fst t) ; Mu = midv B pt (fst u) ; LL = linv B pt L

    addL-sound : (B : Box) (pt : ℕ → A) (L M : List (ℕ × D)) → r (linv B pt (addL L M)) (add (linv B pt L) (linv B pt M))
    addL-sound B pt [] M = r-symm (zero-add _)
    addL-sound B pt (t ∷ L) M =
      r-trans (insertL-sound B pt t (addL L M)) (r-trans (add-congr (r-refl P) (addL-sound B pt L M))
        (eq-of-normC (E (P ∷ linv B pt L ∷ linv B pt M ∷ [])) (padd (atom 0) (padd (atom 1) (atom 2))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl))
      where
      P = mul (dv (snd t)) (midv B pt (fst t))

    scaleL-sound : (B : Box) (pt : ℕ → A) (c : D) (L : List (ℕ × D)) → r (linv B pt (scaleL c L)) (mul (dv c) (linv B pt L))
    scaleL-sound B pt c [] = eq-of-normC (E (dv c ∷ [])) pzero (pmul (atom 0) pzero) refl
    scaleL-sound B pt c (t ∷ L) =
      r-trans (add-congr (mul-congr (dv-mul c (snd t)) (r-refl Mt)) (scaleL-sound B pt c L))
        (eq-of-normC (E (dv c ∷ dv (snd t) ∷ Mt ∷ linv B pt L ∷ [])) (padd (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 0) (atom 3)))
          (pmul (atom 0) (padd (pmul (atom 1) (atom 2)) (atom 3))) refl)
      where
      Mt = midv B pt (fst t)

    negL-sound : (B : Box) (pt : ℕ → A) (L : List (ℕ × D)) → r (linv B pt (negL L)) (neg (linv B pt L))
    negL-sound B pt [] = r-symm neg-zero
    negL-sound B pt (t ∷ L) =
      r-trans (add-congr (mul-congr (dv-neg (snd t)) (r-refl Mt)) (negL-sound B pt L))
        (eq-of-normC (E (dv (snd t) ∷ Mt ∷ linv B pt L ∷ [])) (padd (pmul (pneg (atom 0)) (atom 1)) (pneg (atom 2)))
          (pneg (padd (pmul (atom 0) (atom 1)) (atom 2))) refl)
      where
      Mt = midv B pt (fst t)

    -- ── signs and absolute values of dyadics, decided by the kernel ──
    dv-nonneg-of : (d : D) → isNeg d ≡ false → le zer (dv d)
    dv-nonneg-of d h = mul-nonneg z (hp-nonneg (D.e d))
      where
      P = nI (BZ.p (D.m d)) ; N = nI (BZ.n (D.m d))
      l : le N P
      l = nI-le (ble-suc-false (BZ.p (D.m d)) (BZ.n (D.m d)) h)
      z : le zer (zv (D.m d))
      z = (lin (envOf zer (P ∷ N ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg (atom 1))) (l , tt) refl)

    dv-nonpos-of : (d : D) → isNeg d ≡ true → le (dv d) zer
    dv-nonpos-of d h = le-respects (r-refl _) (zero-mul (hp (D.e d))) (le-mul-right z (hp-nonneg (D.e d)))
      where
      P = nI (BZ.p (D.m d)) ; N = nI (BZ.n (D.m d))
      l : le (add one P) N
      l = nI-le (ble-sound (suc (BZ.p (D.m d))) (BZ.n (D.m d)) h)
      z : le (zv (D.m d)) zer
      z = (lin (envOf zer (P ∷ N ∷ [])) (((padd pone (atom 0)) , (atom 1)) ∷ (pzero , pone) ∷ []) (1 ∷ 0 ∷ []) 0 1 (padd (atom 0) (pneg (atom 1))) pzero (l , zero-le-one , tt) refl)

    -- |d| bounds d both ways, and is non-negative
    dabs-sound : (d : D) → le zer (dv (dabs d)) × (le (neg (dv (dabs d))) (dv d) × le (dv d) (dv (dabs d)))
    dabs-sound d = go (isNeg d) refl
      where
      x = dv d
      go : (t : Bool) → t ≡ isNeg d →
        le zer (dv (if t then dneg d else d)) × (le (neg (dv (if t then dneg d else d))) x × le x (dv (if t then dneg d else d)))
      go true e = le-respects (r-refl zer) (r-symm (dv-neg d)) (lin (envOf zer (x ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (n , tt) refl) ,
                  (le-respects (neg-congr (r-symm (dv-neg d))) (r-refl x) (lin (envOf zer (x ∷ [])) (((atom 0) , pzero) ∷ []) (0 ∷ []) 0 0 (pneg (pneg (atom 0))) (atom 0) (n , tt) refl) , le-respects (r-refl x) (r-symm (dv-neg d)) (lin (envOf zer (x ∷ [])) (((atom 0) , pzero) ∷ []) (2 ∷ []) 0 0 (atom 0) (pneg (atom 0)) (n , tt) refl))
        where
        n = dv-nonpos-of d (sym e)
      go false e = n , ((lin (envOf zer (x ∷ [])) ((pzero , (atom 0)) ∷ []) (2 ∷ []) 0 0 (pneg (atom 0)) (atom 0) (n , tt) refl) , le-refl x)
        where
        n = dv-nonneg-of d (sym e)

    -- |a| ≤ Am, |x| ≤ R (two inequalities each) ⇒ |a·x| ≤ Am·R: the corners of [−Am, Am] × [−R, R]
    abs-mul-bound : {a x Am R : A} → le (neg Am) a → le a Am → le (neg R) x → le x R →
      le (neg (mul Am R)) (mul a x) × le (mul a x) (mul Am R)
    abs-mul-bound {a} {x} {Am} {R} ha1 ha2 hx1 hx2 =
      mul-lower {a} {x} {neg Am} {Am} {neg R} {R} {neg (mul Am R)} ha1 ha2 hx1 hx2 (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (2 ∷ []) 0 0 (pneg (pmul (atom 0) (atom 1))) (pmul (pneg (atom 0)) (pneg (atom 1))) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (0 ∷ []) 0 0 (pneg (pmul (atom 0) (atom 1))) (pmul (pneg (atom 0)) (atom 1)) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (0 ∷ []) 0 0 (pneg (pmul (atom 0) (atom 1))) (pmul (atom 0) (pneg (atom 1))) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (2 ∷ []) 0 0 (pneg (pmul (atom 0) (atom 1))) (pmul (atom 0) (atom 1)) (p0 , tt) refl) ,
      mul-upper {a} {x} {neg Am} {Am} {neg R} {R} {mul Am R} ha1 ha2 hx1 hx2 (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (0 ∷ []) 0 0 (pmul (pneg (atom 0)) (pneg (atom 1))) (pmul (atom 0) (atom 1)) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (2 ∷ []) 0 0 (pmul (pneg (atom 0)) (atom 1)) (pmul (atom 0) (atom 1)) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (2 ∷ []) 0 0 (pmul (atom 0) (pneg (atom 1))) (pmul (atom 0) (atom 1)) (p0 , tt) refl) (lin (envOf zer (Am ∷ R ∷ [])) ((pzero , (pmul (atom 0) (atom 1))) ∷ []) (0 ∷ []) 0 0 (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1)) (p0 , tt) refl)
      where
      p0 : le zer (mul Am R)
      p0 = mul-nonneg (lin (envOf zer (Am ∷ a ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 1 0 pzero (atom 0) (ha1 , ha2 , tt) refl) (lin (envOf zer (R ∷ x ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 1 0 pzero (atom 0) (hx1 , hx2 , tt) refl)

    -- ── the linear part is bounded by the radius sum ──
    LB : Box → (ℕ → A) → List (ℕ × D) → D → Set
    LB B pt L R = le (neg (dv R)) (linv B pt L) × le (linv B pt L) (dv R)

    mutual
      lin-bound : {B : Box} {pt : ℕ → A} → InBox B pt → (L : List (ℕ × D)) (R : D) → radL B L ≡ just R → LB B pt L R
      lin-bound hb [] R refl = le-respects (r-symm nz-zeroD) (r-refl zer) (le-refl zer) , le-respects (r-refl zer) (r-symm dv-zeroD) (le-refl zer)
      lin-bound {B} {pt} hb (t ∷ L) R h = lb-cons hb t L R (B (fst t)) refl (radL B L) refl h

      lb-cons : {B : Box} {pt : ℕ → A} → InBox B pt → (t : ℕ × D) (L : List (ℕ × D)) (R : D) (mI : Maybe Iv) → mI ≡ B (fst t) →
        (mR : Maybe D) → mR ≡ radL B L → radH (snd t) mI mR ≡ just R →
        le (neg (dv R)) (add (mul (dv (snd t)) (midH pt (fst t) mI)) (linv B pt L)) ×
        le (add (mul (dv (snd t)) (midH pt (fst t) mI)) (linv B pt L)) (dv R)
      lb-cons hb t L R nothing eI mR eR ()
      lb-cons hb t L R (just I) eI nothing eR ()
      lb-cons {B} {pt} hb t L R (just I) eI (just R') eR refl =
        le-respects (neg-congr (r-symm e1)) (r-refl _) (lin (envOf zer (Ab ∷ Rd ∷ Rv ∷ Sv ∷ MV ∷ LL ∷ [])) (((pneg (pmul (atom 0) (atom 1))) , (pmul (atom 3) (atom 4))) ∷ ((pneg (atom 2)) , (atom 5)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (pmul (atom 0) (atom 1)) (atom 2))) (padd (pmul (atom 3) (atom 4)) (atom 5)) ((fst tb) , (fst ih) , tt) refl) , le-respects (r-refl _) (r-symm e1) (lin (envOf zer (Ab ∷ Rd ∷ Rv ∷ Sv ∷ MV ∷ LL ∷ [])) (((pmul (atom 3) (atom 4)) , (pmul (atom 0) (atom 1))) ∷ ((atom 5) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 3) (atom 4)) (atom 5)) (padd (pmul (atom 0) (atom 1)) (atom 2)) ((snd tb) , (snd ih) , tt) refl)
        where
        Ab = dv (dabs (snd t)) ; Rd = dv (rad I) ; Rv = dv R' ; Sv = dv (snd t)
        MV = add (pt (fst t)) (neg (dv (mid I))) ; LL = linv B pt L
        ih = lin-bound hb L R' (sym eR)
        nm = near-mid hb (sym eI)
        ab = dabs-sound (snd t)
        tb = abs-mul-bound (fst (snd ab)) (snd (snd ab)) (fst nm) (snd nm)
        e1 : r (dv (dadd (dmul (dabs (snd t)) (rad I)) R')) (add (mul Ab Rd) Rv)
        e1 = r-trans (dv-add (dmul (dabs (snd t)) (rad I)) R') (add-congr (dv-mul (dabs (snd t)) (rad I)) (r-refl Rv))

    -- ── soundness of the operations ──
    enc-resp : {B : Box} {pt : ℕ → A} {v v' : A} {F : AF} → r v v' → Enc B pt v F → Enc B pt v' F
    enc-resp h (h1 , h2) = le-respects (r-refl _) (add-congr h (r-refl _)) h1 , le-respects (add-congr h (r-refl _)) (r-refl _) h2

    enc-zero : {B : Box} {pt : ℕ → A} {v : A} {c : D} {Ls : List (ℕ × D)} →
      r (add v (neg (add (dv c) (linv B pt Ls)))) zer → Enc B pt v (af c Ls zeroD)
    enc-zero k = le-respects (r-symm nz-zeroD) (r-symm k) (le-refl zer) , le-respects (r-symm k) (r-symm dv-zeroD) (le-refl zer)

    enc-var : {B : Box} {pt : ℕ → A} {i : ℕ} {I : Iv} → B i ≡ just I → Enc B pt (pt i) (af (mid I) ((i , oneD) ∷ []) zeroD)
    enc-var {B} {pt} {i} {I} h =
      enc-zero {B} {pt} {x} {mid I} {(i , oneD) ∷ []} (r-trans (add-congr (r-refl x) (neg-congr (add-congr (r-refl m) (add-congr (mul-congr dv-oneD (midv-some {B} {pt} h)) (r-refl zer)))))
        (eq-of-normC (E (x ∷ m ∷ [])) (padd (atom 0) (pneg (padd (atom 1) (padd (pmul pone (padd (atom 0) (pneg (atom 1)))) pzero)))) pzero refl))
      where
      x = pt i ; m = dv (mid I)

    enc-cst : {B : Box} {pt : ℕ → A} (c : D) → Enc B pt (dv c) (afCst c)
    enc-cst {B} {pt} c = enc-zero {B} {pt} {dv c} {c} {[]} (eq-of-normC (E (dv c ∷ [])) (padd (atom 0) (pneg (padd (atom 0) pzero))) pzero refl)

    enc-add : {B : Box} {pt : ℕ → A} {v w : A} {F G : AF} → Enc B pt v F → Enc B pt w G → Enc B pt (add v w) (afAdd F G)
    enc-add {B} {pt} {v} {w} {F} {G} hv hw =
      le-respects (neg-congr (r-symm ee)) kk (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ [])) (((pneg (atom 6)) , (padd (atom 0) (pneg (padd (atom 2) (atom 4))))) ∷ ((pneg (atom 7)) , (padd (atom 1) (pneg (padd (atom 3) (atom 5))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 6) (atom 7))) (padd (padd (atom 0) (atom 1)) (pneg (padd (padd (atom 2) (atom 3)) (padd (atom 4) (atom 5))))) ((fst hv) , (fst hw) , tt) refl) , le-respects kk (r-symm ee) (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ [])) (((padd (atom 0) (pneg (padd (atom 2) (atom 4)))) , (atom 6)) ∷ ((padd (atom 1) (pneg (padd (atom 3) (atom 5)))) , (atom 7)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 1)) (pneg (padd (padd (atom 2) (atom 3)) (padd (atom 4) (atom 5))))) (padd (atom 6) (atom 7)) ((snd hv) , (snd hw) , tt) refl)
      where
      C1 = dv (AF.c F) ; C2 = dv (AF.c G) ; L1 = linv B pt (AF.L F) ; L2 = linv B pt (AF.L G) ; E1 = dv (AF.er F) ; E2 = dv (AF.er G)
      ee = dv-add (AF.er F) (AF.er G)
      kk = add-congr (r-refl (add v w)) (neg-congr (add-congr (r-symm (dv-add (AF.c F) (AF.c G))) (r-symm (addL-sound B pt (AF.L F) (AF.L G)))))

    enc-sub : {B : Box} {pt : ℕ → A} {v w : A} {F G : AF} → Enc B pt v F → Enc B pt w G → Enc B pt (add v (neg w)) (afSub F G)
    enc-sub {B} {pt} {v} {w} {F} {G} hv hw =
      le-respects (neg-congr (r-symm ee)) kk (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ [])) (((pneg (atom 6)) , (padd (atom 0) (pneg (padd (atom 2) (atom 4))))) ∷ ((padd (atom 1) (pneg (padd (atom 3) (atom 5)))) , (atom 7)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 6) (atom 7))) (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (padd (atom 2) (pneg (atom 3))) (padd (atom 4) (pneg (atom 5)))))) ((fst hv) , (snd hw) , tt) refl) , le-respects kk (r-symm ee) (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ [])) (((padd (atom 0) (pneg (padd (atom 2) (atom 4)))) , (atom 6)) ∷ ((pneg (atom 7)) , (padd (atom 1) (pneg (padd (atom 3) (atom 5))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (padd (atom 2) (pneg (atom 3))) (padd (atom 4) (pneg (atom 5)))))) (padd (atom 6) (atom 7)) ((snd hv) , (fst hw) , tt) refl)
      where
      C1 = dv (AF.c F) ; C2 = dv (AF.c G) ; L1 = linv B pt (AF.L F) ; L2 = linv B pt (AF.L G) ; E1 = dv (AF.er F) ; E2 = dv (AF.er G)
      ee = dv-add (AF.er F) (AF.er G)
      ec : r (dv (dadd (AF.c F) (dneg (AF.c G)))) (add C1 (neg C2))
      ec = r-trans (dv-add (AF.c F) (dneg (AF.c G))) (add-congr (r-refl C1) (dv-neg (AF.c G)))
      el : r (linv B pt (addL (AF.L F) (negL (AF.L G)))) (add L1 (neg L2))
      el = r-trans (addL-sound B pt (AF.L F) (negL (AF.L G))) (add-congr (r-refl L1) (negL-sound B pt (AF.L G)))
      kk = add-congr (r-refl (add v (neg w))) (neg-congr (add-congr (r-symm ec) (r-symm el)))

    enc-add' : {B : Box} {pt : ℕ → A} {v w : A} {F G H : AF} → Enc B pt v F → Enc B pt w G → just (afAdd F G) ≡ just H → Enc B pt (add v w) H
    enc-add' {B} {pt} {v} {w} {F} {G} hv hw refl = enc-add {B} {pt} {v} {w} {F} {G} hv hw
    enc-sub' : {B : Box} {pt : ℕ → A} {v w : A} {F G H : AF} → Enc B pt v F → Enc B pt w G → just (afSub F G) ≡ just H → Enc B pt (add v (neg w)) H
    enc-sub' {B} {pt} {v} {w} {F} {G} hv hw refl = enc-sub {B} {pt} {v} {w} {F} {G} hv hw

    enc-mulH : {B : Box} {pt : ℕ → A} → InBox B pt → {v w : A} {F G H : AF} → Enc B pt v F → Enc B pt w G →
      (m1 : Maybe D) → m1 ≡ radL B (AF.L F) → (m2 : Maybe D) → m2 ≡ radL B (AF.L G) → mulH F G m1 m2 ≡ just H → Enc B pt (mul v w) H
    enc-mulH hb hv hw nothing e1 m2 e2 ()
    enc-mulH hb hv hw (just R1) e1 nothing e2 ()
    enc-mulH {B} {pt} hb {v} {w} {F} {G} hv hw (just R1) e1 (just R2) e2 refl =
      le-respects (neg-congr (r-symm ee)) kk (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ A1 ∷ A2 ∷ Q1 ∷ Q2 ∷ [])) (((pneg (pmul (atom 8) (atom 7))) , (pmul (atom 2) (padd (atom 1) (pneg (padd (atom 3) (atom 5)))))) ∷ ((pneg (pmul (atom 9) (atom 6))) , (pmul (atom 3) (padd (atom 0) (pneg (padd (atom 2) (atom 4)))))) ∷ ((pneg (pmul (padd (atom 10) (atom 6)) (padd (atom 11) (atom 7)))) , (pmul (padd (atom 0) (pneg (atom 2))) (padd (atom 1) (pneg (atom 3))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (padd (padd (pmul (atom 8) (atom 7)) (pmul (atom 9) (atom 6))) (pmul (padd (atom 10) (atom 6)) (padd (atom 11) (atom 7))))) (padd (pmul (atom 0) (atom 1)) (pneg (padd (pmul (atom 2) (atom 3)) (padd (pmul (atom 2) (atom 5)) (pmul (atom 3) (atom 4)))))) ((fst t1) , (fst t2) , (fst t3) , tt) refl) , le-respects kk (r-symm ee) (lin (envOf zer (v ∷ w ∷ C1 ∷ C2 ∷ L1 ∷ L2 ∷ E1 ∷ E2 ∷ A1 ∷ A2 ∷ Q1 ∷ Q2 ∷ [])) (((pmul (atom 2) (padd (atom 1) (pneg (padd (atom 3) (atom 5))))) , (pmul (atom 8) (atom 7))) ∷ ((pmul (atom 3) (padd (atom 0) (pneg (padd (atom 2) (atom 4))))) , (pmul (atom 9) (atom 6))) ∷ ((pmul (padd (atom 0) (pneg (atom 2))) (padd (atom 1) (pneg (atom 3)))) , (pmul (padd (atom 10) (atom 6)) (padd (atom 11) (atom 7)))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 0) (atom 1)) (pneg (padd (pmul (atom 2) (atom 3)) (padd (pmul (atom 2) (atom 5)) (pmul (atom 3) (atom 4)))))) (padd (padd (pmul (atom 8) (atom 7)) (pmul (atom 9) (atom 6))) (pmul (padd (atom 10) (atom 6)) (padd (atom 11) (atom 7)))) ((snd t1) , (snd t2) , (snd t3) , tt) refl)
      where
      c1 = AF.c F ; c2 = AF.c G ; er1 = AF.er F ; er2 = AF.er G ; ac1 = dabs c1 ; ac2 = dabs c2
      C1 = dv c1 ; C2 = dv c2 ; L1 = linv B pt (AF.L F) ; L2 = linv B pt (AF.L G) ; E1 = dv er1 ; E2 = dv er2
      A1 = dv ac1 ; A2 = dv ac2 ; Q1 = dv R1 ; Q2 = dv R2
      b1 = lin-bound hb (AF.L F) R1 (sym e1)
      b2 = lin-bound hb (AF.L G) R2 (sym e2)
      a1 = dabs-sound c1
      a2 = dabs-sound c2
      t1 = abs-mul-bound (fst (snd a1)) (snd (snd a1)) (fst hw) (snd hw)
      t2 = abs-mul-bound (fst (snd a2)) (snd (snd a2)) (fst hv) (snd hv)
      t3 = abs-mul-bound {add v (neg C1)} {add w (neg C2)} {add Q1 E1} {add Q2 E2} (lin (envOf zer (Q1 ∷ L1 ∷ E1 ∷ v ∷ C1 ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ ((pneg (atom 2)) , (padd (atom 3) (pneg (padd (atom 4) (atom 1))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 0) (atom 2))) (padd (atom 3) (pneg (atom 4))) ((fst b1) , (fst hv) , tt) refl) (lin (envOf zer (Q1 ∷ L1 ∷ E1 ∷ v ∷ C1 ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 3) (pneg (padd (atom 4) (atom 1)))) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (padd (atom 0) (atom 2)) ((snd b1) , (snd hv) , tt) refl) (lin (envOf zer (Q2 ∷ L2 ∷ E2 ∷ w ∷ C2 ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ ((pneg (atom 2)) , (padd (atom 3) (pneg (padd (atom 4) (atom 1))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (padd (atom 0) (atom 2))) (padd (atom 3) (pneg (atom 4))) ((fst b2) , (fst hw) , tt) refl) (lin (envOf zer (Q2 ∷ L2 ∷ E2 ∷ w ∷ C2 ∷ [])) (((atom 1) , (atom 0)) ∷ ((padd (atom 3) (pneg (padd (atom 4) (atom 1)))) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (padd (atom 0) (atom 2)) ((snd b2) , (snd hw) , tt) refl)
      el : r (linv B pt (addL (scaleL c1 (AF.L G)) (scaleL c2 (AF.L F)))) (add (mul C1 L2) (mul C2 L1))
      el = r-trans (addL-sound B pt (scaleL c1 (AF.L G)) (scaleL c2 (AF.L F))) (add-congr (scaleL-sound B pt c1 (AF.L G)) (scaleL-sound B pt c2 (AF.L F)))
      ee : r (dv (dadd (dadd (dmul ac1 er2) (dmul ac2 er1)) (dmul (dadd R1 er1) (dadd R2 er2))))
             (add (add (mul A1 E2) (mul A2 E1)) (mul (add Q1 E1) (add Q2 E2)))
      ee = r-trans (dv-add (dadd (dmul ac1 er2) (dmul ac2 er1)) (dmul (dadd R1 er1) (dadd R2 er2)))
             (add-congr (r-trans (dv-add (dmul ac1 er2) (dmul ac2 er1)) (add-congr (dv-mul ac1 er2) (dv-mul ac2 er1)))
                        (r-trans (dv-mul (dadd R1 er1) (dadd R2 er2)) (mul-congr (dv-add R1 er1) (dv-add R2 er2))))
      kk = add-congr (r-refl (mul v w)) (neg-congr (add-congr (r-symm (dv-mul c1 c2)) (r-symm el)))

    enc-mul : {B : Box} {pt : ℕ → A} → InBox B pt → {v w : A} {F G H : AF} → Enc B pt v F → Enc B pt w G →
      afMul B F G ≡ just H → Enc B pt (mul v w) H
    enc-mul {B} hb {F = F} {G = G} hv hw h = enc-mulH hb hv hw (radL B (AF.L F)) refl (radL B (AF.L G)) refl h

    module Rounding (rd-le : (d : D) → le (dv (rd d)) (dv d)) (le-ru : (d : D) → le (dv d) (dv (ru d))) where

      enc-rnd : {B : Box} {pt : ℕ → A} {v : A} {F : AF} → Enc B pt v F → Enc B pt v (afRnd F)
      enc-rnd {B} {pt} {v} {F} hv = (lin (envOf zer (v ∷ C ∷ RC ∷ LL ∷ Er ∷ Ad ∷ U ∷ [])) (((pneg (atom 4)) , (padd (atom 0) (pneg (padd (atom 1) (atom 3))))) ∷ ((pneg (atom 5)) , (padd (atom 1) (pneg (atom 2)))) ∷ ((padd (atom 4) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pneg (atom 6)) (padd (atom 0) (pneg (padd (atom 2) (atom 3)))) ((fst hv) , a1 , u' , tt) refl) , (lin (envOf zer (v ∷ C ∷ RC ∷ LL ∷ Er ∷ Ad ∷ U ∷ [])) (((padd (atom 0) (pneg (padd (atom 1) (atom 3)))) , (atom 4)) ∷ ((padd (atom 1) (pneg (atom 2))) , (atom 5)) ∷ ((padd (atom 4) (atom 5)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (padd (atom 2) (atom 3)))) (atom 6) ((snd hv) , a2 , u' , tt) refl)
        where
        c = AF.c F ; er = AF.er F ; rc = rd c ; δ = dadd c (dneg rc)
        C = dv c ; RC = dv rc ; LL = linv B pt (AF.L F) ; Er = dv er ; Ad = dv (dabs δ) ; U = dv (ru (dadd er (dabs δ)))
        a = dabs-sound δ
        d : r (dv δ) (add C (neg RC))
        d = r-trans (dv-add c (dneg rc)) (add-congr (r-refl C) (dv-neg rc))
        u' : le (add Er Ad) U
        u' = le-respects (dv-add er (dabs δ)) (r-refl U) (le-ru (dadd er (dabs δ)))
        a1 : le (neg Ad) (add C (neg RC))
        a1 = le-respects (r-refl _) d (fst (snd a))
        a2 : le (add C (neg RC)) Ad
        a2 = le-respects d (r-refl _) (snd (snd a))

      mapR-sound : {B : Box} {pt : ℕ → A} {v : A} {H : AF} (o : Maybe AF) → mapR o ≡ just H →
        ((M : AF) → o ≡ just M → Enc B pt v M) → Enc B pt v H
      mapR-sound nothing () k
      mapR-sound {B} {pt} {v} (just M) refl k = enc-rnd {B} {pt} {v} {M} (k M refl)

      ivH-sound : {B : Box} {pt : ℕ → A} → InBox B pt → {v : A} {F : AF} {K : Iv} → Enc B pt v F →
        (mR : Maybe D) → mR ≡ radL B (AF.L F) → ivH F mR ≡ just K → Mem v K
      ivH-sound hb hv nothing eR ()
      ivH-sound {B} {pt} hb {v} {F} hv (just R) eR refl = (lin (envOf zer (lo ∷ v ∷ C ∷ Rv ∷ Er ∷ LL ∷ [])) (((atom 0) , (padd (atom 2) (pneg (padd (atom 3) (atom 4))))) ∷ ((pneg (atom 3)) , (atom 5)) ∷ ((pneg (atom 4)) , (padd (atom 1) (pneg (padd (atom 2) (atom 5))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 1) (l' , (fst b) , (fst hv) , tt) refl) , (lin (envOf zer (hi ∷ v ∷ C ∷ Rv ∷ Er ∷ LL ∷ [])) (((padd (atom 2) (padd (atom 3) (atom 4))) , (atom 0)) ∷ ((atom 5) , (atom 3)) ∷ ((padd (atom 1) (pneg (padd (atom 2) (atom 5)))) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 1) (atom 0) (u' , (snd b) , (snd hv) , tt) refl)
        where
        c = AF.c F ; er = AF.er F ; C = dv c ; Er = dv er ; Rv = dv R ; LL = linv B pt (AF.L F)
        b = lin-bound hb (AF.L F) R (sym eR)
        lo = dv (rd (dadd c (dneg (dadd R er)))) ; hi = dv (ru (dadd c (dadd R er)))
        el : r (dv (dadd c (dneg (dadd R er)))) (add C (neg (add Rv Er)))
        el = r-trans (dv-add c (dneg (dadd R er))) (add-congr (r-refl C) (r-trans (dv-neg (dadd R er)) (neg-congr (dv-add R er))))
        l' : le lo (add C (neg (add Rv Er)))
        l' = le-respects (r-refl lo) el (rd-le (dadd c (dneg (dadd R er))))
        eu : r (dv (dadd c (dadd R er))) (add C (add Rv Er))
        eu = r-trans (dv-add c (dadd R er)) (add-congr (r-refl C) (dv-add R er))
        u' : le (add C (add Rv Er)) hi
        u' = le-respects eu (r-refl hi) (le-ru (dadd c (dadd R er)))

      afIv-sound : {B : Box} {pt : ℕ → A} → InBox B pt → {v : A} {F : AF} {K : Iv} → Enc B pt v F → afIv B F ≡ just K → Mem v K
      afIv-sound {B} hb {F = F} hv h = ivH-sound hb hv (radL B (AF.L F)) refl h

      afPow-sound : {B : Box} {pt : ℕ → A} → InBox B pt → {v : A} {F : AF} → Enc B pt v F →
        (n : ℕ) (H : AF) → afPow B F n ≡ just H → Enc B pt (powS v n) H
      afPow-sound {B} {pt} hb hv zero H refl = enc-resp {B} {pt} {dv oneD} {one} {afCst oneD} dv-oneD (enc-cst {B} {pt} oneD)
      afPow-sound {B} {pt} hb {v} {F} hv (suc n) H h = go (afPow B F n) refl h
        where
        go : (mG : Maybe AF) → mG ≡ afPow B F n → powH B F mG ≡ just H → Enc B pt (mul v (powS v n)) H
        go nothing eG ()
        go (just G) eG h' = mapR-sound {B} {pt} {mul v (powS v n)} (afMul B F G) h' (λ M eM → enc-mul hb {v} {powS v n} {F} {G} hv (afPow-sound hb hv n G (sym eG)) eM)

      -- THE AFFINE READING ENCLOSES THE VALUE, at every point of the box, in every constructive ordered field
      afE-sound : {B : Box} {pt : ℕ → A} → InBox B pt → (ex : PX) (F : AF) → afE B ex ≡ just F → Enc B pt (eval pt ex) F
      afE-sound {B} {pt} hb (xvar i) F h = go (B i) refl h
        where
        go : (mI : Maybe Iv) → mI ≡ B i → varH i mI ≡ just F → Enc B pt (pt i) F
        go nothing eI ()
        go (just I) eI h' = subst (Enc B pt (pt i)) (just-inj h') (enc-var {B} {pt} {i} {I} (sym eI))
      afE-sound {B} {pt} hb (xcst c) F refl = enc-cst {B} {pt} c
      afE-sound {B} {pt} hb (xadd a b) F h =
        bind2-sound (afE B a) (afE B b) h (λ x y ex ey hk → enc-add' {B} {pt} {eval pt a} {eval pt b} {x} {y} (afE-sound hb a x ex) (afE-sound hb b y ey) hk)
      afE-sound {B} {pt} hb (xsub a b) F h =
        bind2-sound (afE B a) (afE B b) h (λ x y ex ey hk → enc-sub' {B} {pt} {eval pt a} {eval pt b} {x} {y} (afE-sound hb a x ex) (afE-sound hb b y ey) hk)
      afE-sound {B} {pt} hb (xmul a b) F h =
        mapR-sound {B} {pt} {mul (eval pt a) (eval pt b)} (bind2 (afMul B) (afE B a) (afE B b)) h
          (λ M eM → bind2-sound (afE B a) (afE B b) eM (λ x y ex ey hk → enc-mul hb {eval pt a} {eval pt b} {x} {y} (afE-sound hb a x ex) (afE-sound hb b y ey) hk))
      afE-sound {B} {pt} hb (xpow a k) F h = go (afE B a) refl h
        where
        go : (mF : Maybe AF) → mF ≡ afE B a → epow B mF k ≡ just F → Enc B pt (powS (eval pt a) k) F
        go nothing eF ()
        go (just G) eF h' = afPow-sound hb (afE-sound hb a G (sym eF)) k F h'

      afIvE-sound : {B : Box} {pt : ℕ → A} → InBox B pt → (ex : PX) (K : Iv) → afIvE B ex ≡ just K → Mem (eval pt ex) K
      afIvE-sound {B} {pt} hb ex K h = go (afE B ex) refl h
        where
        go : (mF : Maybe AF) → mF ≡ afE B ex → ivE2 B mF ≡ just K → Mem (eval pt ex) K
        go nothing eF ()
        go (just F) eF h' = afIv-sound hb (afE-sound hb ex F (sym eF)) h'

-- x − x on x ∈ [1, 2] (exact rounding): the affine reading is [0, 0]; the interval reading is [−1, 1]
private
  B3 : Box
  B3 zero = just (dy (bz 1 0) 0 , dy (bz 2 0) 0)
  B3 (suc _) = nothing
  B4 : Box
  B4 zero = just (dy (bz 3 0) 1 , dy (bz 2 0) 0)
  B4 (suc _) = nothing
  g : PX
  g = xsub (xvar 0) (xvar 0)
  f : PX
  f = xsub (xmul (xvar 0) (xvar 0)) (xcst (dy (bz 2 0) 0))
  zeroIv : Maybe Iv → Bool
  zeroIv nothing = false
  zeroIv (just K) = dle (snd K) (dy (bz 0 0) 0) && dle (dy (bz 0 0) 0) (fst K)
  above : Maybe Iv → Bool
  above nothing = false
  above (just K) = dle (dy (bz 1 0) 4) (fst K)

example-cancel : zeroIv (Reading.afIvE (λ d → d) (λ d → d) B3 g) ≡ true
example-cancel = refl

example-interval-cannot : zeroIv (ZI.Reading.ivE (λ d → d) (λ d → d) B3 g) ≡ false
example-interval-cannot = refl

-- x·x − 2 on [3/2, 2]: the affine reading is above 1/16 (so it excludes 0)
example-2 : above (Reading.afIvE (λ d → d) (λ d → d) B4 f) ≡ true
example-2 = refl
