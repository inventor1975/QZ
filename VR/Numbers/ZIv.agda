-- VR.Numbers.ZIv — the interval reading of a polynomial expression over a box, computed by the kernel. Twin of
-- ../ZTL/lean/ZIv.lean (2026-11-27), module 4a of the Lean-checked check_none. A box gives each variable a dyadic
-- interval (ℕ → Maybe); ivE reads + − × ^ with outward rounding; a product's bounds are the hull of the four corner
-- products. ivE-sound: the value at any point of the box lies in the reading, in every constructive ordered field. The
-- corner bound mul-lower needs signs ≤ does not decide; it is proved inside a proof of ⊥ (ZField.sign-case).
-- The rounding is a PARAMETER with its soundness (rd d ≤ d ≤ ru d) — ZNumBin.rnd-dn / rnd-up are instances; Lean's
-- concrete rdn / rup are one choice of them. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZIv where

open import Prelude.Base
open import Prelude.Nat using (_+_; _^_)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle; zle; zmul; zofNat; ble; and-split)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZPoly using (PX; xvar; xcst; xadd; xsub; xmul; xpow; isZ)
import VR.Numbers.ZPoly as ZP

Iv : Set
Iv = D × D

-- a box: an interval per variable, or none
Box : Set
Box = ℕ → Maybe Iv

dmin dmax : D → D → D
dmin a b = if dle a b then a else b
dmax a b = if dle a b then b else a

ble-swap : (x y : ℕ) → ble x y ≡ false → ble y x ≡ true
ble-swap zero y ()
ble-swap (suc x) zero _ = refl
ble-swap (suc x) (suc y) h = ble-swap x y h

-- a ≤ b refused means b ≤ a: the same comparison, sides swapped
dle-swap : (a b : D) → dle a b ≡ false → dle b a ≡ true
dle-swap a b h = ble-swap (BZ.p (zmul (D.m a) (zofNat (2 ^ D.e b))) + BZ.n (zmul (D.m b) (zofNat (2 ^ D.e a)))) (BZ.p (zmul (D.m b) (zofNat (2 ^ D.e a))) + BZ.n (zmul (D.m a) (zofNat (2 ^ D.e b)))) h

module Reading (rd ru : D → D) where
  -- the hull of four corners, rounded outward (dmin / dmax are below / above each corner by dle-swap)
  hull4 : D → D → D → D → Maybe Iv
  hull4 p1 p2 p3 p4 = just (rd (dmin (dmin p1 p2) (dmin p3 p4)) , ru (dmax (dmax p1 p2) (dmax p3 p4)))

  ivMul ivAdd ivSub : Iv → Iv → Maybe Iv
  ivMul I J = hull4 (dmul (fst I) (fst J)) (dmul (fst I) (snd J)) (dmul (snd I) (fst J)) (dmul (snd I) (snd J))
  ivAdd I J = just (rd (dadd (fst I) (fst J)) , ru (dadd (snd I) (snd J)))
  ivSub I J = just (rd (dadd (fst I) (dneg (snd J))) , ru (dadd (snd I) (dneg (fst J))))

  lift2 : (Iv → Iv → Maybe Iv) → Maybe Iv → Maybe Iv → Maybe Iv
  lift2 f nothing _ = nothing
  lift2 f (just _) nothing = nothing
  lift2 f (just a) (just b) = f a b

  one-I : Iv
  one-I = dy (bz 1 0) 0 , dy (bz 1 0) 0

  ivPow : Iv → ℕ → Maybe Iv
  ivPow I zero = just one-I
  ivPow I (suc k) = lift2 ivMul (just I) (ivPow I k)

  ivEpow : Maybe Iv → ℕ → Maybe Iv
  ivEpow nothing k = nothing
  ivEpow (just I) k = ivPow I k

  -- the kernel's interval reading of an expression over a box
  ivE : Box → PX → Maybe Iv
  ivE B (xvar i) = B i
  ivE B (xcst c) = just (c , c)
  ivE B (xadd a b) = lift2 ivAdd (ivE B a) (ivE B b)
  ivE B (xsub a b) = lift2 ivSub (ivE B a) (ivE B b)
  ivE B (xmul a b) = lift2 ivMul (ivE B a) (ivE B b)
  ivE B (xpow a k) = ivEpow (ivE B a) k

  lift2-some : (f : Iv → Iv → Maybe Iv) (a b : Maybe Iv) (K : Iv) → lift2 f a b ≡ just K →
    Σ Iv (λ x → Σ Iv (λ y → (a ≡ just x) × ((b ≡ just y) × (f x y ≡ just K))))
  lift2-some f nothing b K ()
  lift2-some f (just x) nothing K ()
  lift2-some f (just x) (just y) K h = x , (y , (refl , (refl , h)))

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK; sub-nonneg-of-le) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (L : ZF.CFLaws S half) (rd ru : D → D) where
    open ZF.CFLaws L
    open ZF.Field S half half-spec L using (sign-case)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-mul; dv-neg; dle-sound; le-mul-right)
    open ZP.Sound S half half-spec mul-nonneg using (eval; powS)
    open Reading rd ru

    E : List A → ℕ → A
    E = envOf zer

    -- ── corner bounds of a product, constructively ──
    le-mul-left' : {a b c : A} → le a b → le zer c → le (mul c a) (mul c b)
    le-mul-left' {a} {b} {c} hab hc = le-respects (mul-comm a c) (mul-comm b c) (le-mul-right hab hc)

    le-mul-nonpos : {a b c : A} → le a b → le c zer → le (mul b c) (mul a c)
    le-mul-nonpos {a} {b} {c} hab hc = lin (envOf zer (a ∷ b ∷ c ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 0))) (pneg (atom 2)))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 1) (atom 2)) (pmul (atom 0) (atom 2)) (h3 , tt) refl
      where
      h3 = mul-nonneg (sub-nonneg-of-le hab) (lin (envOf zer (c ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (hc , tt) refl)

    -- m below the four corner products bounds x·y below, for x ∈ [a, b], y ∈ [c, d]
    mul-lower : {x y a b c d m : A} → le a x → le x b → le c y → le y d →
      le m (mul a c) → le m (mul a d) → le m (mul b c) → le m (mul b d) → le m (mul x y)
    mul-lower {x} {y} {a} {b} {c} {d} {m} ha hb hc hd h1 h2 h3 h4 = le-of-not-pos {m} {mul x y} λ H →
      sign-case y (λ y0 → sign-case a (λ a0 → fin H (le-trans h1 (le-trans (le-mul-left' {c} {y} {a} hc a0) (le-mul-right ha y0))))
                                       (λ a0 → fin H (le-trans h2 (le-trans (le-respects (mul-comm d a) (mul-comm y a) (le-mul-nonpos {y} {d} {a} hd a0)) (le-mul-right ha y0)))))
                  (λ y0 → sign-case b (λ b0 → fin H (le-trans h3 (le-trans (le-mul-left' {c} {y} {b} hc b0) (le-mul-nonpos {x} {b} {y} hb y0))))
                                       (λ b0 → fin H (le-trans h4 (le-trans (le-respects (mul-comm d b) (mul-comm y b) (le-mul-nonpos {y} {d} {b} hd b0)) (le-mul-nonpos {x} {b} {y} hb y0)))))
      where
      xy = mul x y
      fin : pos (add m (neg (mul x y))) → le m (mul x y) → ⊥
      fin H hm = pos-not-le H (lin (envOf zer (m ∷ xy ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) pzero (hm , tt) refl)

    -- M above the four corner products bounds x·y above (the lower bound for −x ∈ [−b, −a])
    mul-upper : {x y a b c d M : A} → le a x → le x b → le c y → le y d →
      le (mul a c) M → le (mul a d) M → le (mul b c) M → le (mul b d) M → le (mul x y) M
    mul-upper {x} {y} {a} {b} {c} {d} {M} ha hb hc hd h1 h2 h3 h4 = lin (envOf zer (x ∷ y ∷ M ∷ [])) (((pneg (atom 2)) , (pmul (pneg (atom 0)) (atom 1))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (atom 1)) (atom 2) (l , tt) refl
      where
      l = mul-lower {neg x} {y} {neg b} {neg a} {c} {d} {neg M} (lin (envOf zer (x ∷ b ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (hb , tt) refl) (lin (envOf zer (x ∷ a ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (pneg (atom 1)) (ha , tt) refl) hc hd
        (lin (envOf zer (b ∷ c ∷ M ∷ [])) (((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (pmul (pneg (atom 0)) (atom 1)) (h3 , tt) refl)
        (lin (envOf zer (b ∷ d ∷ M ∷ [])) (((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (pmul (pneg (atom 0)) (atom 1)) (h4 , tt) refl)
        (lin (envOf zer (a ∷ c ∷ M ∷ [])) (((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (pmul (pneg (atom 0)) (atom 1)) (h1 , tt) refl)
        (lin (envOf zer (a ∷ d ∷ M ∷ [])) (((pmul (atom 0) (atom 1)) , (atom 2)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (pmul (pneg (atom 0)) (atom 1)) (h2 , tt) refl)

    -- ── soundness ──
    InBox : Box → (ℕ → A) → Set
    InBox B pt = (i : ℕ) (I : Iv) → B i ≡ just I → le (dv (fst I)) (pt i) × le (pt i) (dv (snd I))

    Mem : A → Iv → Set
    Mem x I = le (dv (fst I)) x × le x (dv (snd I))

    module Rounding (rd-le : (d : D) → le (dv (rd d)) (dv d)) (le-ru : (d : D) → le (dv d) (dv (ru d))) where

      mem-add : {x y : A} {I J K : Iv} → Mem x I → Mem y J → ivAdd I J ≡ just K → Mem (add x y) K
      mem-add {x} {y} {I} {J} hx hy refl =
        let l1 = dv (fst I) ; l2 = dv (fst J) ; u1 = dv (snd I) ; u2 = dv (snd J)
            L = dv (rd (dadd (fst I) (fst J))) ; U = dv (ru (dadd (snd I) (snd J))) in (lin (envOf zer (x ∷ y ∷ l1 ∷ l2 ∷ L ∷ [])) (((atom 4) , (padd (atom 2) (atom 3))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 3) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 4) (padd (atom 0) (atom 1)) (l' , (fst hx) , (fst hy) , tt) refl) , (lin (envOf zer (x ∷ y ∷ u1 ∷ u2 ∷ U ∷ [])) (((padd (atom 2) (atom 3)) , (atom 4)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (atom 1)) (atom 4) (u' , (snd hx) , (snd hy) , tt) refl)
        where
        l' = le-respects (r-refl _) (dv-add (fst I) (fst J)) (rd-le (dadd (fst I) (fst J)))
        u' = le-respects (dv-add (snd I) (snd J)) (r-refl _) (le-ru (dadd (snd I) (snd J)))

      mem-sub : {x y : A} {I J K : Iv} → Mem x I → Mem y J → ivSub I J ≡ just K → Mem (add x (neg y)) K
      mem-sub {x} {y} {I} {J} hx hy refl =
        let l1 = dv (fst I) ; u2 = dv (snd J) ; u1 = dv (snd I) ; l2 = dv (fst J)
            L = dv (rd (dadd (fst I) (dneg (snd J)))) ; U = dv (ru (dadd (snd I) (dneg (fst J)))) in (lin (envOf zer (x ∷ y ∷ l1 ∷ u2 ∷ L ∷ [])) (((atom 4) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 4) (padd (atom 0) (pneg (atom 1))) (l' , (fst hx) , (snd hy) , tt) refl) , (lin (envOf zer (x ∷ y ∷ u1 ∷ l2 ∷ U ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) (u' , (snd hx) , (fst hy) , tt) refl)
        where
        l' = le-respects (r-refl _) (r-trans (dv-add (fst I) (dneg (snd J))) (add-congr (r-refl _) (dv-neg (snd J)))) (rd-le (dadd (fst I) (dneg (snd J))))
        u' = le-respects (r-trans (dv-add (snd I) (dneg (fst J))) (add-congr (r-refl _) (dv-neg (fst J)))) (r-refl _) (le-ru (dadd (snd I) (dneg (fst J))))

      dmin-l : (a b : D) → le (dv (dmin a b)) (dv a)
      dmin-l a b = go (dle a b) refl
        where
        go : (t : Bool) → t ≡ dle a b → le (dv (if t then a else b)) (dv a)
        go true _ = le-refl _
        go false e = dle-sound {b} {a} (dle-swap a b (sym e))
      dmin-r : (a b : D) → le (dv (dmin a b)) (dv b)
      dmin-r a b = go (dle a b) refl
        where
        go : (t : Bool) → t ≡ dle a b → le (dv (if t then a else b)) (dv b)
        go true e = dle-sound {a} {b} (sym e)
        go false _ = le-refl _
      dmax-l : (a b : D) → le (dv a) (dv (dmax a b))
      dmax-l a b = go (dle a b) refl
        where
        go : (t : Bool) → t ≡ dle a b → le (dv a) (dv (if t then b else a))
        go true e = dle-sound {a} {b} (sym e)
        go false _ = le-refl _
      dmax-r : (a b : D) → le (dv b) (dv (dmax a b))
      dmax-r a b = go (dle a b) refl
        where
        go : (t : Bool) → t ≡ dle a b → le (dv b) (dv (if t then b else a))
        go true _ = le-refl _
        go false e = dle-sound {b} {a} (dle-swap a b (sym e))

      mem-mul : {x y : A} {I J K : Iv} → Mem x I → Mem y J → ivMul I J ≡ just K → Mem (mul x y) K
      mem-mul {x} {y} {I} {J} hx hy refl =
        mul-lower {x} {y} {dv a1} {dv a2} {dv b1} {dv b2} {Lv} (fst hx) (snd hx) (fst hy) (snd hy)
          (le-respects (r-refl Lv) (dv-mul a1 b1) (le-trans lo (le-trans (dmin-l (dmin (dmul a1 b1) (dmul a1 b2)) (dmin (dmul a2 b1) (dmul a2 b2))) (dmin-l (dmul a1 b1) (dmul a1 b2)))))
          (le-respects (r-refl Lv) (dv-mul a1 b2) (le-trans lo (le-trans (dmin-l (dmin (dmul a1 b1) (dmul a1 b2)) (dmin (dmul a2 b1) (dmul a2 b2))) (dmin-r (dmul a1 b1) (dmul a1 b2)))))
          (le-respects (r-refl Lv) (dv-mul a2 b1) (le-trans lo (le-trans (dmin-r (dmin (dmul a1 b1) (dmul a1 b2)) (dmin (dmul a2 b1) (dmul a2 b2))) (dmin-l (dmul a2 b1) (dmul a2 b2)))))
          (le-respects (r-refl Lv) (dv-mul a2 b2) (le-trans lo (le-trans (dmin-r (dmin (dmul a1 b1) (dmul a1 b2)) (dmin (dmul a2 b1) (dmul a2 b2))) (dmin-r (dmul a2 b1) (dmul a2 b2))))) ,
        mul-upper {x} {y} {dv a1} {dv a2} {dv b1} {dv b2} {Uv} (fst hx) (snd hx) (fst hy) (snd hy)
          (le-respects (dv-mul a1 b1) (r-refl Uv) (le-trans (le-trans (dmax-l (dmul a1 b1) (dmul a1 b2)) (dmax-l (dmax (dmul a1 b1) (dmul a1 b2)) (dmax (dmul a2 b1) (dmul a2 b2)))) hi))
          (le-respects (dv-mul a1 b2) (r-refl Uv) (le-trans (le-trans (dmax-r (dmul a1 b1) (dmul a1 b2)) (dmax-l (dmax (dmul a1 b1) (dmul a1 b2)) (dmax (dmul a2 b1) (dmul a2 b2)))) hi))
          (le-respects (dv-mul a2 b1) (r-refl Uv) (le-trans (le-trans (dmax-l (dmul a2 b1) (dmul a2 b2)) (dmax-r (dmax (dmul a1 b1) (dmul a1 b2)) (dmax (dmul a2 b1) (dmul a2 b2)))) hi))
          (le-respects (dv-mul a2 b2) (r-refl Uv) (le-trans (le-trans (dmax-r (dmul a2 b1) (dmul a2 b2)) (dmax-r (dmax (dmul a1 b1) (dmul a1 b2)) (dmax (dmul a2 b1) (dmul a2 b2)))) hi))
        where
        a1 = fst I ; a2 = snd I ; b1 = fst J ; b2 = snd J
        mn = dmin (dmin (dmul a1 b1) (dmul a1 b2)) (dmin (dmul a2 b1) (dmul a2 b2))
        mx = dmax (dmax (dmul a1 b1) (dmul a1 b2)) (dmax (dmul a2 b1) (dmul a2 b2))
        Lv = dv (rd mn) ; Uv = dv (ru mx)
        lo = rd-le mn ; hi = le-ru mx

      mem-one : Mem one one-I
      mem-one = le-respects (r-symm e) (r-refl one) (le-refl one) , le-respects (r-refl one) (r-symm e) (le-refl one)
        where
        e : r (dv (dy (bz 1 0) 0)) one
        e = eq-of-normC (E []) (pmul (padd (padd pone pzero) (pneg pzero)) pone) pone refl

      mem-pow : {x : A} {I : Iv} → Mem x I → (k : ℕ) (K : Iv) → ivPow I k ≡ just K → Mem (powS x k) K
      mem-pow hx zero K refl = mem-one
      mem-pow {x} {I} hx (suc k) K h with lift2-some ivMul (just I) (ivPow I k) K h
      ... | a , (b , (refl , (eb , hk))) = mem-mul {x} {powS x k} {I} {b} hx (mem-pow hx k b eb) hk

      -- THE READING ENCLOSES THE VALUE, at every point of the box, in every constructive ordered field
      ivE-sound : {B : Box} {pt : ℕ → A} → InBox B pt → (ex : PX) (K : Iv) → ivE B ex ≡ just K → Mem (eval pt ex) K
      ivE-sound hp (xvar i) K h = hp i K h
      ivE-sound hp (xcst c) K refl = le-refl _ , le-refl _
      ivE-sound {B} {pt} hp (xadd a b) K h with lift2-some ivAdd (ivE B a) (ivE B b) K h
      ... | x , (y , (ex , (ey , hk))) = mem-add {eval pt a} {eval pt b} {x} {y} (ivE-sound hp a x ex) (ivE-sound hp b y ey) hk
      ivE-sound {B} {pt} hp (xsub a b) K h with lift2-some ivSub (ivE B a) (ivE B b) K h
      ... | x , (y , (ex , (ey , hk))) = mem-sub {eval pt a} {eval pt b} {x} {y} (ivE-sound hp a x ex) (ivE-sound hp b y ey) hk
      ivE-sound {B} {pt} hp (xmul a b) K h with lift2-some ivMul (ivE B a) (ivE B b) K h
      ... | x , (y , (ex , (ey , hk))) = mem-mul {eval pt a} {eval pt b} {x} {y} (ivE-sound hp a x ex) (ivE-sound hp b y ey) hk
      ivE-sound {B} {pt} hp (xpow a k) K h = go (ivE B a) refl h
        where
        go : (mI : Maybe Iv) → mI ≡ ivE B a → ivEpow mI k ≡ just K → Mem (eval pt (xpow a k)) K
        go nothing _ ()
        go (just I) eq h' = mem-pow {eval pt a} {I} (ivE-sound hp a I (sym eq)) k K h'

-- the kernel reads x·x − 2 on x ∈ [1, 3/2] (exact rounding): an interval that does not exclude 0
private
  module Ex = Reading (λ d → d) (λ d → d)
  B1 : Box
  B1 zero = just (dy (bz 1 0) 0 , dy (bz 3 0) 1)
  B1 (suc _) = nothing
  B2 : Box
  B2 zero = just (dy (bz 3 0) 1 , dy (bz 2 0) 0)
  B2 (suc _) = nothing
  f : PX
  f = xsub (xmul (xvar 0) (xvar 0)) (xcst (dy (bz 2 0) 0))
  test1 : Maybe Iv → Bool
  test1 nothing = false
  test1 (just K) = dle (fst K) (dy (bz 0 0) 0) && dle (dy (bz 0 0) 0) (snd K)
  test2 : Maybe Iv → Bool
  test2 nothing = false
  test2 (just K) = dle (dy (bz 1 0) 2) (fst K)

example-1 : test1 (Reading.ivE (λ d → d) (λ d → d) B1 f) ≡ true
example-1 = refl

example-2 : test2 (Reading.ivE (λ d → d) (λ d → d) B2 f) ≡ true
example-2 = refl
