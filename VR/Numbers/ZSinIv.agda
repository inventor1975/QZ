-- VR.Numbers.ZSinIv — what sin / cos MEAN over any constructive ordered field, and their interval readings. Twin of
-- ../ZTL/lean/ZSinIv.lean (2026-11-27). The laws (TrigLaws), all up to the field's r: sin 0 = 0, cos 0 = 1; congruent;
-- THE SECOND-ORDER STEP 2·(sin y − sin x − (y − x)·cos x), 2·(cos y − cos x + (y − x)·sin x) ∈ [−(y − x)², (y − x)²];
-- |sin|, |cos| ≤ 1; the double angle; sin² + cos² = 1. The VALUE at a dyadic d (scEnc): at d/2⁴⁰ the second-order step
-- from 0, then forty doublings of the pair (sin, 1 − cos). The READING on I (ivSin, ivCos): about the midpoint,
-- sin x ∈ sin m + [−r, r]·cos m ± r²/2, clamped to [−1, 1]; cos likewise. Rounding is a parameter (as in ZIv).
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZSinIv where

open import Prelude.Base
open import Prelude.Nat using (_+_; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZIv using (Iv; Box; dmin; dmax; dle-swap)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (zeroD; oneD; halfD; mid; rad)
import VR.Numbers.ZAff as ZA

bindM : {X Y : Set} → Maybe X → (X → Maybe Y) → Maybe Y
bindM nothing k = nothing
bindM (just a) k = k a

bind-sound : {X Y Q : Set} {y : Y} (o : Maybe X) (k : X → Maybe Y) → bindM o k ≡ just y →
  ((a : X) → o ≡ just a → k a ≡ just y → Q) → Q
bind-sound nothing k () c
bind-sound (just a) k h c = c a refl h

-- the square of t ∈ I, read with its sign: [0, max(l², h²)] when I straddles 0; exact dyadics
sqLo : Iv → D
sqLo I = if dle zeroD (fst I) then dmul (fst I) (fst I) else (if dle (snd I) zeroD then dmul (snd I) (snd I) else zeroD)

ivSq : Iv → Iv
ivSq I = sqLo I , dmax (dmul (fst I) (fst I)) (dmul (snd I) (snd I))

-- d²/2 and ±d²/2
hq : D → D
hq d = halfD (dmul d d)
Qi : D → Iv
Qi d = dneg (hq d) , hq d

mOneD : D
mOneD = dy (bz 0 1) 0

-- clamped to [−1, 1]
clamp1 : Iv → Iv
clamp1 B = dmax (fst B) mOneD , dmin (snd B) oneD

trK : ℕ
trK = 40

module Reading (rd ru : D → D) where
  open ZI.Reading rd ru using (ivMul; ivAdd; ivSub; one-I)

  -- one doubling of the pair (sin t, 1 − cos t): sin 2t = 2·s·(1 − v), 1 − cos 2t = 2s²
  dbl4 : Iv → Iv → Maybe (Iv × Iv)
  dbl4 S' V' = just (S' , V')
  dbl3 : Iv × Iv → Iv → Maybe (Iv × Iv)
  dbl3 P S' = bindM (ivAdd (ivSq (fst P)) (ivSq (fst P))) (dbl4 S')
  dbl2 : Iv × Iv → Iv → Maybe (Iv × Iv)
  dbl2 P M = bindM (ivAdd M M) (dbl3 P)
  dbl1 : Iv × Iv → Iv → Maybe (Iv × Iv)
  dbl1 P C = bindM (ivMul (fst P) C) (dbl2 P)
  dblT : Iv × Iv → Maybe (Iv × Iv)
  dblT P = bindM (ivSub one-I (snd P)) (dbl1 P)

  enc0 : D → Iv → Maybe (Iv × Iv)
  enc0 d S0 = just (S0 , Qi d)

-- the pair at d after n doublings from d/2ⁿ. OPAQUE: unfolded on a symbolic d, forty doublings build a term whose
-- copies the conversion checker walks as a tree (MEASURED 2026-11-27: > 8G, killed); it unfolds only through
-- encT-zero / encT-suc (refl inside the block), which the proofs and example-sin1 use.
opaque
  encT : (rd ru : D → D) → ℕ → D → Maybe (Iv × Iv)
  encT rd ru zero d = bindM (ZI.Reading.ivAdd rd ru (d , d) (Qi d)) (Reading.enc0 rd ru d)
  encT rd ru (suc n) d = bindM (encT rd ru n (halfD d)) (Reading.dblT rd ru)

  encT-zero : (rd ru : D → D) (d : D) → encT rd ru zero d ≡ bindM (ZI.Reading.ivAdd rd ru (d , d) (Qi d)) (Reading.enc0 rd ru d)
  encT-zero rd ru d = refl

  encT-suc : (rd ru : D → D) (n : ℕ) (d : D) → encT rd ru (suc n) d ≡ bindM (encT rd ru n (halfD d)) (Reading.dblT rd ru)
  encT-suc rd ru n d = refl

module Reading2 (rd ru : D → D) where
  open ZI.Reading rd ru using (ivMul; ivAdd; ivSub; one-I)
  open Reading rd ru

  -- THE VALUES OF sin AND 1 − cos AT A DYADIC, enclosed
  scEnc : D → Maybe (Iv × Iv)
  scEnc d = encT rd ru trK d

  clampJ : Iv → Maybe Iv
  clampJ B = just (clamp1 B)

  -- THE READING OF sin on I
  sin4 : Iv → Iv → Maybe Iv
  sin4 I A' = bindM (ivAdd A' (Qi (rad I))) clampJ
  sin3 : Iv → Iv × Iv → Iv → Maybe Iv
  sin3 I P T = bindM (ivAdd (fst P) T) (sin4 I)
  sin2 : Iv → Iv × Iv → Iv → Maybe Iv
  sin2 I P C = bindM (ivMul (dneg (rad I) , rad I) C) (sin3 I P)
  sin1 : Iv → Iv × Iv → Maybe Iv
  sin1 I P = bindM (ivSub one-I (snd P)) (sin2 I P)
  ivSin : Iv → Maybe Iv
  ivSin I = bindM (scEnc (mid I)) (sin1 I)

  -- THE READING OF cos on I
  cos3 : Iv → Iv → Iv → Maybe Iv
  cos3 I C T = bindM (ivSub C T) (sin4 I)
  cos2 : Iv → Iv × Iv → Iv → Maybe Iv
  cos2 I P C = bindM (ivMul (dneg (rad I) , rad I) (fst P)) (cos3 I C)
  cos1 : Iv → Iv × Iv → Maybe Iv
  cos1 I P = bindM (ivSub one-I (snd P)) (cos2 I P)
  ivCos : Iv → Maybe Iv
  ivCos I = bindM (scEnc (mid I)) (cos1 I)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  -- the second-order remainders and the square of the step
  Rs Rc : (A → A) → (A → A) → A → A → A
  Rs sn cs x y = add (add (sn y) (neg (sn x))) (neg (mul (add y (neg x)) (cs x)))
  Rc sn cs x y = add (add (cs y) (neg (cs x))) (mul (add y (neg x)) (sn x))
  Sq : A → A → A
  Sq x y = mul (add y (neg x)) (add y (neg x))

  -- what sin, cos MEAN here
  record TrigLaws (sn cs : A → A) : Set where
    field
      s0 : r (sn zer) zer
      c0 : r (cs zer) one
      congr-s : {a b : A} → r a b → r (sn a) (sn b)
      congr-c : {a b : A} → r a b → r (cs a) (cs b)
      s2 : (x y : A) → le (neg (Sq x y)) (add (Rs sn cs x y) (Rs sn cs x y)) × le (add (Rs sn cs x y) (Rs sn cs x y)) (Sq x y)
      c2 : (x y : A) → le (neg (Sq x y)) (add (Rc sn cs x y) (Rc sn cs x y)) × le (add (Rc sn cs x y) (Rc sn cs x y)) (Sq x y)
      bs : (x : A) → le (neg one) (sn x) × le (sn x) one
      bc : (x : A) → le (neg one) (cs x) × le (cs x) one
      ds : (x : A) → r (sn (add x x)) (add (mul (sn x) (cs x)) (mul (sn x) (cs x)))
      dc : (x : A) → r (cs (add x x)) (add (mul (cs x) (cs x)) (neg (mul (sn x) (sn x))))
      py : (x : A) → r (add (mul (sn x) (sn x)) (mul (cs x) (cs x))) one

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half) (rd ru : D → D)
               (rd-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rd d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-ru : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (ru d))) where
    open ZF.Field S half half-spec LW using (sq-nonneg)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-mul; dv-neg; dle-sound; le-mul-right; half-nonneg)
    open ZI.Sound S half half-spec mul-nonneg LW rd ru using (Mem; InBox; mul-upper; le-mul-left')
    open ZI.Sound.Rounding S half half-spec mul-nonneg LW rd ru rd-le le-ru using (mem-add; mem-sub; mem-mul; mem-one; dmax-l; dmax-r)
    open ZA.Sound S half half-spec mul-nonneg LW rd ru using (dv-half; dv-zeroD; dv-oneD; near-mid)
    open ZI.Reading rd ru using (ivMul; ivAdd; ivSub; one-I)
    open Reading rd ru
    open Reading2 rd ru

    E : List A → ℕ → A
    E = envOf zer

    mem-congr : {x y : A} {K : Iv} → r x y → Mem y K → Mem x K
    mem-congr e (h1 , h2) = le-respects (r-refl _) (r-symm e) h1 , le-respects (r-symm e) (r-refl _) h2

    le-of-r : {a b : A} → r a b → le a b
    le-of-r {a} e = le-respects (r-refl _) e (le-refl a)
    ge-of-r : {a b : A} → r a b → le b a
    ge-of-r {a} e = le-respects e (r-refl _) (le-refl a)

    -- the square, read with its sign
    sq-lo : {t : A} {I : Iv} → le (dv (fst I)) t → le t (dv (snd I)) → (b1 b2 : Bool) → b1 ≡ dle zeroD (fst I) → b2 ≡ dle (snd I) zeroD →
      le (dv (if b1 then dmul (fst I) (fst I) else (if b2 then dmul (snd I) (snd I) else zeroD))) (mul t t)
    sq-lo {t} {I} h1 h2 true b2 e1 e2 = le-respects (r-symm (dv-mul (fst I) (fst I))) (r-refl _) (le-trans a b)
      where
      z : le zer (dv (fst I))
      z = le-respects dv-zeroD (r-refl _) (dle-sound {zeroD} {fst I} (sym e1))
      a = le-mul-left' h1 z
      b = le-mul-right h1 (le-trans z h1)
    sq-lo {t} {I} h1 h2 false true e1 e2 = le-respects (r-trans e1' (r-symm (dv-mul (snd I) (snd I)))) e2' (le-trans a b)
      where
      u = dv (snd I)
      z : le u zer
      z = le-respects (r-refl _) dv-zeroD (dle-sound {snd I} {zeroD} (sym e2))
      n1 : le (neg u) (neg t)
      n1 = (lin (envOf zer (t ∷ u ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (h2 , tt) refl)
      n0 : le zer (neg u)
      n0 = (lin (envOf zer (u ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (z , tt) refl)
      a = le-mul-left' n1 n0
      b = le-mul-right n1 (le-trans n0 n1)
      e1' : r (mul (neg u) (neg u)) (mul u u)
      e1' = eq-of-normC (E (u ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl
      e2' : r (mul (neg t) (neg t)) (mul t t)
      e2' = eq-of-normC (E (t ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl
    sq-lo {t} {I} h1 h2 false false e1 e2 = le-respects (r-symm dv-zeroD) (r-refl _) (sq-nonneg t)

    mem-sq : {t : A} {I : Iv} → Mem t I → Mem (mul t t) (ivSq I)
    mem-sq {t} {I} (h1 , h2) = sq-lo {t} {I} h1 h2 (dle zeroD (fst I)) (dle (snd I) zeroD) refl refl ,
                               mul-upper {t} {t} {l} {u} {l} {u} {Mx} h1 h2 h1 h2 ml mlh mhl mh
      where
      l = dv (fst I) ; u = dv (snd I)
      Mx = dv (dmax (dmul (fst I) (fst I)) (dmul (snd I) (snd I)))
      ml : le (mul l l) Mx
      ml = le-respects (dv-mul (fst I) (fst I)) (r-refl _) (dmax-l (dmul (fst I) (fst I)) (dmul (snd I) (snd I)))
      mh : le (mul u u) Mx
      mh = le-respects (dv-mul (snd I) (snd I)) (r-refl _) (dmax-r (dmul (fst I) (fst I)) (dmul (snd I) (snd I)))
      sq = sq-nonneg (add l (neg u))
      mlh : le (mul l u) Mx
      mlh = (lin (envOf zer (l ∷ u ∷ Mx ∷ [])) (((pmul (atom 0) (atom 0)) , (atom 2)) ∷ ((pmul (atom 1) (atom 1)) , (atom 2)) ∷ (pzero , (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (pneg (atom 1))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 1 0 (pmul (atom 0) (atom 1)) (atom 2) (ml , mh , sq , tt) refl)
      mhl : le (mul u l) Mx
      mhl = le-respects (mul-comm l u) (r-refl _) mlh

    -- −A ≤ 2R ≤ A gives −A/2 ≤ R ≤ A/2
    half-bound : {R A' : A} → le (neg A') (add R R) → le (add R R) A' → le (neg (mul half A')) R × le R (mul half A')
    half-bound {R} {A'} l u = (lin (envOf zer (R ∷ Aa ∷ h ∷ [])) (((pmul (pneg (atom 1)) (atom 2)) , (pmul (padd (atom 0) (atom 0)) (atom 2))) ∷ ((pmul (padd (atom 0) (atom 0)) (atom 2)) , (atom 0)) ∷ ((atom 0) , (pmul (padd (atom 0) (atom 0)) (atom 2))) ∷ []) (1 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (pmul (atom 2) (atom 1))) (atom 0) (q1 , e1 , e2 , tt) refl) , (lin (envOf zer (R ∷ Aa ∷ h ∷ [])) (((pmul (padd (atom 0) (atom 0)) (atom 2)) , (pmul (atom 1) (atom 2))) ∷ ((pmul (padd (atom 0) (atom 0)) (atom 2)) , (atom 0)) ∷ ((atom 0) , (pmul (padd (atom 0) (atom 0)) (atom 2))) ∷ []) (1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 0) (pmul (atom 2) (atom 1)) (q2 , e1 , e2 , tt) refl)
      where
      h = half ; Aa = A'
      q1 = le-mul-right l half-nonneg
      q2 = le-mul-right u half-nonneg
      e : r (mul (add R R) h) R
      e = r-trans (eq-of-normC (E (R ∷ h ∷ [])) (pmul (padd (atom 0) (atom 0)) (atom 1)) (pmul (padd (atom 1) (atom 1)) (atom 0)) refl)
            (r-trans (mul-congr half-spec (r-refl R)) (one-mul R))
      e1 = le-of-r e
      e2 = ge-of-r e

    dv-hlf : (d : D) → r (add (dv (halfD d)) (dv (halfD d))) (dv d)
    dv-hlf d = r-trans (add-congr (dv-half d) (dv-half d))
      (r-trans (eq-of-normC (E (half ∷ dv d ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 1))) (pmul (padd (atom 0) (atom 0)) (atom 1)) refl)
        (r-trans (mul-congr half-spec (r-refl _)) (one-mul _)))

    dv-hq : (d : D) → r (dv (hq d)) (mul half (mul (dv d) (dv d)))
    dv-hq d = r-trans (dv-half (dmul d d)) (mul-congr (r-refl half) (dv-mul d d))

    -- |x| ≤ hq d puts x in Qi d
    mem-Qi : {x : A} {d : D} → le (neg (mul half (mul (dv d) (dv d)))) x → le x (mul half (mul (dv d) (dv d))) → Mem x (Qi d)
    mem-Qi {x} {d} l u = le-respects (r-trans (neg-congr (r-symm (dv-hq d))) (r-symm (dv-neg (hq d)))) (r-refl x) l ,
                         le-respects (r-refl x) (r-symm (dv-hq d)) u

    sq0 : (t : A) → r (Sq zer t) (mul t t)
    sq0 t = eq-of-normC (E (t ∷ [])) (pmul (padd (atom 0) (pneg pzero)) (padd (atom 0) (pneg pzero))) (pmul (atom 0) (atom 0)) refl

    module Trig {sn cs : A → A} (H : TrigLaws sn cs) where
      open TrigLaws H

      -- the base: sin t − t and cos t − 1 are within t²/2
      base-s : (t : A) → le (neg (mul half (mul t t))) (add (sn t) (neg t)) × le (add (sn t) (neg t)) (mul half (mul t t))
      base-s t = half-bound {add (sn t) (neg t)} {mul t t} (le-respects (neg-congr (sq0 t)) (add-congr e e) (fst (s2 zer t))) (le-respects (add-congr e e) (sq0 t) (snd (s2 zer t)))
        where
        e : r (Rs sn cs zer t) (add (sn t) (neg t))
        e = r-trans (add-congr (add-congr (r-refl (sn t)) (neg-congr s0)) (neg-congr (mul-congr (r-refl _) c0)))
              (eq-of-normC (E (sn t ∷ t ∷ [])) (padd (padd (atom 0) (pneg pzero)) (pneg (pmul (padd (atom 1) (pneg pzero)) pone))) (padd (atom 0) (pneg (atom 1))) refl)

      base-c : (t : A) → le (neg (mul half (mul t t))) (add one (neg (cs t))) × le (add one (neg (cs t))) (mul half (mul t t))
      base-c t = (lin (envOf zer (ct ∷ t ∷ h ∷ [])) (((padd (atom 0) (pneg pone)) , (pmul (atom 2) (pmul (atom 1) (atom 1)))) ∷ []) (1 ∷ []) 0 0 (pneg (pmul (atom 2) (pmul (atom 1) (atom 1)))) (padd pone (pneg (atom 0))) ((snd ab) , tt) refl) , (lin (envOf zer (ct ∷ t ∷ h ∷ [])) (((pneg (pmul (atom 2) (pmul (atom 1) (atom 1)))) , (padd (atom 0) (pneg pone))) ∷ []) (1 ∷ []) 0 0 (padd pone (pneg (atom 0))) (pmul (atom 2) (pmul (atom 1) (atom 1))) ((fst ab) , tt) refl)
        where
        ct = cs t ; h = half
        e : r (Rc sn cs zer t) (add (cs t) (neg one))
        e = r-trans (add-congr (add-congr (r-refl (cs t)) (neg-congr c0)) (mul-congr (r-refl _) s0))
              (eq-of-normC (E (cs t ∷ t ∷ [])) (padd (padd (atom 0) (pneg pone)) (pmul (padd (atom 1) (pneg pzero)) pzero)) (padd (atom 0) (pneg pone)) refl)
        ab = half-bound {add (cs t) (neg one)} {mul t t} (le-respects (neg-congr (sq0 t)) (add-congr e e) (fst (c2 zer t))) (le-respects (add-congr e e) (sq0 t) (snd (c2 zer t)))

      -- the pair's meaning at t
      PairAt : A → Iv × Iv → Set
      PairAt t P = Mem (sn t) (fst P) × Mem (add one (neg (cs t))) (snd P)

      dbl-mem : {t : A} {P P' : Iv × Iv} → PairAt t P → dblT P ≡ just P' → PairAt (add t t) P'
      dbl-mem {t} {P} {P'} hP h =
        bind-sound (ivSub one-I (snd P)) (dbl1 P) h λ C hC h1 →
        bind-sound (ivMul (fst P) C) (dbl2 P) h1 λ M hM h2 →
        bind-sound (ivAdd M M) (dbl3 P) h2 λ S' hS h3 →
        bind-sound (ivAdd (ivSq (fst P)) (ivSq (fst P))) (dbl4 S') h3 λ V' hV h4 →
        subst (PairAt (add t t)) (just-inj h4) (core C M S' V' hC hM hS hV)
        where
        st = sn t ; ct = cs t
        core : (C M S' V' : Iv) → ivSub one-I (snd P) ≡ just C → ivMul (fst P) C ≡ just M → ivAdd M M ≡ just S' →
          ivAdd (ivSq (fst P)) (ivSq (fst P)) ≡ just V' → PairAt (add t t) (S' , V')
        core C M S' V' hC hM hS hV = mem-congr {sn (add t t)} {add (mul st ct) (mul st ct)} {S'} (ds t) ms ,
                                     mem-congr {add one (neg (cs (add t t)))} {add (mul st st) (mul st st)} {V'} eV mv
          where
          mc : Mem ct C
          mc = mem-congr {ct} {add one (neg (add one (neg ct)))} {C} (eq-of-normC (E (ct ∷ [])) (atom 0) (padd pone (pneg (padd pone (pneg (atom 0))))) refl)
                 (mem-sub {one} {add one (neg ct)} {one-I} {snd P} {C} mem-one (snd hP) hC)
          mm = mem-mul {st} {ct} {fst P} {C} {M} (fst hP) mc hM
          ms = mem-add {mul st ct} {mul st ct} {M} {M} {S'} mm mm hS
          mq = mem-sq {st} {fst P} (fst hP)
          mv = mem-add {mul st st} {mul st st} {ivSq (fst P)} {ivSq (fst P)} {V'} mq mq hV
          eV : r (add one (neg (cs (add t t)))) (add (mul st st) (mul st st))
          eV = r-trans (add-congr (r-refl one) (neg-congr (dc t))) (r-trans (add-congr (r-symm (py t)) (r-refl _))
                 (eq-of-normC (E (st ∷ ct ∷ [])) (padd (padd (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1))) (pneg (padd (pmul (atom 1) (atom 1)) (pneg (pmul (atom 0) (atom 0))))))
                   (padd (pmul (atom 0) (atom 0)) (pmul (atom 0) (atom 0))) refl))

      encT-mem : (n : ℕ) (d : D) (P : Iv × Iv) → encT rd ru n d ≡ just P → PairAt (dv d) P
      encT-mem zero d P h = bind-sound (ivAdd (d , d) (Qi d)) (enc0 d) (trans (sym (encT-zero rd ru d)) h) λ S0 hA h1 →
        subst (PairAt (dv d)) (just-inj h1)
          (mem-congr {sn x} {add x (add (sn x) (neg x))} {S0} (eq-of-normC (E (x ∷ sn x ∷ [])) (atom 1) (padd (atom 0) (padd (atom 1) (pneg (atom 0)))) refl)
             (mem-add {x} {add (sn x) (neg x)} {d , d} {Qi d} {S0} (le-refl x , le-refl x) (mem-Qi {add (sn x) (neg x)} {d} (fst bs') (snd bs')) hA) ,
           mem-Qi {add one (neg (cs x))} {d} (fst bc') (snd bc'))
        where
        x = dv d
        bs' = base-s x
        bc' = base-c x
      encT-mem (suc n) d P h = bind-sound (encT rd ru n (halfD d)) dblT (trans (sym (encT-suc rd ru n d)) h) λ Q hE h1 →
        mem-congr {sn (dv d)} {sn (add hd hd)} {fst P} (congr-s (r-symm e)) (fst (m Q hE h1)) ,
        mem-congr {add one (neg (cs (dv d)))} {add one (neg (cs (add hd hd)))} {snd P} (add-congr (r-refl one) (neg-congr (congr-c (r-symm e)))) (snd (m Q hE h1))
        where
        e = dv-hlf d
        hd = dv (halfD d)
        m : (Q : Iv × Iv) → encT rd ru n (halfD d) ≡ just Q → dblT Q ≡ just P → PairAt (add (dv (halfD d)) (dv (halfD d))) P
        m Q hE h1 = dbl-mem {dv (halfD d)} {Q} {P} (encT-mem n (halfD d) Q hE) h1

      -- THE ENCLOSURE OF sin, 1 − cos AT A DYADIC IS SOUND
      scEnc-mem : {d : D} {P : Iv × Iv} → scEnc d ≡ just P → PairAt (dv d) P
      scEnc-mem {d} {P} h = encT-mem trK d P h

    -- a point of I is within the radius of the midpoint
    near-mid1 : {x : A} {I : Iv} → Mem x I →
      le (neg (dv (rad I))) (add x (neg (dv (mid I)))) × le (add x (neg (dv (mid I)))) (dv (rad I))
    near-mid1 {x} {I} m = near-mid {λ _ → just I} {λ _ → x} hb {0} {I} refl
      where
      hb : InBox (λ _ → just I) (λ _ → x)
      hb i J e = subst (λ K → le (dv (fst K)) x × le x (dv (snd K))) (just-inj e) m

    -- |δ| ≤ ρ gives δ² ≤ ρ²
    sq-le : {dl rh : A} → le (neg rh) dl → le dl rh → le (mul dl dl) (mul rh rh)
    sq-le {dl} {rh} l u = (lin (envOf zer (dl ∷ rh ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 1) (atom 0)))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (atom 0)) (pmul (atom 1) (atom 1)) (p , tt) refl)
      where
      p = mul-nonneg (lin (envOf zer (dl ∷ rh ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) (u , tt) refl) (lin (envOf zer (dl ∷ rh ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (atom 0)) (l , tt) refl)

    -- a remainder bounded by δ²/2, |δ| ≤ r, is in Qi r
    rem-Qi : {R dl : A} {r' : D} → le (neg (mul half (mul dl dl))) R → le R (mul half (mul dl dl)) →
      le (neg (dv r')) dl → le dl (dv r') → Mem R (Qi r')
    rem-Qi {R} {dl} {r'} l u hl hu = mem-Qi {R} {r'} (lin (envOf zer (R ∷ dl ∷ rh ∷ h ∷ [])) (((pneg (pmul (atom 3) (pmul (atom 1) (atom 1)))) , (atom 0)) ∷ ((pmul (atom 3) (pmul (atom 1) (atom 1))) , (pmul (atom 3) (pmul (atom 2) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 3) (pmul (atom 2) (atom 2)))) (atom 0) (l , s , tt) refl) (lin (envOf zer (R ∷ dl ∷ rh ∷ h ∷ [])) (((atom 0) , (pmul (atom 3) (pmul (atom 1) (atom 1)))) ∷ ((pmul (atom 3) (pmul (atom 1) (atom 1))) , (pmul (atom 3) (pmul (atom 2) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (pmul (atom 3) (pmul (atom 2) (atom 2))) (u , s , tt) refl)
      where
      rh = dv r' ; h = half
      s = le-mul-left' (sq-le hl hu) half-nonneg

    mem-rad : {dl : A} {I : Iv} → le (neg (dv (rad I))) dl → le dl (dv (rad I)) → Mem dl (dneg (rad I) , rad I)
    mem-rad {dl} {I} hl hu = le-respects (r-symm (dv-neg (rad I))) (r-refl _) hl , hu

    dmax-le : {a b : D} {x : A} → le (dv a) x → le (dv b) x → le (dv (dmax a b)) x
    dmax-le {a} {b} {x} ha hb = go (dle a b)
      where
      go : (t : Bool) → le (dv (if t then b else a)) x
      go true = hb
      go false = ha

    le-dmin : {a b : D} {x : A} → le x (dv a) → le x (dv b) → le x (dv (dmin a b))
    le-dmin {a} {b} {x} ha hb = go (dle a b)
      where
      go : (t : Bool) → le x (dv (if t then a else b))
      go true = ha
      go false = hb

    dv-mOneD : r (dv mOneD) (neg one)
    dv-mOneD = eq-of-normC (E []) (pmul (padd pzero (pneg (padd pone pzero))) pone) (pneg pone) refl

    mem-clamp : {x : A} {B : Iv} → Mem x B → le (neg one) x × le x one → Mem x (clamp1 B)
    mem-clamp {x} {B} h b = dmax-le {fst B} {mOneD} (fst h) (le-respects (r-symm dv-mOneD) (r-refl _) (fst b)) ,
                            le-dmin {snd B} {oneD} (snd h) (le-respects (r-refl _) (r-symm dv-oneD) (snd b))

    module Read {sn cs : A → A} (H : TrigLaws sn cs) where
      open TrigLaws H
      open Trig H

      -- THE READING OF sin IS SOUND
      mem-sin : {x : A} {I K : Iv} → Mem x I → ivSin I ≡ just K → Mem (sn x) K
      mem-sin {x} {I} {K} hx h =
        bind-sound (scEnc (mid I)) (sin1 I) h λ P hP h1 →
        bind-sound (ivSub one-I (snd P)) (sin2 I P) h1 λ C hC h2 →
        bind-sound (ivMul (dneg (rad I) , rad I) C) (sin3 I P) h2 λ T hT h3 →
        bind-sound (ivAdd (fst P) T) (sin4 I) h3 λ A' hA h4 →
        bind-sound (ivAdd A' (Qi (rad I))) clampJ h4 λ B hB h5 →
        subst (Mem (sn x)) (just-inj h5) (core P C T A' B hP hC hT hA hB)
        where
        m = dv (mid I) ; dl = add x (neg m)
        n12 = near-mid1 {x} {I} hx
        core : (P : Iv × Iv) (C T A' B : Iv) → scEnc (mid I) ≡ just P → ivSub one-I (snd P) ≡ just C →
          ivMul (dneg (rad I) , rad I) C ≡ just T → ivAdd (fst P) T ≡ just A' → ivAdd A' (Qi (rad I)) ≡ just B → Mem (sn x) (clamp1 B)
        core P C T A' B hP hC hT hA hB = mem-clamp {sn x} {B} (mem-congr {sn x} {add (add (sn m) (mul dl (cs m))) (Rs sn cs m x)} {B} eq mb) (bs x)
          where
          pm = scEnc-mem {mid I} {P} hP
          mc : Mem (cs m) C
          mc = mem-congr {cs m} {add one (neg (add one (neg (cs m))))} {C} (eq-of-normC (E (cs m ∷ [])) (atom 0) (padd pone (pneg (padd pone (pneg (atom 0))))) refl)
                 (mem-sub {one} {add one (neg (cs m))} {one-I} {snd P} {C} mem-one (snd pm) hC)
          mt = mem-mul {dl} {cs m} {dneg (rad I) , rad I} {C} {T} (mem-rad {dl} {I} (fst n12) (snd n12)) mc hT
          ma = mem-add {sn m} {mul dl (cs m)} {fst P} {T} {A'} (fst pm) mt hA
          hb = half-bound {Rs sn cs m x} {Sq m x} (fst (s2 m x)) (snd (s2 m x))
          mr = rem-Qi {Rs sn cs m x} {dl} {rad I} (fst hb) (snd hb) (fst n12) (snd n12)
          mb = mem-add {add (sn m) (mul dl (cs m))} {Rs sn cs m x} {A'} {Qi (rad I)} {B} ma mr hB
          eq : r (sn x) (add (add (sn m) (mul dl (cs m))) (Rs sn cs m x))
          eq = eq-of-normC (E (sn x ∷ sn m ∷ x ∷ m ∷ cs m ∷ [])) (atom 0)
                 (padd (padd (atom 1) (pmul (padd (atom 2) (pneg (atom 3))) (atom 4)))
                   (padd (padd (atom 0) (pneg (atom 1))) (pneg (pmul (padd (atom 2) (pneg (atom 3))) (atom 4))))) refl

      -- THE READING OF cos IS SOUND
      mem-cos : {x : A} {I K : Iv} → Mem x I → ivCos I ≡ just K → Mem (cs x) K
      mem-cos {x} {I} {K} hx h =
        bind-sound (scEnc (mid I)) (cos1 I) h λ P hP h1 →
        bind-sound (ivSub one-I (snd P)) (cos2 I P) h1 λ C hC h2 →
        bind-sound (ivMul (dneg (rad I) , rad I) (fst P)) (cos3 I C) h2 λ T hT h3 →
        bind-sound (ivSub C T) (sin4 I) h3 λ A' hA h4 →
        bind-sound (ivAdd A' (Qi (rad I))) clampJ h4 λ B hB h5 →
        subst (Mem (cs x)) (just-inj h5) (core P C T A' B hP hC hT hA hB)
        where
        m = dv (mid I) ; dl = add x (neg m)
        n12 = near-mid1 {x} {I} hx
        core : (P : Iv × Iv) (C T A' B : Iv) → scEnc (mid I) ≡ just P → ivSub one-I (snd P) ≡ just C →
          ivMul (dneg (rad I) , rad I) (fst P) ≡ just T → ivSub C T ≡ just A' → ivAdd A' (Qi (rad I)) ≡ just B → Mem (cs x) (clamp1 B)
        core P C T A' B hP hC hT hA hB = mem-clamp {cs x} {B} (mem-congr {cs x} {add (add (cs m) (neg (mul dl (sn m)))) (Rc sn cs m x)} {B} eq mb) (bc x)
          where
          pm = scEnc-mem {mid I} {P} hP
          mc : Mem (cs m) C
          mc = mem-congr {cs m} {add one (neg (add one (neg (cs m))))} {C} (eq-of-normC (E (cs m ∷ [])) (atom 0) (padd pone (pneg (padd pone (pneg (atom 0))))) refl)
                 (mem-sub {one} {add one (neg (cs m))} {one-I} {snd P} {C} mem-one (snd pm) hC)
          mt = mem-mul {dl} {sn m} {dneg (rad I) , rad I} {fst P} {T} (mem-rad {dl} {I} (fst n12) (snd n12)) (fst pm) hT
          ma = mem-sub {cs m} {mul dl (sn m)} {C} {T} {A'} mc mt hA
          hb = half-bound {Rc sn cs m x} {Sq m x} (fst (c2 m x)) (snd (c2 m x))
          mr = rem-Qi {Rc sn cs m x} {dl} {rad I} (fst hb) (snd hb) (fst n12) (snd n12)
          mb = mem-add {add (cs m) (neg (mul dl (sn m)))} {Rc sn cs m x} {A'} {Qi (rad I)} {B} ma mr hB
          eq : r (cs x) (add (add (cs m) (neg (mul dl (sn m)))) (Rc sn cs m x))
          eq = eq-of-normC (E (cs x ∷ cs m ∷ x ∷ m ∷ sn m ∷ [])) (atom 0)
                 (padd (padd (atom 1) (pneg (pmul (padd (atom 2) (pneg (atom 3))) (atom 4))))
                   (padd (padd (atom 0) (pneg (atom 1))) (pmul (padd (atom 2) (pneg (atom 3))) (atom 4)))) refl

-- sin 1 after ONE doubling from 1/2 (exact rounding): the kernel reads [1/2, 3/2] ∋ 0.8415. Only one: VR's ℕ is
-- unary (no BUILTIN NATURAL), and exact dyadics double their exponent per doubling — four doublings already compare
-- numbers near 2¹⁴⁴. The forty-doubling COMPUTATION stays Lean's; here its SOUNDNESS is proved for every n.
private
  located : Maybe (Iv × Iv) → Bool
  located nothing = false
  located (just P) = dle (dy (bz 1 0) 1) (fst (fst P)) && dle (snd (fst P)) (dy (bz 3 0) 1)

example-sin1 : located (encT (λ d → d) (λ d → d) 1 (dy (bz 1 0) 0)) ≡ true
example-sin1 = trans (cong located (encT-suc (λ d → d) (λ d → d) 0 (dy (bz 1 0) 0)))
  (trans (cong (λ o → located (bindM o (Reading.dblT (λ d → d) (λ d → d)))) (encT-zero (λ d → d) (λ d → d) (dy (bz 1 0) 1))) refl)
