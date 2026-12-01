-- VR.Numbers.ZXEAff — the AFFINE reading of expressions with division. Twin of the second part of
-- ../ZTL/lean/ZXE.lean (2026-11-27; the first part is VR.Numbers.ZXE). The polynomial nodes stay affine (ZAff); a
-- quotient, exp, ln, sin, cos, min is read through the interval of its arguments' forms and turned back into a
-- constant form (midpoint ± radius, toForm); atan is not read affinely (none, as in Lean). afX-sound: the form
-- encloses EVERY value, division included, in every constructive ordered field. --safe --without-K, no postulates.
-- Written with AI.
module VR.Numbers.ZXEAff where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (D)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
import VR.Numbers.ZPoly as ZP
open import VR.Numbers.ZIv using (Iv; Box)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (AF; af; mid; rad; varH; afCst; afAdd; afSub; afMul; bind2; bind2-sound)
import VR.Numbers.ZAff as ZA
import VR.Numbers.ZExpIv as ZE
open import VR.Numbers.ZSinIv using (bindM; bind-sound)
import VR.Numbers.ZSinIv as ZS
open import VR.Numbers.ZMinIv using (ivMin)
import VR.Numbers.ZMinIv as ZM
open import VR.Numbers.ZXE using (XE; Xvar; Xcst; Xadd; Xsub; Xmul; Xpow; Xdiv; Xexp; Xln; Xatan; Xsin; Xcos; Xmin)
import VR.Numbers.ZXE as ZX

-- a constant form: midpoint ± radius
toForm : Iv → AF
toForm K = af (mid K) [] (rad K)

mapF : Maybe Iv → Maybe AF
mapF nothing = nothing
mapF (just K) = just (toForm K)

addK subK : AF → AF → Maybe AF
addK a b = just (afAdd a b)
subK a b = just (afSub a b)

module Reading (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D) where
  open ZA.Reading rd ru using (afRnd; mapR; afIv; afPow)
  open ZX.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (ivDiv)
  open ZE.Reading ordN divL divU g1 g2 rA rB lnG using (ivExp; ivLn)
  open ZS.Reading2 rd ru using (ivSin; ivCos)

  dv2 : Iv → Iv → Maybe AF
  dv2 I J = mapF (ivDiv I J)
  dv1 : Box → AF → Iv → Maybe AF
  dv1 B F I = bindM (afIv B F) (dv2 I)
  afDiv : Box → AF → AF → Maybe AF
  afDiv B A F = bindM (afIv B A) (dv1 B F)

  -- a unary function read through the interval of the argument's form
  viaIv2 : (Iv → Maybe Iv) → Iv → Maybe AF
  viaIv2 f I = mapF (f I)
  viaIv : (Iv → Maybe Iv) → Box → AF → Maybe AF
  viaIv f B F = bindM (afIv B F) (viaIv2 f)

  powA : Box → ℕ → AF → Maybe AF
  powA B n F = afPow B F n

  mn4 : Iv → Iv → Maybe AF
  mn4 I J = just (toForm (ivMin I J))
  mn3 : Box → AF → Iv → Maybe AF
  mn3 B G I = bindM (afIv B G) (mn4 I)
  mn2 : Box → AF → AF → Maybe AF
  mn2 B F G = bindM (afIv B F) (mn3 B G)
  mnB : Box → Maybe AF → AF → Maybe AF
  mnB B mG F = bindM mG (mn2 B F)

  -- the affine reading with division
  afX : Box → XE → Maybe AF
  afX B (Xvar i) = varH i (B i)
  afX B (Xcst c) = just (afCst c)
  afX B (Xadd p q) = bind2 addK (afX B p) (afX B q)
  afX B (Xsub p q) = bind2 subK (afX B p) (afX B q)
  afX B (Xmul p q) = mapR (bind2 (afMul B) (afX B p) (afX B q))
  afX B (Xpow p n) = bindM (afX B p) (powA B n)
  afX B (Xdiv p q) = bind2 (afDiv B) (afX B p) (afX B q)
  afX B (Xexp p) = bindM (afX B p) (viaIv ivExp B)
  afX B (Xln p) = bindM (afX B p) (viaIv ivLn B)
  afX B (Xatan _) = nothing
  afX B (Xsin p) = bindM (afX B p) (viaIv ivSin B)
  afX B (Xcos p) = bindM (afX B p) (viaIv ivCos B)
  afX B (Xmin p q) = bindM (afX B p) (mnB B (afX B q))

  -- the affine reading as an interval
  afIvX : Box → XE → Maybe Iv
  afIvX B e = bindM (afX B e) (afIv B)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half)
               (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D)
               (rd-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rd d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-ru : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (ru d)))
               (rA-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rA d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-rB : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (rB d))) where
    open NB.Read S half half-spec mul-nonneg using (dv)
    open ZP.Sound S half half-spec mul-nonneg using (powS)
    open ZI.Sound S half half-spec mul-nonneg LW rd ru using (Mem; InBox)
    open ZA.Reading rd ru using (afRnd; mapR; afIv; afPow)
    open ZA.Sound S half half-spec mul-nonneg LW rd ru using (Enc; enc-resp; enc-var; enc-cst; enc-add'; enc-sub'; enc-mul)
    open ZA.Sound.Rounding S half half-spec mul-nonneg LW rd ru rd-le le-ru using (mapR-sound; afIv-sound; afPow-sound)
    open ZS.Sound S half half-spec mul-nonneg LW rd ru rd-le le-ru using (mem-congr; near-mid1)
    open ZX.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (ivDiv)
    open ZE.Reading ordN divL divU g1 g2 rA rB lnG using (ivExp; ivLn)
    open ZS.Reading2 rd ru using (ivSin; ivCos)
    open ZX.Sound S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB
      using (Val; vvar; vcst; vadd; vsub; vmul; vpow; vdiv; vexp; vln; vatan; vsin; vcos; vmin; mem-div)
    open Reading rd ru g1 g2 ordN divL divU rA rB lnG

    E : List A → ℕ → A
    E = envOf zer

    enc-congr : {B : Box} {p : ℕ → A} {v w : A} {F : AF} → r v w → Enc B p w F → Enc B p v F
    enc-congr {B} {p} {v} {w} {F} e h = enc-resp {B} {p} {w} {v} {F} (r-symm e) h

    -- a value in an interval is within its radius of its midpoint: a constant form
    enc-of-mem : {B : Box} {p : ℕ → A} {v : A} {K : Iv} → Mem v K → Enc B p v (toForm K)
    enc-of-mem {B} {p} {v} {K} hv =
      le-respects (r-refl _) (add-congr (r-refl v) (neg-congr e0)) (fst n) ,
      le-respects (add-congr (r-refl v) (neg-congr e0)) (r-refl _) (snd n)
      where
      n = near-mid1 {v} {K} hv
      e0 : r (dv (mid K)) (add (dv (mid K)) zer)
      e0 = eq-of-normC (E (dv (mid K) ∷ [])) (atom 0) (padd (atom 0) pzero) refl

    mapF-sound : {B : Box} {p : ℕ → A} {v : A} {F : AF} (o : Maybe Iv) → mapF o ≡ just F →
      ((K : Iv) → o ≡ just K → Mem v K) → Enc B p v F
    mapF-sound nothing () k
    mapF-sound {B} {p} {v} (just K) h k = subst (Enc B p v) (just-inj h) (enc-of-mem {B} {p} {v} {K} (k K refl))

    -- THE AFFINE READING ENCLOSES EVERY VALUE, division included, in every constructive ordered field
    afX-sound : {ex atn sn cs : A → A} {mn : A → A → A} {B : Box} {p : ℕ → A} → InBox B p →
      {e : XE} {v : A} → Val ex atn sn cs mn p e v → (F : AF) → afX B e ≡ just F → Enc B p v F
    afX-sound {B = B} {p} hp {Xvar i} {v} (vvar e) F h = go (B i) refl h
      where
      go : (mI : Maybe Iv) → mI ≡ B i → varH i mI ≡ just F → Enc B p v F
      go nothing eI ()
      go (just I) eI h' = enc-congr {B} {p} {v} {p i} {F} e (subst (Enc B p (p i)) (just-inj h') (enc-var {B} {p} {i} {I} (sym eI)))
    afX-sound {B = B} {p} hp {Xcst c} {v} (vcst e) F refl = enc-congr {B} {p} {v} {dv c} {afCst c} e (enc-cst {B} {p} c)
    afX-sound {B = B} {p} hp {Xadd a b} {v} (vadd {va = va} {vb} h1 h2 e) F h =
      bind2-sound (afX B a) (afX B b) h λ x y ex ey hk →
      enc-congr {B} {p} {v} {add va vb} {F} e (enc-add' {B} {p} {va} {vb} {x} {y} {F} (afX-sound hp h1 x ex) (afX-sound hp h2 y ey) hk)
    afX-sound {B = B} {p} hp {Xsub a b} {v} (vsub {va = va} {vb} h1 h2 e) F h =
      bind2-sound (afX B a) (afX B b) h λ x y ex ey hk →
      enc-congr {B} {p} {v} {add va (neg vb)} {F} e (enc-sub' {B} {p} {va} {vb} {x} {y} {F} (afX-sound hp h1 x ex) (afX-sound hp h2 y ey) hk)
    afX-sound {B = B} {p} hp {Xmul a b} {v} (vmul {va = va} {vb} h1 h2 e) F h =
      enc-congr {B} {p} {v} {mul va vb} {F} e
        (mapR-sound {B} {p} {mul va vb} {F} (bind2 (afMul B) (afX B a) (afX B b)) h λ M eM →
          bind2-sound (afX B a) (afX B b) eM λ x y ex ey hk →
          enc-mul {B} {p} hp {va} {vb} {x} {y} {M} (afX-sound hp h1 x ex) (afX-sound hp h2 y ey) hk)
    afX-sound {B = B} {p} hp {Xpow a n} {v} (vpow {va = va} .n h1 e) F h =
      bind-sound (afX B a) (powA B n) h λ G ha hk →
      enc-congr {B} {p} {v} {powS va n} {F} e (afPow-sound {B} {p} hp {va} {G} (afX-sound hp h1 G ha) n F hk)
    afX-sound {B = B} {p} hp {Xdiv a b} {v} (vdiv {va = va} {vb} h1 h2 hap e) F h =
      bind2-sound (afX B a) (afX B b) h λ x y ex ey hk →
      bind-sound (afIv B x) (dv1 B y) hk λ I h1' hk2 →
      bind-sound (afIv B y) (dv2 I) hk2 λ J h2' hk3 →
      mapF-sound {B} {p} {v} {F} (ivDiv I J) hk3 λ K hq →
      mem-div {va} {vb} {v} {I} {J} {K} (afIv-sound {B} {p} hp {va} {x} {I} (afX-sound hp h1 x ex) h1')
        (afIv-sound {B} {p} hp {vb} {y} {J} (afX-sound hp h2 y ey) h2') hap e hq
    afX-sound {ex = ex} {B = B} {p} hp {Xexp a} {v} (vexp {va = va} H h1 e) F h =
      bind-sound (afX B a) (viaIv ivExp B) h λ G ha hk →
      bind-sound (afIv B G) (viaIv2 ivExp) hk λ I hI hk2 →
      mapF-sound {B} {p} {v} {F} (ivExp I) hk2 λ K hq →
      mem-congr {v} {ex va} {K} e
        (ZE.Sound.Rounding.mem-exp S half half-spec mul-nonneg LW ordN divL divU g1 g2 rA rB lnG ex H rA-le le-rB {va} {I} {K}
          (afIv-sound {B} {p} hp {va} {G} {I} (afX-sound hp h1 G ha) hI) hq)
    afX-sound {ex = ex} {B = B} {p} hp {Xln a} {v} (vln {va = va} H h1 hpos e) F h =
      bind-sound (afX B a) (viaIv ivLn B) h λ G ha hk →
      bind-sound (afIv B G) (viaIv2 ivLn) hk λ I hI hk2 →
      mapF-sound {B} {p} {v} {F} (ivLn I) hk2 λ K hq →
      ZE.Sound.mem-ln S half half-spec mul-nonneg LW ordN divL divU g1 g2 rA rB lnG ex H {va} {v} {I} {K}
        (afIv-sound {B} {p} hp {va} {G} {I} (afX-sound hp h1 G ha) hI) e hq
    afX-sound hp {Xatan a} (vatan H h1 e) F ()
    afX-sound {sn = sn} {B = B} {p} hp {Xsin a} {v} (vsin {va = va} H h1 e) F h =
      bind-sound (afX B a) (viaIv ivSin B) h λ G ha hk →
      bind-sound (afIv B G) (viaIv2 ivSin) hk λ I hI hk2 →
      mapF-sound {B} {p} {v} {F} (ivSin I) hk2 λ K hq →
      mem-congr {v} {sn va} {K} e
        (ZS.Sound.Read.mem-sin S half half-spec mul-nonneg LW rd ru rd-le le-ru H {va} {I} {K} (afIv-sound {B} {p} hp {va} {G} {I} (afX-sound hp h1 G ha) hI) hq)
    afX-sound {cs = cs} {B = B} {p} hp {Xcos a} {v} (vcos {va = va} H h1 e) F h =
      bind-sound (afX B a) (viaIv ivCos B) h λ G ha hk →
      bind-sound (afIv B G) (viaIv2 ivCos) hk λ I hI hk2 →
      mapF-sound {B} {p} {v} {F} (ivCos I) hk2 λ K hq →
      mem-congr {v} {cs va} {K} e
        (ZS.Sound.Read.mem-cos S half half-spec mul-nonneg LW rd ru rd-le le-ru H {va} {I} {K} (afIv-sound {B} {p} hp {va} {G} {I} (afX-sound hp h1 G ha) hI) hq)
    afX-sound {mn = mn} {B = B} {p} hp {Xmin a b} {v} (vmin {va = va} {vb} H h1 h2 e) F h =
      bind-sound (afX B a) (mnB B (afX B b)) h λ G ha h3 →
      bind-sound (afX B b) (mn2 B G) h3 λ G' hb h4 →
      bind-sound (afIv B G) (mn3 B G') h4 λ I hI h5 →
      bind-sound (afIv B G') (mn4 I) h5 λ J hJ h6 →
      subst (Enc B p v) (just-inj h6)
        (enc-of-mem {B} {p} {v} {ivMin I J} (mem-congr {v} {mn va vb} {ivMin I J} e
          (ZM.Sound.mem-min S half half-spec mul-nonneg LW H {va} {vb} {I} {J}
            (afIv-sound {B} {p} hp {va} {G} {I} (afX-sound hp h1 G ha) hI) (afIv-sound {B} {p} hp {vb} {G'} {J} (afX-sound hp h2 G' hb) hJ))))

    afIvX-sound : {ex atn sn cs : A → A} {mn : A → A → A} {B : Box} {p : ℕ → A} → InBox B p →
      {e : XE} {v : A} → Val ex atn sn cs mn p e v → (K : Iv) → afIvX B e ≡ just K → Mem v K
    afIvX-sound {B = B} {p} hp {e} {v} hv K h = bind-sound (afX B e) (afIv B) h λ F hF hK →
      afIv-sound {B} {p} hp {v} {F} {K} (afX-sound hp hv F hF) hK

-- x / y on x ∈ [1, 2], y ∈ [2, 4] read affinely (exact rounding, reciprocal guesses 1/4, 1/2): within [1/4, 1];
-- x − x on [1, 2] cancels to [0, 0] even through the division reader
private
  open import VR.Numbers.ZNumBin using (BZ; bz; dy; dle)
  d0 d1 d2 d4 qt hf : D
  d0 = dy (bz 0 0) 0
  d1 = dy (bz 1 0) 0
  d2 = dy (bz 2 0) 0
  d4 = dy (bz 4 0) 0
  qt = dy (bz 1 0) 2
  hf = dy (bz 1 0) 1
  B0 : Box
  B0 zero = just (d1 , d2)
  B0 (suc zero) = just (d2 , d4)
  B0 (suc (suc _)) = nothing
  module G = Reading (λ d → d) (λ d → d) (λ _ → qt) (λ _ → hf) (λ _ → 4) (λ _ _ → d1) (λ _ _ → d1) (λ d → d) (λ d → d) (λ d → d)
  within : D → D → Maybe Iv → Bool
  within lo hi nothing = false
  within lo hi (just K) = dle lo (fst K) && dle (snd K) hi

example-div : within qt d1 (G.afIvX B0 (Xdiv (Xvar 0) (Xvar 1))) ≡ true
example-div = refl

example-cancel : within d0 d0 (G.afIvX B0 (Xsub (Xvar 0) (Xvar 0))) ≡ true
example-cancel = refl
