-- VR.Numbers.ZXE — expressions with DIVISION, their values as a RELATION, and their interval reading. Twin of the
-- first part of ../ZTL/lean/ZXE.lean (2026-11-27; the affine reading with division is VR.Numbers.ZXEAff). On VR's
-- continuum the reciprocal is PARTIAL: 1/x exists given a witness that x is apart from 0, and no total function can
-- stand for it without classical axioms (it would decide x = 0 ∨ x # 0). So the value of an expression is a RELATION
-- Val p e v — "v is a value of e at p" — and the value of a / b needs b's value apart from 0 and v_b · v = v_a; each
-- transcendental node carries the laws its function obeys (ExpLaws, AtanLaws, TrigLaws, MinLaws). atan is read by
-- 2⁸ trapezoids from 0 (encS — OPAQUE, as ZSinIv.encT: unfolded on a symbolic point it would blow up the conversion
-- checker), and on an interval through the derivative ψ = 1/(1 + t²). ivX-sound: the reading encloses EVERY value,
-- division included, in every constructive ordered field. All untrusted steps (rounding, reciprocal, exp / ln
-- candidates) are parameters, as in ZIv … ZExpIv. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZXE where

open import Prelude.Base
open import Prelude.Nat using (_+_; _^_; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle; and-split)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZPoly using (PX; xvar; xcst; xadd; xsub; xmul; xpow)
import VR.Numbers.ZPoly as ZP
open import VR.Numbers.ZIv using (Iv; Box; dle-swap)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (zeroD; halfD; dabs)
import VR.Numbers.ZAff as ZA
import VR.Numbers.ZDivIv as ZD
import VR.Numbers.ZExpLaw as ZL
import VR.Numbers.ZExpIv as ZE
open import VR.Numbers.ZSinIv using (bindM; bind-sound; ivSq)
import VR.Numbers.ZSinIv as ZS
open import VR.Numbers.ZMinIv using (ivMin)
import VR.Numbers.ZMinIv as ZM

data XE : Set where
  Xvar : ℕ → XE
  Xcst : D → XE
  Xadd Xsub Xmul : XE → XE → XE
  Xpow : XE → ℕ → XE
  Xdiv : XE → XE → XE
  Xexp Xln Xatan Xsin Xcos : XE → XE
  Xmin : XE → XE → XE

-- a polynomial expression as an XE
ofPE : PX → XE
ofPE (xvar i) = Xvar i
ofPE (xcst c) = Xcst c
ofPE (xadd a b) = Xadd (ofPE a) (ofPE b)
ofPE (xsub a b) = Xsub (ofPE a) (ofPE b)
ofPE (xmul a b) = Xmul (ofPE a) (ofPE b)
ofPE (xpow a n) = Xpow (ofPE a) n

-- an XE without division or transcendental nodes, as a polynomial
tpAdd2 tpSub2 tpMul2 : PX → PX → Maybe PX
tpAdd2 x y = just (xadd x y)
tpSub2 x y = just (xsub x y)
tpMul2 x y = just (xmul x y)
tpPow : ℕ → PX → Maybe PX
tpPow n x = just (xpow x n)

toPE : XE → Maybe PX
toPE (Xvar i) = just (xvar i)
toPE (Xcst c) = just (xcst c)
toPE (Xadd a b) = bindM (toPE a) (λ x → bindM (toPE b) (tpAdd2 x))
toPE (Xsub a b) = bindM (toPE a) (λ x → bindM (toPE b) (tpSub2 x))
toPE (Xmul a b) = bindM (toPE a) (λ x → bindM (toPE b) (tpMul2 x))
toPE (Xpow a n) = bindM (toPE a) (tpPow n)
toPE (Xdiv _ _) = nothing
toPE (Xexp _) = nothing
toPE (Xln _) = nothing
toPE (Xatan _) = nothing
toPE (Xsin _) = nothing
toPE (Xcos _) = nothing
toPE (Xmin _ _) = nothing

-- the grid d·i/2ᵏ and |h|³/4
gridA : D → ℕ → ℕ → D
gridA d k i = dmul d (dy (bz i 0) k)

qcube : D → D
qcube h = halfD (halfD (dabs (dmul h (dmul h h))))

hgap : D → ℕ → ℕ → D
hgap d k i = dadd (gridA d k (suc i)) (dneg (gridA d k i))

module RA (rd ru g1 g2 : D → D) where
  open ZI.Reading rd ru using (ivAdd; ivMul; one-I)
  open ZD.Reading g1 g2 using (ivInvPos)

  -- the reading of ψ(t) = 1/(1 + t²) for t ∈ I
  psiI : Iv → Maybe Iv
  psiI I = bindM (ivAdd one-I (ivSq I)) ivInvPos

  -- one segment by THE TRAPEZOID: atan(aᵢ₊₁) − atan(aᵢ) ∈ (h/2)·(ψ(aᵢ) + ψ(aᵢ₊₁)) ± |h|³/4
  seg4 : D → ℕ → ℕ → Iv → Maybe Iv
  seg4 d k i M = ivAdd M (dneg (qcube (hgap d k i)) , qcube (hgap d k i))
  seg3 : D → ℕ → ℕ → Iv → Maybe Iv
  seg3 d k i Wab = bindM (ivMul (halfD (hgap d k i) , halfD (hgap d k i)) Wab) (seg4 d k i)
  seg2 : D → ℕ → ℕ → Iv → Iv → Maybe Iv
  seg2 d k i Wa Wb = bindM (ivAdd Wa Wb) (seg3 d k i)
  seg1 : D → ℕ → ℕ → Iv → Maybe Iv
  seg1 d k i Wa = bindM (psiI (gridA d k (suc i) , gridA d k (suc i))) (seg2 d k i Wa)
  segC : D → ℕ → ℕ → Maybe Iv
  segC d k i = bindM (psiI (gridA d k i , gridA d k i)) (seg1 d k i)

  enc1 : D → ℕ → ℕ → Iv → Maybe Iv
  enc1 d k i E = bindM (segC d k i) (ivAdd E)

-- the trapezoid sum from 0 to the i-th grid point. OPAQUE (2⁸ nested steps on a symbolic point would blow up the
-- conversion checker, as ZSinIv.encT did, MEASURED there); it unfolds through encS-zero / encS-suc
opaque
  encS : (rd ru g1 g2 : D → D) → D → ℕ → ℕ → Maybe Iv
  encS rd ru g1 g2 d k zero = just (zeroD , zeroD)
  encS rd ru g1 g2 d k (suc i) = bindM (encS rd ru g1 g2 d k i) (RA.enc1 rd ru g1 g2 d k i)

  encS-zero : (rd ru g1 g2 : D → D) (d : D) (k : ℕ) → encS rd ru g1 g2 d k zero ≡ just (zeroD , zeroD)
  encS-zero rd ru g1 g2 d k = refl

  encS-suc : (rd ru g1 g2 : D → D) (d : D) (k i : ℕ) → encS rd ru g1 g2 d k (suc i) ≡ bindM (encS rd ru g1 g2 d k i) (RA.enc1 rd ru g1 g2 d k i)
  encS-suc rd ru g1 g2 d k i = refl

-- 2⁸ trapezoids (Lean's MEASURED choice: atan 1 within 8e−6)
atK : ℕ
atK = 8

module Reading (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D) where
  open ZI.Reading rd ru using (ivAdd; ivSub; ivMul; ivPow; lift2; one-I)
  open ZD.Reading g1 g2 using (ivInv)
  open ZE.Reading ordN divL divU g1 g2 rA rB lnG using (ivExp; ivLn)
  open ZS.Reading2 rd ru using (ivSin; ivCos)
  open RA rd ru g1 g2

  -- THE VALUE OF atan AT A DYADIC, enclosed
  atEnc : D → Maybe Iv
  atEnc d = encS rd ru g1 g2 d atK (2 ^ atK)

  -- THE READING OF atan on I: monotone, so the enclosures of the values at the ends
  atn4 : Iv → Iv → Maybe Iv
  atn4 E1 E2 = just (fst E1 , snd E2)
  atn3 : Iv → Iv → Maybe Iv
  atn3 I E1 = bindM (atEnc (snd I)) (atn4 E1)
  atn1 : Iv → Iv → Maybe Iv
  atn1 I W = bindM (atEnc (fst I)) (atn3 I)
  ivAtan : Iv → Maybe Iv
  ivAtan I = bindM (psiI I) (atn1 I)

  ivDiv : Iv → Iv → Maybe Iv
  ivDiv I J = bindM (ivInv J) (ivMul I)

  powK : ℕ → Iv → Maybe Iv
  powK n I = ivPow I n
  minK : Iv → Iv → Maybe Iv
  minK I J = just (ivMin I J)

  -- the interval reading with division
  ivX : Box → XE → Maybe Iv
  ivX B (Xvar i) = B i
  ivX B (Xcst c) = just (c , c)
  ivX B (Xadd p q) = lift2 ivAdd (ivX B p) (ivX B q)
  ivX B (Xsub p q) = lift2 ivSub (ivX B p) (ivX B q)
  ivX B (Xmul p q) = lift2 ivMul (ivX B p) (ivX B q)
  ivX B (Xpow p n) = bindM (ivX B p) (powK n)
  ivX B (Xdiv p q) = lift2 ivDiv (ivX B p) (ivX B q)
  ivX B (Xexp p) = bindM (ivX B p) ivExp
  ivX B (Xln p) = bindM (ivX B p) ivLn
  ivX B (Xatan p) = bindM (ivX B p) ivAtan
  ivX B (Xsin p) = bindM (ivX B p) ivSin
  ivX B (Xcos p) = bindM (ivX B p) ivCos
  ivX B (Xmin p q) = lift2 minK (ivX B p) (ivX B q)

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half)
               (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D)
               (rd-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rd d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-ru : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (ru d)))
               (rA-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rA d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-rB : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (rB d))) where
    open ZF.CFLaws LW using (pos; pos-mono; inv)
    open ZF.Field S half half-spec LW using (ap; pos-one; sq-nonneg)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-mul; dv-neg; dle-sound; nI; hp; two-hp)
    open ZP.Sound S half half-spec mul-nonneg using (eval; powS; powS-congr)
    open ZI.Reading rd ru using (ivAdd; ivSub; ivMul; ivPow; lift2; lift2-some; one-I)
    open ZI.Sound S half half-spec mul-nonneg LW rd ru using (Mem; InBox; le-mul-left')
    open ZI.Sound.Rounding S half half-spec mul-nonneg LW rd ru rd-le le-ru using (mem-add; mem-sub; mem-mul; mem-one; mem-pow)
    open ZA.Sound S half half-spec mul-nonneg LW rd ru using (dv-half; dv-zeroD; dabs-sound)
    open ZD.Reading g1 g2 using (ivInvPos; ivInv; invChk)
    open ZD.Sound S half half-spec mul-nonneg LW g1 g2 using (mem-inv-pos; mem-inv; quot-val)
    open ZS.Sound S half half-spec mul-nonneg LW rd ru rd-le le-ru using (mem-congr; mem-sq; half-bound; le-of-r; ge-of-r)
    open RA rd ru g1 g2
    open Reading rd ru g1 g2 ordN divL divU rA rB lnG
    open ZE.Reading ordN divL divU g1 g2 rA rB lnG using (ivExp; ivLn)
    open ZS.Reading2 rd ru using (ivSin; ivCos)

    E : List A → ℕ → A
    E = envOf zer

    -- the trapezoid defect 4(atan y − atan x) − 2(y − x)(w_x + w_y) and the cube (y − x)³
    trapR : (A → A) → A → A → A → A → A
    trapR atn x y wx wy = add (mul (add (add one one) (add one one)) (add (atn y) (neg (atn x))))
      (neg (mul (mul (add one one) (add y (neg x))) (add wx wy)))
    cub : A → A → A
    cub x y = mul (mul (add y (neg x)) (add y (neg x))) (add y (neg x))

    -- what atan MEANS here: atan 0 = 0, congruent, its chord over two points of I between the bounds of ψ's reading
    -- on I, and THE TRAPEZOID |4(atan y − atan x) − 2h(ψ(x) + ψ(y))| ≤ h³ for x ≤ y
    record AtanLaws (atn : A → A) : Set where
      field
        at0 : r (atn zer) zer
        congr : {a b : A} → r a b → r (atn a) (atn b)
        chord : (I W : Iv) → psiI I ≡ just W → (x y : A) → Mem x I → Mem y I → le x y →
          le (mul (add y (neg x)) (dv (fst W))) (add (atn y) (neg (atn x))) × le (add (atn y) (neg (atn x))) (mul (add y (neg x)) (dv (snd W)))
        trap : (x y wx wy : A) → le x y → r (mul (add one (mul x x)) wx) one → r (mul (add one (mul y y)) wy) one →
          le (neg (cub x y)) (trapR atn x y wx wy) × le (trapR atn x y wx wy) (cub x y)

    -- THE VALUE RELATION: v is a value of e at p
    data Val (ex atn sn cs : A → A) (mn : A → A → A) (p : ℕ → A) : XE → A → Set where
      vvar : {i : ℕ} {v : A} → r v (p i) → Val ex atn sn cs mn p (Xvar i) v
      vcst : {c : D} {v : A} → r v (dv c) → Val ex atn sn cs mn p (Xcst c) v
      vadd : {a b : XE} {va vb v : A} → Val ex atn sn cs mn p a va → Val ex atn sn cs mn p b vb → r v (add va vb) → Val ex atn sn cs mn p (Xadd a b) v
      vsub : {a b : XE} {va vb v : A} → Val ex atn sn cs mn p a va → Val ex atn sn cs mn p b vb → r v (add va (neg vb)) → Val ex atn sn cs mn p (Xsub a b) v
      vmul : {a b : XE} {va vb v : A} → Val ex atn sn cs mn p a va → Val ex atn sn cs mn p b vb → r v (mul va vb) → Val ex atn sn cs mn p (Xmul a b) v
      vpow : {a : XE} {va v : A} (n : ℕ) → Val ex atn sn cs mn p a va → r v (powS va n) → Val ex atn sn cs mn p (Xpow a n) v
      vdiv : {a b : XE} {va vb v : A} → Val ex atn sn cs mn p a va → Val ex atn sn cs mn p b vb → ap vb → r (mul vb v) va → Val ex atn sn cs mn p (Xdiv a b) v
      vexp : {a : XE} {va v : A} → ZL.Law.ExpLaws S half half-spec mul-nonneg LW ex → Val ex atn sn cs mn p a va → r v (ex va) → Val ex atn sn cs mn p (Xexp a) v
      vln : {a : XE} {va v : A} → ZL.Law.ExpLaws S half half-spec mul-nonneg LW ex → Val ex atn sn cs mn p a va → pos va → r (ex v) va → Val ex atn sn cs mn p (Xln a) v
      vatan : {a : XE} {va v : A} → AtanLaws atn → Val ex atn sn cs mn p a va → r v (atn va) → Val ex atn sn cs mn p (Xatan a) v
      vsin : {a : XE} {va v : A} → ZS.TrigLaws S half sn cs → Val ex atn sn cs mn p a va → r v (sn va) → Val ex atn sn cs mn p (Xsin a) v
      vcos : {a : XE} {va v : A} → ZS.TrigLaws S half sn cs → Val ex atn sn cs mn p a va → r v (cs va) → Val ex atn sn cs mn p (Xcos a) v
      vmin : {a b : XE} {va vb v : A} → ZM.MinLaws S half mn → Val ex atn sn cs mn p a va → Val ex atn sn cs mn p b vb → r v (mn va vb) →
        Val ex atn sn cs mn p (Xmin a b) v

    module V (ex atn sn cs : A → A) (mn : A → A → A) (p : ℕ → A) where

      val-ofPE : (e : PX) → Val ex atn sn cs mn p (ofPE e) (eval p e)
      val-ofPE (xvar i) = vvar (r-refl _)
      val-ofPE (xcst c) = vcst (r-refl _)
      val-ofPE (xadd a b) = vadd (val-ofPE a) (val-ofPE b) (r-refl _)
      val-ofPE (xsub a b) = vsub (val-ofPE a) (val-ofPE b) (r-refl _)
      val-ofPE (xmul a b) = vmul (val-ofPE a) (val-ofPE b) (r-refl _)
      val-ofPE (xpow a n) = vpow n (val-ofPE a) (r-refl _)

      -- on a polynomial, the relation is the function
      val-toPE : {e : XE} {q : PX} {v : A} → toPE e ≡ just q → Val ex atn sn cs mn p e v → r v (eval p q)
      val-toPE {Xvar i} {q} {v} h (vvar e) = subst (λ q' → r v (eval p q')) (just-inj h) e
      val-toPE {Xcst c} {q} {v} h (vcst e) = subst (λ q' → r v (eval p q')) (just-inj h) e
      val-toPE {Xadd a b} {q} {v} h (vadd {va = va} {vb} h1 h2 e) =
        bind-sound (toPE a) (λ x → bindM (toPE b) (tpAdd2 x)) h λ x ha h' →
        bind-sound (toPE b) (tpAdd2 x) h' λ y hb h'' →
        subst (λ q' → r v (eval p q')) (just-inj h'') (r-trans e (add-congr (val-toPE {a} {x} {va} ha h1) (val-toPE {b} {y} {vb} hb h2)))
      val-toPE {Xsub a b} {q} {v} h (vsub {va = va} {vb} h1 h2 e) =
        bind-sound (toPE a) (λ x → bindM (toPE b) (tpSub2 x)) h λ x ha h' →
        bind-sound (toPE b) (tpSub2 x) h' λ y hb h'' →
        subst (λ q' → r v (eval p q')) (just-inj h'') (r-trans e (add-congr (val-toPE {a} {x} {va} ha h1) (neg-congr (val-toPE {b} {y} {vb} hb h2))))
      val-toPE {Xmul a b} {q} {v} h (vmul {va = va} {vb} h1 h2 e) =
        bind-sound (toPE a) (λ x → bindM (toPE b) (tpMul2 x)) h λ x ha h' →
        bind-sound (toPE b) (tpMul2 x) h' λ y hb h'' →
        subst (λ q' → r v (eval p q')) (just-inj h'') (r-trans e (mul-congr (val-toPE {a} {x} {va} ha h1) (val-toPE {b} {y} {vb} hb h2)))
      val-toPE {Xpow a n} {q} {v} h (vpow {va = va} .n h1 e) =
        bind-sound (toPE a) (tpPow n) h λ x ha h' →
        subst (λ q' → r v (eval p q')) (just-inj h') (r-trans e (powS-congr (val-toPE {a} {x} {va} ha h1) n))
      val-toPE {Xdiv _ _} () _
      val-toPE {Xexp _} () _
      val-toPE {Xln _} () _
      val-toPE {Xatan _} () _
      val-toPE {Xsin _} () _
      val-toPE {Xcos _} () _
      val-toPE {Xmin _ _} () _

    -- ── the reading of atan: ψ on an interval, and the values at dyadic points by trapezoids from 0 ──
    -- THE READING OF ψ: for t ∈ I, 1/(1 + t²) is in psiI I
    psi-mem : {t w : A} {I W : Iv} → Mem t I → psiI I ≡ just W → r (mul (add one (mul t t)) w) one → Mem w W
    psi-mem {t} {w} {I} {W} m hW hw = bind-sound (ivAdd one-I (ivSq I)) ivInvPos hW λ J hJ h' →
      mem-inv-pos {add one (mul t t)} {w} {J} {W} (mem-add {one} {mul t t} {one-I} {ivSq I} {J} mem-one (mem-sq {t} {I} m) hJ) h' hw

    psi-lo-nonneg : {I W : Iv} → psiI I ≡ just W → le zer (dv (fst W))
    psi-lo-nonneg {I} {W} hW = bind-sound (ivAdd one-I (ivSq I)) ivInvPos hW λ J hJ h' → go J (invChk J) refl h'
      where
      go : (J : Iv) (b : Bool) → b ≡ invChk J → (if b then just (g1 (snd J) , g2 (fst J)) else nothing) ≡ just W → le zer (dv (fst W))
      go J true e h' = subst (λ W' → le zer (dv (fst W'))) (just-inj h')
        (le-respects dv-zeroD (r-refl _) (dle-sound {zeroD} {g1 (snd J)} (fst (and-split (dle zeroD (g1 (snd J))) _ (snd (and-split (ZD.posX (fst J)) _ (sym e)))))))
      go J false e ()

    -- −A ≤ 4R ≤ A gives −A/4 ≤ R ≤ A/4
    quarter-bound : {R Aa : A} → le (neg Aa) (add (add R R) (add R R)) → le (add (add R R) (add R R)) Aa →
      le (neg (mul half (mul half Aa))) R × le R (mul half (mul half Aa))
    quarter-bound {R} {Aa} l u = half-bound {R} {mul half Aa} (fst ab) (snd ab)
      where ab = half-bound {add R R} {Aa} l u

    -- the reciprocal of 1 + t² exists (it is positive)
    psi-exists : (t : A) → Σ A (λ w → r (mul (add one (mul t t)) w) one)
    psi-exists t = inv (inl (pos-mono pos-one (lin (envOf zer (t ∷ [])) ((pzero , (pmul (atom 0) (atom 0))) ∷ []) (1 ∷ []) 0 0 pone (padd pone (pmul (atom 0) (atom 0))) (sq , tt) refl)))
      where sq = sq-nonneg t

    -- 4·(Δ − (h/2)·w) = 4Δ − 2h·w, through half + half = 1
    Xr : (A → A) → A → A → A → A → A
    Xr atn a b wa wb = add (add (atn b) (neg (atn a))) (neg (mul (mul half (add b (neg a))) (add wa wb)))

    four-half : (atn : A → A) (a b wa wb : A) →
      r (add (add (Xr atn a b wa wb) (Xr atn a b wa wb)) (add (Xr atn a b wa wb) (Xr atn a b wa wb))) (trapR atn a b wa wb)
    four-half atn a b wa wb =
      r-trans (eq-of-normC env
          (padd (padd X X) (padd X X))
          (padd (pmul (padd (padd pone pone) (padd pone pone)) (padd T1 (pneg T0))) (pneg (pmul (pmul (padd pone pone) (padd H0 H0)) (pmul (padd B1 (pneg A0)) (padd W0 W1))))) refl)
        (r-trans (add-congr (r-refl _) (neg-congr (mul-congr (mul-congr (r-refl _) half-spec) (r-refl _))))
          (eq-of-normC env
            (padd (pmul (padd (padd pone pone) (padd pone pone)) (padd T1 (pneg T0))) (pneg (pmul (pmul (padd pone pone) pone) (pmul (padd B1 (pneg A0)) (padd W0 W1)))))
            (padd (pmul (padd (padd pone pone) (padd pone pone)) (padd T1 (pneg T0))) (pneg (pmul (pmul (padd pone pone) (padd B1 (pneg A0))) (padd W0 W1)))) refl))
      where
      env = E (atn b ∷ atn a ∷ half ∷ b ∷ a ∷ wa ∷ wb ∷ [])
      T1 = atom 0 ; T0 = atom 1 ; H0 = atom 2 ; B1 = atom 3 ; A0 = atom 4 ; W0 = atom 5 ; W1 = atom 6
      X = padd (padd T1 (pneg T0)) (pneg (pmul (pmul H0 (padd B1 (pneg A0))) (padd W0 W1)))

    module At {atn : A → A} (H : AtanLaws atn) where
      open AtanLaws H

      -- the trapezoid upward (a ≤ b): the remainder Δ − (h/2)·w within cub/4
      trap-up : {a b wa wb : A} → le a b → r (mul (add one (mul a a)) wa) one → r (mul (add one (mul b b)) wb) one →
        le (neg (mul half (mul half (cub a b)))) (Xr atn a b wa wb) × le (Xr atn a b wa wb) (mul half (mul half (cub a b)))
      trap-up {a} {b} {wa} {wb} hab hwa hwb = quarter-bound {Xr atn a b wa wb} {cub a b}
          (le-respects (r-refl _) (r-symm e) (fst t)) (le-respects (r-symm e) (r-refl _) (snd t))
        where
        t = trap a b wa wb hab hwa hwb
        e = four-half atn a b wa wb

      -- the trapezoid downward (b ≤ a): the same remainder within cub(b, a)/4
      trap-down : {a b wa wb : A} → le b a → r (mul (add one (mul a a)) wa) one → r (mul (add one (mul b b)) wb) one →
        le (neg (mul half (mul half (cub b a)))) (Xr atn a b wa wb) × le (Xr atn a b wa wb) (mul half (mul half (cub b a)))
      trap-down {a} {b} {wa} {wb} hba hwa hwb =
        le-respects (r-refl _) (r-symm rr) (lin (envOf zer (Y ∷ hq ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) (q2 , tt) refl) , le-respects (r-symm rr) (r-refl _) (lin (envOf zer (Y ∷ hq ∷ [])) (((pneg (atom 1)) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (atom 1) (q1 , tt) refl)
        where
        t = trap b a wb wa hba hwb hwa
        e = four-half atn b a wb wa
        q = quarter-bound {Xr atn b a wb wa} {cub b a} (le-respects (r-refl _) (r-symm e) (fst t)) (le-respects (r-symm e) (r-refl _) (snd t))
        q1 = fst q ; q2 = snd q
        Y = Xr atn b a wb wa ; hq = mul half (mul half (cub b a))
        rr : r (Xr atn a b wa wb) (neg Y)
        rr = eq-of-normC (E (atn b ∷ atn a ∷ half ∷ b ∷ a ∷ wa ∷ wb ∷ []))
          (padd (padd (atom 0) (pneg (atom 1))) (pneg (pmul (pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) (padd (atom 5) (atom 6)))))
          (pneg (padd (padd (atom 1) (pneg (atom 0))) (pneg (pmul (pmul (atom 2) (padd (atom 4) (pneg (atom 3)))) (padd (atom 6) (atom 5)))))) refl

      seg-mem : (d : D) (k i : ℕ) {C : Iv} → segC d k i ≡ just C →
        Mem (add (atn (dv (gridA d k (suc i)))) (neg (atn (dv (gridA d k i))))) C
      seg-mem d k i {C} hS =
        bind-sound (psiI (ga , ga)) (seg1 d k i) hS λ Wa hWa h1 →
        bind-sound (psiI (gb , gb)) (seg2 d k i Wa) h1 λ Wb hWb h2 →
        bind-sound (ivAdd Wa Wb) (seg3 d k i) h2 λ Wab hWab h3 →
        bind-sound (ivMul (halfD hg , halfD hg) Wab) (seg4 d k i) h3 λ M hM h4 →
        core Wa Wb Wab M hWa hWb hWab hM h4
        where
        ga = gridA d k i ; gb = gridA d k (suc i) ; hg = hgap d k i
        Ga = dv ga ; Gb = dv gb ; h = half
        wa' = psi-exists Ga
        wb' = psi-exists Gb
        wa = fst wa' ; wb = fst wb'
        X3 = dmul hg (dmul hg hg)
        AX = dv (dabs X3)
        Rr = Xr atn Ga Gb wa wb
        eh : r (dv hg) (add Gb (neg Ga))
        eh = r-trans (dv-add gb (dneg ga)) (add-congr (r-refl _) (dv-neg ga))
        eh2 : r (dv (halfD hg)) (mul half (add Gb (neg Ga)))
        eh2 = r-trans (dv-half hg) (mul-congr (r-refl _) eh)
        eX : r (dv X3) (cub Ga Gb)
        eX = r-trans (dv-mul hg (dmul hg hg)) (r-trans (mul-congr (r-refl _) (dv-mul hg hg))
               (r-trans (mul-congr eh (mul-congr eh eh))
                 (eq-of-normC (E (Ga ∷ Gb ∷ [])) (pmul (padd (atom 1) (pneg (atom 0))) (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 1) (pneg (atom 0)))))
                   (pmul (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 1) (pneg (atom 0)))) (padd (atom 1) (pneg (atom 0)))) refl)))
        eq' : r (dv (qcube hg)) (mul half (mul half AX))
        eq' = r-trans (dv-half (halfD (dabs X3))) (mul-congr (r-refl _) (dv-half (dabs X3)))
        ab = dabs-sound X3
        hh0 = NB.Read.half-nonneg S half half-spec mul-nonneg
        cubs : r (neg (cub Ga Gb)) (cub Gb Ga)
        cubs = eq-of-normC (E (Ga ∷ Gb ∷ [])) (pneg (pmul (pmul (padd (atom 1) (pneg (atom 0))) (padd (atom 1) (pneg (atom 0)))) (padd (atom 1) (pneg (atom 0)))))
          (pmul (pmul (padd (atom 0) (pneg (atom 1))) (padd (atom 0) (pneg (atom 1)))) (padd (atom 0) (pneg (atom 1)))) refl
        -- the remainder within ±|h|³/4, whichever way the grid runs
        hR : (b : Bool) → b ≡ dle ga gb → le (neg (mul h (mul h AX))) Rr × le Rr (mul h (mul h AX))
        hR true e = (lin (envOf zer (h ∷ Cu ∷ AX ∷ Rr ∷ [])) (((pneg (pmul (atom 0) (pmul (atom 0) (atom 1)))) , (atom 3)) ∷ ((pmul (atom 0) (pmul (atom 0) (atom 1))) , (pmul (atom 0) (pmul (atom 0) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 0) (pmul (atom 0) (atom 2)))) (atom 3) (r1 , s , tt) refl) , (lin (envOf zer (h ∷ Cu ∷ AX ∷ Rr ∷ [])) (((atom 3) , (pmul (atom 0) (pmul (atom 0) (atom 1)))) ∷ ((pmul (atom 0) (pmul (atom 0) (atom 1))) , (pmul (atom 0) (pmul (atom 0) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 3) (pmul (atom 0) (pmul (atom 0) (atom 2))) (r2 , s , tt) refl)
          where
          Cu = cub Ga Gb
          rs = trap-up {Ga} {Gb} {wa} {wb} (dle-sound {ga} {gb} (sym e)) (snd wa') (snd wb')
          r1 = fst rs ; r2 = snd rs
          c1 : le Cu AX
          c1 = le-respects eX (r-refl _) (snd (snd ab))
          s = le-mul-left' (le-mul-left' c1 hh0) hh0
        hR false e = (lin (envOf zer (h ∷ Cu ∷ AX ∷ Rr ∷ [])) (((pneg (pmul (atom 0) (pmul (atom 0) (atom 1)))) , (atom 3)) ∷ ((pmul (atom 0) (pmul (atom 0) (atom 1))) , (pmul (atom 0) (pmul (atom 0) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pneg (pmul (atom 0) (pmul (atom 0) (atom 2)))) (atom 3) (r1 , s , tt) refl) , (lin (envOf zer (h ∷ Cu ∷ AX ∷ Rr ∷ [])) (((atom 3) , (pmul (atom 0) (pmul (atom 0) (atom 1)))) ∷ ((pmul (atom 0) (pmul (atom 0) (atom 1))) , (pmul (atom 0) (pmul (atom 0) (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 3) (pmul (atom 0) (pmul (atom 0) (atom 2))) (r2 , s , tt) refl)
          where
          Cu = cub Gb Ga
          rs = trap-down {Ga} {Gb} {wa} {wb} (dle-sound {gb} {ga} (dle-swap ga gb (sym e))) (snd wa') (snd wb')
          r1 = fst rs ; r2 = snd rs
          t0 : le (neg AX) (cub Ga Gb)
          t0 = le-respects (r-refl _) eX (fst (snd ab))
          c1 : le Cu AX
          c1 = le-respects cubs (r-refl _) (lin (envOf zer (AX ∷ Cv ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) (t0 , tt) refl)
            where Cv = cub Ga Gb
          s = le-mul-left' (le-mul-left' c1 hh0) hh0
        hR' = hR (dle ga gb) refl
        mR : Mem Rr (dneg (qcube hg) , qcube hg)
        mR = le-respects (r-trans (neg-congr (r-symm eq')) (r-symm (dv-neg (qcube hg)))) (r-refl _) (fst hR') ,
             le-respects (r-refl _) (r-symm eq') (snd hR')
        core : (Wa Wb Wab M : Iv) → psiI (ga , ga) ≡ just Wa → psiI (gb , gb) ≡ just Wb → ivAdd Wa Wb ≡ just Wab →
          ivMul (halfD hg , halfD hg) Wab ≡ just M → seg4 d k i M ≡ just C → Mem (add (atn Gb) (neg (atn Ga))) C
        core Wa Wb Wab M hWa hWb hWab hM h4 = mem-congr {add (atn Gb) (neg (atn Ga))} {add (mul (dv (halfD hg)) (add wa wb)) Rr} {C} eqf m
          where
          mwa = psi-mem {Ga} {wa} {ga , ga} {Wa} (le-refl _ , le-refl _) hWa (snd wa')
          mwb = psi-mem {Gb} {wb} {gb , gb} {Wb} (le-refl _ , le-refl _) hWb (snd wb')
          mw = mem-add {wa} {wb} {Wa} {Wb} {Wab} mwa mwb hWab
          mM = mem-mul {dv (halfD hg)} {add wa wb} {halfD hg , halfD hg} {Wab} {M} (le-refl _ , le-refl _) mw hM
          m = mem-add {mul (dv (halfD hg)) (add wa wb)} {Rr} {M} {dneg (qcube hg) , qcube hg} {C} mM mR h4
          eqf : r (add (atn Gb) (neg (atn Ga))) (add (mul (dv (halfD hg)) (add wa wb)) Rr)
          eqf = r-symm (r-trans (add-congr (mul-congr eh2 (r-refl _)) (r-refl _))
            (eq-of-normC (E (atn Gb ∷ atn Ga ∷ half ∷ Gb ∷ Ga ∷ wa ∷ wb ∷ []))
              (padd (pmul (pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) (padd (atom 5) (atom 6)))
                (padd (padd (atom 0) (pneg (atom 1))) (pneg (pmul (pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) (padd (atom 5) (atom 6))))))
              (padd (atom 0) (pneg (atom 1))) refl))

      dv-grid0 : (d : D) (k : ℕ) → r (dv (gridA d k 0)) zer
      dv-grid0 d k = r-trans (dv-mul d (dy (bz 0 0) k)) (r-trans (mul-congr (r-refl _)
        (eq-of-normC (E (hp k ∷ [])) (pmul (padd pzero (pneg pzero)) (atom 0)) pzero refl))
        (eq-of-normC (E (dv d ∷ [])) (pmul (atom 0) pzero) pzero refl))

      enc-mem : (d : D) (k i : ℕ) (Ei : Iv) → encS rd ru g1 g2 d k i ≡ just Ei → Mem (atn (dv (gridA d k i))) Ei
      enc-mem d k zero Ei h = subst (Mem (atn (dv (gridA d k zero)))) (just-inj (trans (sym (encS-zero rd ru g1 g2 d k)) h))
        (le-respects (r-symm dv-zeroD) (r-symm e) (le-refl zer) , le-respects (r-symm e) (r-symm dv-zeroD) (le-refl zer))
        where
        e = r-trans (congr (dv-grid0 d k)) at0
      enc-mem d k (suc i) Ei h = bind-sound (encS rd ru g1 g2 d k i) (enc1 d k i) (trans (sym (encS-suc rd ru g1 g2 d k i)) h) λ E0 h1 h2 →
        bind-sound (segC d k i) (ivAdd E0) h2 λ C hC h3 →
        mem-congr {atn Gs} {add (atn G0) (add (atn Gs) (neg (atn G0)))} {Ei}
          (eq-of-normC (E (atn G0 ∷ atn Gs ∷ [])) (atom 1) (padd (atom 0) (padd (atom 1) (pneg (atom 0)))) refl)
          (mem-add {atn G0} {add (atn Gs) (neg (atn G0))} {E0} {C} {Ei} (enc-mem d k i E0 h1) (seg-mem d k i hC) h3)
        where
        G0 = dv (gridA d k i) ; Gs = dv (gridA d k (suc i))

      dv-gridN : (d : D) (k : ℕ) → r (dv (gridA d k (2 ^ k))) (dv d)
      dv-gridN d k = r-trans (dv-mul d (dy (bz (2 ^ k) 0) k)) (r-trans (mul-congr (r-refl _)
        (r-trans (mul-congr (eq-of-normC (E (nI (2 ^ k) ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl) (r-refl _)) (two-hp k)))
        (eq-of-normC (E (dv d ∷ [])) (pmul (atom 0) pone) (atom 0) refl))

      -- THE ENCLOSURE OF atan AT A DYADIC IS SOUND
      atEnc-mem : {d : D} {Ei : Iv} → atEnc d ≡ just Ei → Mem (atn (dv d)) Ei
      atEnc-mem {d} {Ei} h = mem-congr {atn (dv d)} {atn (dv (gridA d atK (2 ^ atK)))} {Ei} (congr (r-symm (dv-gridN d atK)))
        (enc-mem d atK (2 ^ atK) Ei h)

      -- THE READING OF atan IS SOUND
      mem-atan : {x : A} {I K : Iv} → Mem x I → ivAtan I ≡ just K → Mem (atn x) K
      mem-atan {x} {I} {K} hx h =
        bind-sound (psiI I) (atn1 I) h λ W hW h1 →
        bind-sound (atEnc (fst I)) (atn3 I) h1 λ E1 h2 h3 →
        bind-sound (atEnc (snd I)) (atn4 E1) h3 λ E2 h4 h5 →
        subst (Mem (atn x)) (just-inj h5) (core W E1 E2 hW h2 h4)
        where
        l = dv (fst I) ; u = dv (snd I) ; Tx = atn x ; Tl = atn l ; Tu = atn u
        core : (W E1 E2 : Iv) → psiI I ≡ just W → atEnc (fst I) ≡ just E1 → atEnc (snd I) ≡ just E2 → Mem (atn x) (fst E1 , snd E2)
        core W E1 E2 hW h2 h4 = (lin (envOf zer (Tx ∷ Tl ∷ x ∷ l ∷ W1 ∷ E1l ∷ [])) (((pmul (padd (atom 2) (pneg (atom 3))) (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ (pzero , (pmul (padd (atom 2) (pneg (atom 3))) (atom 4))) ∷ ((atom 5) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 5) (atom 0) (a1 , p1 , e1 , tt) refl) , (lin (envOf zer (Tx ∷ Tu ∷ x ∷ u ∷ W1 ∷ E2u ∷ [])) (((pmul (padd (atom 3) (pneg (atom 2))) (atom 4)) , (padd (atom 1) (pneg (atom 0)))) ∷ (pzero , (pmul (padd (atom 3) (pneg (atom 2))) (atom 4))) ∷ ((atom 1) , (atom 5)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 5) (b1 , p2 , e2 , tt) refl)
          where
          W1 = dv (fst W) ; E1l = dv (fst E1) ; E2u = dv (snd E2)
          lo : Mem l I
          lo = le-refl _ , le-trans (fst hx) (snd hx)
          hi : Mem u I
          hi = le-trans (fst hx) (snd hx) , le-refl _
          w0 = psi-lo-nonneg {I} {W} hW
          a1 = fst (chord I W hW l x lo hx (fst hx))
          b1 = fst (chord I W hW x u hx hi (snd hx))
          hx1 = fst hx ; hx2 = snd hx
          p1 = mul-nonneg (lin (envOf zer (x ∷ l ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg (atom 1))) (hx1 , tt) refl) w0
          p2 = mul-nonneg (lin (envOf zer (x ∷ u ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) (hx2 , tt) refl) w0
          e1 = fst (atEnc-mem {fst I} {E1} h2)
          e2 = snd (atEnc-mem {snd I} {E2} h4)

    -- ── the interval reading with division ──
    mem-div : {x y v : A} {I J K : Iv} → Mem x I → Mem y J → ap y → r (mul y v) x → ivDiv I J ≡ just K → Mem v K
    mem-div {x} {y} {v} {I} {J} {K} hx hy hap hv h = bind-sound (ivInv J) (ivMul I) h λ L hL hK →
      mem-congr {v} {mul x (fst (inv hap))} {K} (quot-val {x} {y} {v} {fst (inv hap)} hap hv (snd (inv hap)))
        (mem-mul {x} {fst (inv hap)} {I} {L} {K} hx (mem-inv {y} {fst (inv hap)} {J} {L} hy hL (snd (inv hap))) hK)

    -- THE READING ENCLOSES EVERY VALUE, division included, in every constructive ordered field
    ivX-sound : {ex atn sn cs : A → A} {mn : A → A → A} {B : Box} {p : ℕ → A} → InBox B p →
      {e : XE} {v : A} → Val ex atn sn cs mn p e v → (K : Iv) → ivX B e ≡ just K → Mem v K
    ivX-sound {B = B} {p} hp {Xvar i} {v} (vvar e) K h = mem-congr {v} {p i} {K} e (hp i K h)
    ivX-sound hp {Xcst c} {v} (vcst e) K refl = mem-congr {v} {dv c} {c , c} e (le-refl _ , le-refl _)
    ivX-sound {B = B} hp {Xadd a b} {v} (vadd {va = va} {vb} h1 h2 e) K h =
      mem-congr {v} {add va vb} {K} e (mem-add {va} {vb} {fst s} {fst (snd s)} {K} (ivX-sound hp h1 (fst s) (fst (snd (snd s)))) (ivX-sound hp h2 (fst (snd s)) (fst (snd (snd (snd s))))) (snd (snd (snd (snd s)))))
      where s = lift2-some ivAdd (ivX B a) (ivX B b) K h
    ivX-sound {B = B} hp {Xsub a b} {v} (vsub {va = va} {vb} h1 h2 e) K h =
      mem-congr {v} {add va (neg vb)} {K} e (mem-sub {va} {vb} {fst s} {fst (snd s)} {K} (ivX-sound hp h1 (fst s) (fst (snd (snd s)))) (ivX-sound hp h2 (fst (snd s)) (fst (snd (snd (snd s))))) (snd (snd (snd (snd s)))))
      where s = lift2-some ivSub (ivX B a) (ivX B b) K h
    ivX-sound {B = B} hp {Xmul a b} {v} (vmul {va = va} {vb} h1 h2 e) K h =
      mem-congr {v} {mul va vb} {K} e (mem-mul {va} {vb} {fst s} {fst (snd s)} {K} (ivX-sound hp h1 (fst s) (fst (snd (snd s)))) (ivX-sound hp h2 (fst (snd s)) (fst (snd (snd (snd s))))) (snd (snd (snd (snd s)))))
      where s = lift2-some ivMul (ivX B a) (ivX B b) K h
    ivX-sound {B = B} hp {Xpow a n} {v} (vpow {va = va} .n h1 e) K h = bind-sound (ivX B a) (powK n) h λ I ha hk →
      mem-congr {v} {powS va n} {K} e (mem-pow {va} {I} (ivX-sound hp h1 I ha) n K hk)
    ivX-sound {B = B} hp {Xdiv a b} {v} (vdiv {va = va} {vb} h1 h2 hap e) K h =
      mem-div {va} {vb} {v} {fst s} {fst (snd s)} {K} (ivX-sound hp h1 (fst s) (fst (snd (snd s)))) (ivX-sound hp h2 (fst (snd s)) (fst (snd (snd (snd s))))) hap e (snd (snd (snd (snd s))))
      where s = lift2-some ivDiv (ivX B a) (ivX B b) K h
    ivX-sound {ex = ex} {B = B} hp {Xexp a} {v} (vexp {va = va} H h1 e) K h = bind-sound (ivX B a) ivExp h λ I ha hk →
      mem-congr {v} {ex va} {K} e
        (ZE.Sound.Rounding.mem-exp S half half-spec mul-nonneg LW ordN divL divU g1 g2 rA rB lnG ex H rA-le le-rB {va} {I} {K} (ivX-sound hp h1 I ha) hk)
    ivX-sound {ex = ex} {B = B} hp {Xln a} {v} (vln {va = va} H h1 hpos e) K h = bind-sound (ivX B a) ivLn h λ I ha hk →
      ZE.Sound.mem-ln S half half-spec mul-nonneg LW ordN divL divU g1 g2 rA rB lnG ex H {va} {v} {I} {K} (ivX-sound hp h1 I ha) e hk
    ivX-sound {atn = atn} {B = B} hp {Xatan a} {v} (vatan {va = va} H h1 e) K h = bind-sound (ivX B a) ivAtan h λ I ha hk →
      mem-congr {v} {atn va} {K} e (At.mem-atan H {va} {I} {K} (ivX-sound hp h1 I ha) hk)
    ivX-sound {sn = sn} {B = B} hp {Xsin a} {v} (vsin {va = va} H h1 e) K h = bind-sound (ivX B a) ivSin h λ I ha hk →
      mem-congr {v} {sn va} {K} e (ZS.Sound.Read.mem-sin S half half-spec mul-nonneg LW rd ru rd-le le-ru H {va} {I} {K} (ivX-sound hp h1 I ha) hk)
    ivX-sound {cs = cs} {B = B} hp {Xcos a} {v} (vcos {va = va} H h1 e) K h = bind-sound (ivX B a) ivCos h λ I ha hk →
      mem-congr {v} {cs va} {K} e (ZS.Sound.Read.mem-cos S half half-spec mul-nonneg LW rd ru rd-le le-ru H {va} {I} {K} (ivX-sound hp h1 I ha) hk)
    ivX-sound {mn = mn} {B = B} hp {Xmin a b} {v} (vmin {va = va} {vb} H h1 h2 e) K h =
      subst (Mem v) (just-inj (snd (snd (snd (snd s)))))
        (mem-congr {v} {mn va vb} {ivMin (fst s) (fst (snd s))} e
          (ZM.Sound.mem-min S half half-spec mul-nonneg LW H {va} {vb} {fst s} {fst (snd s)} (ivX-sound hp h1 (fst s) (fst (snd (snd s)))) (ivX-sound hp h2 (fst (snd s)) (fst (snd (snd (snd s)))))))
      where s = lift2-some minK (ivX B a) (ivX B b) K h

-- x / y on x ∈ [1, 2], y ∈ [2, 4] (exact rounding; reciprocal guesses 1/4, 1/2): CHECKED and read
private
  open import VR.Numbers.ZNumBin using (dle)
  d1 d2 d4 qt hf : D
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
  readsIn : Maybe Iv → Bool
  readsIn nothing = false
  readsIn (just K) = dle qt (fst K) && dle (snd K) d1

example-div : readsIn (G.ivX B0 (Xdiv (Xvar 0) (Xvar 1))) ≡ true
example-div = refl
