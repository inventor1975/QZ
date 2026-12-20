-- VR.Numbers.RealsProduct — the product rule for VR's derivative
-- (curator 2026-12-16 23:21 «закрываем дыры»). Twin of ../VR/VRCycle/VR/Numbers/RealsProduct.lean.
--   R1 |u| ≤ c, |w| ≤ C ⇒ |u·w| ≤ c·C — the name for RealsOp's qmul-abs-bound                 (qmul-close)
--   R2 every UCFun is bounded on [0,1]                                                       (ucf-bound)
--   R3 an antiderivative moves by at most ε_d·(C+1) on a dyadic box; hence it is bounded     (PB.box, antideriv-bounded)
--   R4 product rule g' = f, h' = f₂ ⇒ (g·h)' = f·h + g·f₂ as HasDeriv, δ k = δ₁ j + (δ₂ j + j), j = k + 2 + B
--                                                                                            (product-rule)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 21 (66fbefe); its predicted
-- sabotage (drop the +2) was a miss — the +2 is slack (outcome db50e2c).
-- Not claimed here: that f·h + g·f₂ is a UCFun (later, with supplied bounds, and integration by parts: RealsProductUC,
-- addendum 42); the chain rule (later: RealsChain).
-- Every linear step is a checked Farkas certificate over generic atoms; ring identities are absorbed by the
-- normaliser. --safe --without-K, no postulates.
module VR.Numbers.RealsProduct where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit; UCFun)
open import VR.Numbers.RealsMax using (Box; In; in-unit; box-left; box-right; in-lo; in-hi; box0; plus; plus-suc;
  plus-zero; qmx; qmx-ge-l; qmx-ge-r; half; half'; e0-le; e0-ge; module MX)
open import VR.Numbers.RealsIntegralLaws using (neg)
open import VR.Numbers.RealsNewtonLeibniz using (Antideriv)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

q₁₀ q₁₁ q₁₂ q₁₃ q₁₄ q₁₅ : PE
q₁₀ = atom 10
q₁₁ = atom 11
q₁₂ = atom 12
q₁₃ = atom 13
q₁₄ = atom 14
q₁₅ = atom 15

-- The derivative predicate on raw functions.
HasDeriv : (QExpr → QExpr) → (QExpr → QExpr) → (ℕ → ℕ) → Set
HasDeriv p g δ = (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qle x y → qle (qsub y x) (qeps (δ k)) →
  qle (qmul (qsub (p x) (qeps k)) (qsub y x)) (qsub (g y) (g x)) ×
  qle (qsub (g y) (g x)) (qmul (qadd (p x) (qeps k)) (qsub y x))

hasDeriv-of-antideriv : (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) → Antideriv F g δ → HasDeriv (UCFun.f F) g δ
hasDeriv-of-antideriv F g δ hg = hg

-- ── R1 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
-- The same statement as RealsOp's qmul-abs-bound, which this file once re-proved by cases on the sign of w;
-- the name is kept, the proof is that lemma.
qmul-close : (u w c C : QExpr) → qclose u qzero c → qclose w qzero C → qclose (qmul u w) qzero (qmul c C)
qmul-close u w c C hu hw = qmul-abs-bound u w c C hu hw

in-of-unit : (p : QExpr) → inUnit p → In p qzero zero
in-of-unit p (p1 , p2) = p1 ,
  lin (envR (p ∷ qeps zero ∷ [])) ((q₀ , pone) ∷ (pone , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (pzero ⊞ q₁)
    (p2 , e0-ge , tt) refl

-- ── R2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
-- The bound as a DEFINITION (addendum 48), and R2 as its corollary.
ucfC : UCFun → QExpr
ucfC F = qadd (qmx (qadd (MX.T F qzero zero (UCFun.ω F 0)) (qeps 0)) qzero)
              (qmx (qadd (MX.T (neg F) qzero zero (UCFun.ω F 0)) (qeps 0)) qzero)

ucfC-spec : (F : UCFun) → qle qzero (ucfC F) × ((x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (ucfC F))
ucfC-spec F =
  lin (envR (qmx U qzero ∷ qmx V qzero ∷ [])) ((pzero , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero (q₀ ⊞ q₁)
    (qmx-ge-r U qzero , qmx-ge-r V qzero , tt) refl ,
  bnd
  where
  hk : UCFun.ω F 0 ≤ plus zero (UCFun.ω F 0)
  hk = subst (λ t → UCFun.ω F 0 ≤ t) (sym (plus-zero (UCFun.ω F 0))) ≤-refl
  U V : QExpr
  U = qadd (MX.T F qzero zero (UCFun.ω F 0)) (qeps 0)
  V = qadd (MX.T (neg F) qzero zero (UCFun.ω F 0)) (qeps 0)
  bnd : (x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero (qadd (qmx U qzero) (qmx V qzero))
  bnd x hx =
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ pzero) (q₃ ⊞ q₄) ps refl ,
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (⊟ (q₃ ⊞ q₄)) (q₀ ⊟ pzero) ps refl
    where
    env = envR (UCFun.f F x ∷ U ∷ V ∷ qmx U qzero ∷ qmx V qzero ∷ [])
    hs = (q₀ , q₁) ∷ (⊟ q₀ , q₂) ∷ (q₁ , q₃) ∷ (pzero , q₃) ∷ (q₂ , q₄) ∷ (pzero , q₄) ∷ []
    ps : hypsOK env hs
    ps = MX.cover F 0 (UCFun.ω F 0) qzero zero box0 x (in-of-unit x hx) hk ,
         MX.cover (neg F) 0 (UCFun.ω F 0) qzero zero box0 x (in-of-unit x hx) hk ,
         qmx-ge-l U qzero , qmx-ge-r U qzero , qmx-ge-l V qzero , qmx-ge-r V qzero , tt

ucf-bound : (F : UCFun) → Σ QExpr (λ C → qle qzero C × ((x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero C))
ucf-bound F = ucfC F , ucfC-spec F

-- ── R3 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
module PB (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) (hg : Antideriv F g δ) (C : QExpr)
          (hC : (x : QExpr) → inUnit x → qclose (UCFun.f F x) qzero C) where
  open UCFun F

  K : QExpr
  K = qadd C qone

  k0 : (a : QExpr) → inUnit a → qle qzero K
  k0 a ha = lin (envR (f a ∷ C ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ (⊟ q₁ , q₀ ⊟ pzero) ∷ []) (1 ∷ 1 ∷ []) 1 2 pzero
    (q₁ ⊞ pone) (fst (hC a ha) , snd (hC a ha) , tt) refl

  box : (n : ℕ) (a : QExpr) (d : ℕ) → Box a d → (p : QExpr) → In p a d → δ 0 ≤ plus d n →
    qclose (g p) (g a) (qmul (qeps d) K)
  box-split : (n : ℕ) (a : QExpr) (d : ℕ) → Box a d → (p : QExpr) → In p a d → δ 0 ≤ plus (suc d) n →
    qle p (qadd a (qeps (suc d))) ⊎ qle (qadd a (qeps (suc d))) p → qclose (g p) (g a) (qmul (qeps d) K)

  box zero a d hb p (p1 , p2) hk =
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) (q₆ ⊠ KP) ps refl ,
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ (q₆ ⊠ KP)) (q₀ ⊟ q₁) ps refl
    where
    hpu = in-unit {p} {a} {d} hb (p1 , p2)
    hau = in-unit {a} {a} {d} hb (in-lo a d)
    hs0 : qle (qsub p a) (qeps (δ 0))
    hs0 = lin (envR (p ∷ a ∷ qeps d ∷ qeps (δ 0) ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ (q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0
      (q₀ ⊟ q₁) q₃ (p2 , rc-qeps-anti hk , tt) refl
    G = hg 0 a p hau hpu p1 hs0
    c1 = fst (hC a hau)
    c2 = snd (hC a hau)
    e5 = envR (f a ∷ qeps 0 ∷ C ∷ p ∷ a ∷ qeps d ∷ [])
    d0 : qle qzero (qsub p a)
    d0 = lin e5 ((q₄ , q₃) ∷ []) (1 ∷ []) 0 0 pzero (q₃ ⊟ q₄) (p1 , tt) refl
    dε : qle (qsub p a) (qeps d)
    dε = lin e5 ((q₃ , q₄ ⊞ q₅) ∷ []) (1 ∷ []) 0 0 (q₃ ⊟ q₄) q₅ (p2 , tt) refl
    X : qle (qadd (f a) (qeps 0)) K
    X = lin e5 ((q₀ ⊟ pzero , q₂) ∷ (q₁ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) (q₂ ⊞ pone) (c1 , e0-le , tt) refl
    Y : qle (qneg K) (qsub (f a) (qeps 0))
    Y = lin e5 ((⊟ q₂ , q₀ ⊟ pzero) ∷ (q₁ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ (q₂ ⊞ pone)) (q₀ ⊟ q₁) (c2 , e0-le , tt) refl
    env = envR (g p ∷ g a ∷ f a ∷ qeps 0 ∷ p ∷ a ∷ qeps d ∷ C ∷ [])
    KP = q₇ ⊞ pone
    Δ = q₄ ⊟ q₅
    hs = (q₀ ⊟ q₁ , (q₂ ⊞ q₃) ⊠ Δ) ∷ ((q₂ ⊟ q₃) ⊠ Δ , q₀ ⊟ q₁) ∷ ((q₂ ⊞ q₃) ⊠ Δ , KP ⊠ Δ) ∷
         ((⊟ KP) ⊠ Δ , (q₂ ⊟ q₃) ⊠ Δ) ∷ (Δ ⊠ KP , q₆ ⊠ KP) ∷ []
    ps : hypsOK env hs
    ps = snd G , fst G , qmul-le-mul-of-nonneg (qadd (f a) (qeps 0)) K (qsub p a) X d0 ,
         qmul-le-mul-of-nonneg (qneg K) (qsub (f a) (qeps 0)) (qsub p a) Y d0 ,
         qmul-le-mul-of-nonneg (qsub p a) (qeps d) K dε (k0 a hau) , tt
  box (suc n) a d hb p hp hk =
    box-split n a d hb p hp (subst (λ t → δ 0 ≤ t) (sym (plus-suc d n)) hk) (qle-total p (qadd a (qeps (suc d))))

  box-split n a d hb p (p1 , p2) hk (inl hl) =
    lin env hs (1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) (q₃ ⊠ KP) ps refl ,
    lin env hs (0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ (q₃ ⊠ KP)) (q₀ ⊟ q₁) ps refl
    where
    hau = in-unit {a} {a} {d} hb (in-lo a d)
    B = box n a (suc d) (box-left {a} {d} hb) p (p1 , hl) hk
    hh : qle (qeps (suc d)) (qeps d)
    hh = lin (envR (qeps (suc d) ∷ qeps d ∷ [])) ((q₀ ⊞ q₀ , q₁) ∷ (pzero , q₀) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ q₁
      (half d , qeps-nonneg (suc d) , tt) refl
    env = envR (g p ∷ g a ∷ qeps (suc d) ∷ qeps d ∷ C ∷ [])
    KP = q₄ ⊞ pone
    hs = (q₀ ⊟ q₁ , q₂ ⊠ KP) ∷ (⊟ (q₂ ⊠ KP) , q₀ ⊟ q₁) ∷ (q₂ ⊠ KP , q₃ ⊠ KP) ∷ []
    ps : hypsOK env hs
    ps = fst B , snd B , qmul-le-mul-of-nonneg (qeps (suc d)) (qeps d) K hh (k0 a hau) , tt
  box-split n a d hb p (p1 , p2) hk (inr hr) =
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₂) (q₄ ⊠ KP) ps refl ,
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ (q₄ ⊠ KP)) (q₀ ⊟ q₂) ps refl
    where
    m = qadd a (qeps (suc d))
    hau = in-unit {a} {a} {d} hb (in-lo a d)
    p2' : qle p (qadd m (qeps (suc d)))
    p2' = lin (envR (p ∷ a ∷ qeps (suc d) ∷ qeps d ∷ [])) ((q₀ , q₁ ⊞ q₃) ∷ (q₃ , q₂ ⊞ q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0
      q₀ ((q₁ ⊞ q₂) ⊞ q₂) (p2 , half' d , tt) refl
    B1 = box n m (suc d) (box-right {a} {d} hb) p (hr , p2') hk
    B2 = box n a (suc d) (box-left {a} {d} hb) m (in-hi a (suc d)) hk
    env = envR (g p ∷ g m ∷ g a ∷ qeps (suc d) ∷ qeps d ∷ C ∷ [])
    KP = q₅ ⊞ pone
    hs = (q₀ ⊟ q₁ , q₃ ⊠ KP) ∷ (⊟ (q₃ ⊠ KP) , q₀ ⊟ q₁) ∷ (q₁ ⊟ q₂ , q₃ ⊠ KP) ∷ (⊟ (q₃ ⊠ KP) , q₁ ⊟ q₂) ∷
         ((q₃ ⊞ q₃) ⊠ KP , q₄ ⊠ KP) ∷ []
    ps : hypsOK env hs
    ps = fst B1 , snd B1 , fst B2 , snd B2 ,
         qmul-le-mul-of-nonneg (qadd (qeps (suc d)) (qeps (suc d))) (qeps d) K (half d) (k0 a hau) , tt

antideriv-bounded : (F : UCFun) (g : QExpr → QExpr) (δ : ℕ → ℕ) → Antideriv F g δ →
  Σ QExpr (λ D → qle qzero D × ((x : QExpr) → inUnit x → qclose (g x) qzero D))
antideriv-bounded F g δ hg = qadd (qadd mA mB) K' ,
  lin (envR (mA ∷ mB ∷ K' ∷ [])) ((pzero , q₀) ∷ (pzero , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero
    ((q₀ ⊞ q₁) ⊞ q₂) (qmx-ge-r g0 qzero , qmx-ge-r (qneg g0) qzero , kk , tt) refl ,
  bnd
  where
  CB = ucf-bound F
  C = fst CB
  hc = fst (snd CB)
  hC = snd (snd CB)
  g0 = g qzero
  mA = qmx g0 qzero
  mB = qmx (qneg g0) qzero
  K' = qmul (qeps 0) (qadd C qone)
  kk : qle qzero K'
  kk = qmul-nonneg (qeps 0) (qadd C qone) (qeps-nonneg 0)
    (lin (envR (C ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 1 pzero (q₀ ⊞ pone) (hc , tt) refl)
  hk : δ 0 ≤ plus zero (δ 0)
  hk = subst (λ t → δ 0 ≤ t) (sym (plus-zero (δ 0))) ≤-refl
  bnd : (x : QExpr) → inUnit x → qclose (g x) qzero (qadd (qadd mA mB) K')
  bnd x hx =
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊟ pzero) ((q₃ ⊞ q₄) ⊞ q₂) ps refl ,
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (⊟ ((q₃ ⊞ q₄) ⊞ q₂)) (q₀ ⊟ pzero) ps refl
    where
    Bx = PB.box F g δ hg C hC (δ 0) qzero zero box0 x (in-of-unit x hx) hk
    env = envR (g x ∷ g0 ∷ K' ∷ mA ∷ mB ∷ [])
    hs = (q₀ ⊟ q₁ , q₂) ∷ (⊟ q₂ , q₀ ⊟ q₁) ∷ (q₁ , q₃) ∷ (pzero , q₃) ∷ (⊟ q₁ , q₄) ∷ (pzero , q₄) ∷ []
    ps : hypsOK env hs
    ps = fst Bx , snd Bx , qmx-ge-l g0 qzero , qmx-ge-r g0 qzero , qmx-ge-l (qneg g0) qzero , qmx-ge-r (qneg g0) qzero , tt

-- ── R4 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
-- Generic atom-level steps: a centred increment, and the size of an increment.
centre : (gy gx fx e y x : QExpr) → qle (qmul (qsub fx e) (qsub y x)) (qsub gy gx) →
  qle (qsub gy gx) (qmul (qadd fx e) (qsub y x)) →
  qclose (qsub (qsub gy gx) (qmul fx (qsub y x))) qzero (qmul e (qsub y x))
centre gy gx fx e y x a1 a2 =
  lin env hs (0 ∷ 1 ∷ []) 0 0 (((q₀ ⊟ q₁) ⊟ (q₂ ⊠ Δ)) ⊟ pzero) (q₃ ⊠ Δ) ps refl ,
  lin env hs (1 ∷ 0 ∷ []) 0 0 (⊟ (q₃ ⊠ Δ)) (((q₀ ⊟ q₁) ⊟ (q₂ ⊠ Δ)) ⊟ pzero) ps refl
  where
  env = envR (gy ∷ gx ∷ fx ∷ e ∷ y ∷ x ∷ [])
  Δ = q₄ ⊟ q₅
  hs = ((q₂ ⊟ q₃) ⊠ Δ , q₀ ⊟ q₁) ∷ (q₀ ⊟ q₁ , (q₂ ⊞ q₃) ⊠ Δ) ∷ []
  ps : hypsOK env hs
  ps = a1 , a2 , tt

size : (gy gx fx e y x Cf : QExpr) → qle (qmul (qsub fx e) (qsub y x)) (qsub gy gx) →
  qle (qsub gy gx) (qmul (qadd fx e) (qsub y x)) → qclose fx qzero Cf → qle e qone → qle qzero (qsub y x) →
  qclose (qsub gy gx) qzero (qmul (qadd Cf qone) (qsub y x))
size gy gx fx e y x Cf a1 a2 (c1 , c2) e1 d0 =
  lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 ((q₀ ⊟ q₁) ⊟ pzero) (KP ⊠ Δ) ps refl ,
  lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ (KP ⊠ Δ)) ((q₀ ⊟ q₁) ⊟ pzero) ps refl
  where
  env = envR (gy ∷ gx ∷ fx ∷ e ∷ y ∷ x ∷ Cf ∷ [])
  Δ = q₄ ⊟ q₅
  KP = q₆ ⊞ pone
  X : qle (qadd fx e) (qadd Cf qone)
  X = lin env ((q₂ ⊟ pzero , q₆) ∷ (q₃ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₂ ⊞ q₃) KP (c1 , e1 , tt) refl
  Y : qle (qneg (qadd Cf qone)) (qsub fx e)
  Y = lin env ((⊟ q₆ , q₂ ⊟ pzero) ∷ (q₃ , pone) ∷ []) (1 ∷ 1 ∷ []) 0 0 (⊟ KP) (q₂ ⊟ q₃) (c2 , e1 , tt) refl
  hs = ((q₂ ⊟ q₃) ⊠ Δ , q₀ ⊟ q₁) ∷ (q₀ ⊟ q₁ , (q₂ ⊞ q₃) ⊠ Δ) ∷ ((q₂ ⊞ q₃) ⊠ Δ , KP ⊠ Δ) ∷ ((⊟ KP) ⊠ Δ , (q₂ ⊟ q₃) ⊠ Δ) ∷ []
  ps : hypsOK env hs
  ps = a1 , a2 , qmul-le-mul-of-nonneg (qadd fx e) (qadd Cf qone) (qsub y x) X d0 ,
       qmul-le-mul-of-nonneg (qneg (qadd Cf qone)) (qsub fx e) (qsub y x) Y d0 , tt

product-rule : (F G : UCFun) (g h : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) → Antideriv F g δ₁ → Antideriv G h δ₂ →
  Σ ℕ (λ B → HasDeriv (λ x → qadd (qmul (UCFun.f F x) (h x)) (qmul (g x) (UCFun.f G x))) (λ x → qmul (g x) (h x))
    (λ k → δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (k + 2 + B))))
product-rule F G g h δ₁ δ₂ hg hh = B , step
  where
  CF = ucf-bound F
  CG' = ucf-bound G
  DG = antideriv-bounded F g δ₁ hg
  DH = antideriv-bounded G h δ₂ hh
  Cf CG Dg Dh : QExpr
  Cf = fst CF
  CG = fst CG'
  Dg = fst DG
  Dh = fst DH
  KK = qmul (qadd Cf qone) (qadd CG qone)
  M = qadd (qadd Dh Dg) KK
  B : ℕ
  B = fst (qexpr-bound M)
  P = qofInt (pow2 B)
  hM : qle M P
  hM = lin (envR (M ∷ P ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (fst (snd (qexpr-bound M)) , tt) refl
  kk0 : qle qzero KK
  kk0 = qmul-nonneg (qadd Cf qone) (qadd CG qone)
    (lin (envR (Cf ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 1 pzero (q₀ ⊞ pone) (fst (snd CF) , tt) refl)
    (lin (envR (CG ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 1 pzero (q₀ ⊞ pone) (fst (snd CG') , tt) refl)
  step : HasDeriv (λ x → qadd (qmul (UCFun.f F x) (h x)) (qmul (g x) (UCFun.f G x))) (λ x → qmul (g x) (h x))
    (λ k → δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (k + 2 + B)))
  step k x y hx hy hxy hΔ =
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 ((q₁ ⊟ q₇) ⊠ Δ) q₀ ps refl ,
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ ((q₁ ⊞ q₇) ⊠ Δ) ps refl
    where
    j = k + 2 + B
    fx = UCFun.f F x
    Gx = UCFun.f G x
    e1 = qle-trans (qsub y x) (qeps (δ₁ j + (δ₂ j + j))) (qeps (δ₁ j)) hΔ (rc-qeps-anti (≤-+-r (δ₁ j) (δ₂ j + j)))
    e2 = qle-trans (qsub y x) (qeps (δ₁ j + (δ₂ j + j))) (qeps (δ₂ j)) hΔ
      (rc-qeps-anti (≤-trans (≤-+-r (δ₂ j) j) (≤-+-l (δ₁ j) (δ₂ j + j))))
    e3 = qle-trans (qsub y x) (qeps (δ₁ j + (δ₂ j + j))) (qeps j) hΔ
      (rc-qeps-anti {j} {δ₁ j + (δ₂ j + j)} (≤-trans (≤-+-l (δ₂ j) j) (≤-+-l (δ₁ j) (δ₂ j + j))))
    A = hg j x y hx hy hxy e1
    Bh = hh j x y hx hy hxy e2
    d0 : qle qzero (qsub y x)
    d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
    ej1 : qle (qeps j) qone
    ej1 = qle-trans (qeps j) (qeps 0) qone (rc-qeps-anti {zero} {j} z≤n) e0-le
    ta = centre (g y) (g x) fx (qeps j) y x (fst A) (snd A)
    tb = centre (h y) (h x) Gx (qeps j) y x (fst Bh) (snd Bh)
    sa = size (g y) (g x) fx (qeps j) y x Cf (fst A) (snd A) (snd (snd CF) x hx) ej1 d0
    sb = size (h y) (h x) Gx (qeps j) y x CG (fst Bh) (snd Bh) (snd (snd CG') x hx) ej1 d0
    T1 = qmul-close (qsub (qsub (g y) (g x)) (qmul fx (qsub y x))) (h x) (qmul (qeps j) (qsub y x)) Dh ta
      (snd (snd DH) x hx)
    T2 = qmul-close (qsub (qsub (h y) (h x)) (qmul Gx (qsub y x))) (g x) (qmul (qeps j) (qsub y x)) Dg tb
      (snd (snd DG) x hx)
    T3 = qmul-close (qsub (g y) (g x)) (qsub (h y) (h x)) (qmul (qadd Cf qone) (qsub y x))
      (qmul (qadd CG qone) (qsub y x)) sa sb
    ed0 = qmul-nonneg (qeps j) (qsub y x) (qeps-nonneg j) d0
    r2 = qmul-le-mul-of-nonneg (qsub y x) (qeps j) (qsub y x) e3 d0
    r3 = qmul-le-mul-of-nonneg (qmul (qsub y x) (qsub y x)) (qmul (qeps j) (qsub y x)) KK r2 kk0
    r5 = qmul-le-mul-of-nonneg M P (qmul (qeps j) (qsub y x)) hM ed0
    r7 = qmul-le-mul-of-nonneg (qmul P (qeps j)) (qeps (k + 2)) (qsub y x)
      (qle-of-qEq (qmul P (qeps j)) (qeps (k + 2)) (qpow2-mul-eps B (k + 2))) d0
    r8 = qmul-le-mul-of-nonneg (qeps (k + 2)) (qeps k) (qsub y x) (qeps-le-add k 2) d0
    -- the exact decomposition of the increment of g·h (8 atoms, ring)
    ie = envR (g y ∷ g x ∷ h y ∷ h x ∷ fx ∷ Gx ∷ y ∷ x ∷ [])
    Δ₀ = q₆ ⊟ q₇
    sumE = (((((q₄ ⊠ q₃) ⊞ (q₁ ⊠ q₅)) ⊠ Δ₀) ⊞ (((q₀ ⊟ q₁) ⊟ (q₄ ⊠ Δ₀)) ⊠ q₃)) ⊞ (((q₂ ⊟ q₃) ⊟ (q₅ ⊠ Δ₀)) ⊠ q₁))
           ⊞ ((q₀ ⊟ q₁) ⊠ (q₂ ⊟ q₃))
    ident = qring ie ((q₀ ⊠ q₂) ⊟ (q₁ ⊠ q₃)) sumE refl
    Sv = qsub (qmul (g y) (h y)) (qmul (g x) (h x))
    pv = qadd (qmul fx (h x)) (qmul (g x) Gx)
    D = qsub y x
    T1v = qmul (qsub (qsub (g y) (g x)) (qmul fx D)) (h x)
    T2v = qmul (qsub (qsub (h y) (h x)) (qmul Gx D)) (g x)
    T3v = qmul (qsub (g y) (g x)) (qsub (h y) (h x))
    SUMv = qadd (qadd (qadd (qmul pv D) T1v) T2v) T3v
    -- atoms (opaque): S, p, Δ, T1, T2, T3, ε_j, ε_k, Dh, Dg, Cf+1, CG+1, 2^B, ε_{k+2}
    env = envR (Sv ∷ pv ∷ D ∷ T1v ∷ T2v ∷ T3v ∷ qeps j ∷ qeps k ∷ Dh ∷ Dg ∷ qadd Cf qone ∷ qadd CG qone ∷ P ∷ qeps (k + 2) ∷ [])
    Δ = q₂
    eΔ = q₆ ⊠ Δ
    KKP = q₁₀ ⊠ q₁₁
    MP = (q₈ ⊞ q₉) ⊞ KKP
    SUM = (((q₁ ⊠ Δ) ⊞ q₃) ⊞ q₄) ⊞ q₅
    b3 = (q₁₀ ⊠ Δ) ⊠ (q₁₁ ⊠ Δ)
    hs = (q₃ ⊟ pzero , eΔ ⊠ q₈) ∷ (⊟ (eΔ ⊠ q₈) , q₃ ⊟ pzero) ∷
         (q₄ ⊟ pzero , eΔ ⊠ q₉) ∷ (⊟ (eΔ ⊠ q₉) , q₄ ⊟ pzero) ∷
         (q₅ ⊟ pzero , b3) ∷ (⊟ b3 , q₅ ⊟ pzero) ∷
         ((Δ ⊠ Δ) ⊠ KKP , eΔ ⊠ KKP) ∷ (MP ⊠ eΔ , q₁₂ ⊠ eΔ) ∷ ((q₁₂ ⊠ q₆) ⊠ Δ , q₁₃ ⊠ Δ) ∷ (q₁₃ ⊠ Δ , q₇ ⊠ Δ) ∷
         (q₀ , SUM) ∷ (SUM , q₀) ∷ []
    ps : hypsOK env hs
    ps = fst T1 , snd T1 , fst T2 , snd T2 , fst T3 , snd T3 , r3 , r5 , r7 , r8 ,
         qle-of-qEq Sv SUMv ident , qle-of-qEq SUMv Sv (qEq-symm Sv SUMv ident) , tt
