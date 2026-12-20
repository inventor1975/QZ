-- VR.Numbers.RealsChain — the chain rule for VR's derivative
-- (curator 2026-12-16 23:21 «закрываем дыры»). Twin of ../VR/VRCycle/VR/Numbers/RealsChain.lean.
--   C0 the increment, centred                                        (RealsProduct.centre, reused)
--   C1 g is Lipschitz: |g y − g x| ≤ (C+1)(y − x)                     (RealsProduct.size, reused)
--   C1′ a Lipschitz increment over a step ε_{n+B} is within ε_n        (lip-small)
--   C2 chain rule (h∘g)' = Q.f∘g · P.f, δ k = δ₁ j + (δ₂ j + (Q.ω j + B)), j = k + 2 + B   (chain-outer, chain-rule)
-- By cases on qle-total (no LEM): if g x ≤ g y, h's derivative at g x; else at g y, then Q's modulus.
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 22 (afd8851).
-- Not claimed: that Q.f∘g · P.f is a UCFun; g with values outside [0,1]; the inverse function rule.
-- Every proof tuple handed to a certificate carries its type (hypsOK env hs): an unannotated one stalls Agda.
-- --safe --without-K, no postulates.
module VR.Numbers.RealsChain where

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
open import VR.Numbers.RealsMax using (e0-le)
open import VR.Numbers.RealsProduct using (HasDeriv; qmul-close; ucf-bound; centre; size)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

q₁₀ q₁₁ : PE
q₁₀ = atom 10
q₁₁ = atom 11

+-mono-l : (a : ℕ) {b c : ℕ} → b ≤ c → a + b ≤ a + c
+-mono-l zero p = p
+-mono-l (suc a) p = s≤s (+-mono-l a p)

-- ── C1′ ──────────────────────────────────────────────────────────────────────────────────────────────────────────
lip-small : (D K d : QExpr) (B n : ℕ) → qclose D qzero (qmul K d) → qle qzero K → qle K (qofInt (pow2 B)) →
  qle qzero d → qle d (qeps (n + B)) → qclose D qzero (qeps n)
lip-small D K d B n (h1 , h2) k0 hK d0 hd =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₀ ⊟ pzero) q₅ ps refl ,
  lin env hs (0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (⊟ q₅) (q₀ ⊟ pzero) ps refl
  where
  P = qofInt (pow2 B)
  env = envR (D ∷ K ∷ d ∷ P ∷ qeps (n + B) ∷ qeps n ∷ [])
  p0 : qle qzero P
  p0 = qle-trans qzero K P k0 hK
  hs = (q₀ ⊟ pzero , q₁ ⊠ q₂) ∷ (⊟ (q₁ ⊠ q₂) , q₀ ⊟ pzero) ∷ (q₁ ⊠ q₂ , q₃ ⊠ q₂) ∷ (q₂ ⊠ q₃ , q₄ ⊠ q₃) ∷
       (q₃ ⊠ q₄ , q₅) ∷ []
  ps : hypsOK env hs
  ps = h1 , h2 , qmul-le-mul-of-nonneg K P d hK d0 , qmul-le-mul-of-nonneg d (qeps (n + B)) P hd p0 ,
       qle-of-qEq (qmul P (qeps (n + B))) (qeps n) (qpow2-mul-eps B n) , tt

-- ── the outer increment, both orders ─────────────────────────────────────────────────────────────────────────────
chain-outer : (Q : UCFun) (h : QExpr → QExpr) (δ₂ : ℕ → ℕ) → HasDeriv (UCFun.f Q) h δ₂ → (J : ℕ) (X Y K d : QExpr) →
  inUnit X → inUnit Y → qclose (qsub Y X) qzero (qmul K d) → qclose (qsub Y X) qzero (qeps (δ₂ J)) →
  qclose (qsub Y X) qzero (qeps (UCFun.ω Q J)) →
  qclose (qsub (qsub (h Y) (h X)) (qmul (UCFun.f Q X) (qsub Y X))) qzero (qmul (qadd (qeps J) (qeps J)) (qmul K d))
chain-outer Q h δ₂ hh J X Y K d hX hY (l1 , l2) (u1 , u2) (v1 , v2) = go (qle-total X Y)
  where
  e = qeps J
  en : qle qzero e
  en = qeps-nonneg J
  qX = UCFun.f Q X
  qY = UCFun.f Q Y
  go : qle X Y ⊎ qle Y X →
    qclose (qsub (qsub (h Y) (h X)) (qmul qX (qsub Y X))) qzero (qmul (qadd e e) (qmul K d))
  go (inl hl) =
    lin env hs (1 ∷ 0 ∷ 2 ∷ 1 ∷ []) 0 0 (q₀ ⊟ pzero) ((q₁ ⊞ q₁) ⊠ (q₂ ⊠ q₃)) ps refl ,
    lin env hs (0 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 (⊟ ((q₁ ⊞ q₁) ⊠ (q₂ ⊠ q₃))) (q₀ ⊟ pzero) ps refl
    where
    eY = envR (Y ∷ X ∷ qeps (δ₂ J) ∷ K ∷ d ∷ [])
    hD : qle (qsub Y X) (qeps (δ₂ J))
    hD = lin eY (((q₀ ⊟ q₁) ⊟ pzero , q₂) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₁) q₂ (u1 , tt) refl
    YK : qle (qsub Y X) (qmul K d)
    YK = lin eY (((q₀ ⊟ q₁) ⊟ pzero , q₃ ⊠ q₄) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₁) (q₃ ⊠ q₄) (l1 , tt) refl
    D0 : qle qzero (qsub Y X)
    D0 = lin eY ((q₁ , q₀) ∷ []) (1 ∷ []) 0 0 pzero (q₀ ⊟ q₁) (hl , tt) refl
    A = hh J X Y hX hY hl hD
    C = centre (h Y) (h X) qX e Y X (fst A) (snd A)
    T = qsub (qsub (h Y) (h X)) (qmul qX (qsub Y X))
    env = envR (T ∷ e ∷ K ∷ d ∷ Y ∷ X ∷ [])
    hs = (q₀ ⊟ pzero , q₁ ⊠ (q₄ ⊟ q₅)) ∷ (⊟ (q₁ ⊠ (q₄ ⊟ q₅)) , q₀ ⊟ pzero) ∷
         ((q₄ ⊟ q₅) ⊠ q₁ , (q₂ ⊠ q₃) ⊠ q₁) ∷ (pzero , q₁ ⊠ (q₄ ⊟ q₅)) ∷ []
    ps : hypsOK env hs
    ps = fst C , snd C , qmul-le-mul-of-nonneg (qsub Y X) (qmul K d) e YK en ,
         qmul-nonneg e (qsub Y X) en D0 , tt
  go (inr hr) =
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 2 ∷ []) 0 0 (T ⊟ pzero) ((q₆ ⊞ q₆) ⊠ (q₇ ⊠ q₈)) ps refl ,
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 2 ∷ []) 0 0 (⊟ ((q₆ ⊞ q₆) ⊠ (q₇ ⊠ q₈))) (T ⊟ pzero) ps refl
    where
    eY = envR (Y ∷ X ∷ qeps (δ₂ J) ∷ K ∷ d ∷ qeps (UCFun.ω Q J) ∷ [])
    hD : qle (qsub X Y) (qeps (δ₂ J))
    hD = lin eY ((⊟ q₂ , (q₀ ⊟ q₁) ⊟ pzero) ∷ []) (1 ∷ []) 0 0 (q₁ ⊟ q₀) q₂ (u2 , tt) refl
    XK : qle (qsub X Y) (qmul K d)
    XK = lin eY ((⊟ (q₃ ⊠ q₄) , (q₀ ⊟ q₁) ⊟ pzero) ∷ []) (1 ∷ []) 0 0 (q₁ ⊟ q₀) (q₃ ⊠ q₄) (l2 , tt) refl
    W0 : qle qzero (qsub X Y)
    W0 = lin eY ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hr , tt) refl
    hc : qclose Y X (qeps (UCFun.ω Q J))
    hc = lin eY (((q₀ ⊟ q₁) ⊟ pzero , q₅) ∷ []) (1 ∷ []) 0 0 (q₀ ⊟ q₁) q₅ (v1 , tt) refl ,
         lin eY ((⊟ q₅ , (q₀ ⊟ q₁) ⊟ pzero) ∷ []) (1 ∷ []) 0 0 (⊟ q₅) (q₀ ⊟ q₁) (v2 , tt) refl
    Wq = UCFun.hω Q J Y X hY hX hc
    eq = envR (qY ∷ qX ∷ e ∷ [])
    hu : qclose (qsub qY qX) qzero e
    hu = lin eq (((q₀ ⊟ q₁) , q₂) ∷ []) (1 ∷ []) 0 0 ((q₀ ⊟ q₁) ⊟ pzero) q₂ (fst Wq , tt) refl ,
         lin eq ((⊟ q₂ , (q₀ ⊟ q₁)) ∷ []) (1 ∷ []) 0 0 (⊟ q₂) ((q₀ ⊟ q₁) ⊟ pzero) (snd Wq , tt) refl
    ew = envR (X ∷ Y ∷ [])
    hw : qclose (qsub X Y) qzero (qsub X Y)
    hw = lin ew ((q₁ , q₀) ∷ []) (0 ∷ []) 0 0 ((q₀ ⊟ q₁) ⊟ pzero) (q₀ ⊟ q₁) (hr , tt) refl ,
         lin ew ((q₁ , q₀) ∷ []) (2 ∷ []) 0 0 (⊟ (q₀ ⊟ q₁)) ((q₀ ⊟ q₁) ⊟ pzero) (hr , tt) refl
    Tm = qmul-close (qsub qY qX) (qsub X Y) e (qsub X Y) hu hw
    A = hh J Y X hY hX hr hD
    C = centre (h X) (h Y) qY e X Y (fst A) (snd A)
    -- atoms: h Y, h X, qY, qX, Y, X, e, K, d
    env = envR (h Y ∷ h X ∷ qY ∷ qX ∷ Y ∷ X ∷ e ∷ K ∷ d ∷ [])
    T = (q₀ ⊟ q₁) ⊟ (q₃ ⊠ (q₄ ⊟ q₅))
    C1 = (q₁ ⊟ q₀) ⊟ (q₂ ⊠ (q₅ ⊟ q₄))
    U = (q₂ ⊟ q₃) ⊠ (q₅ ⊟ q₄)
    eW = q₆ ⊠ (q₅ ⊟ q₄)
    hs = (C1 ⊟ pzero , eW) ∷ (⊟ eW , C1 ⊟ pzero) ∷ (U ⊟ pzero , eW) ∷ (⊟ eW , U ⊟ pzero) ∷
         ((q₅ ⊟ q₄) ⊠ q₆ , (q₇ ⊠ q₈) ⊠ q₆) ∷ []
    ps : hypsOK env hs
    ps = fst C , snd C , fst Tm , snd Tm , qmul-le-mul-of-nonneg (qsub X Y) (qmul K d) e XK en , tt

-- ── C2 ───────────────────────────────────────────────────────────────────────────────────────────────────────────
chain-rule : (P Q : UCFun) (g h : QExpr → QExpr) (δ₁ δ₂ : ℕ → ℕ) → HasDeriv (UCFun.f P) g δ₁ →
  HasDeriv (UCFun.f Q) h δ₂ → ((x : QExpr) → inUnit x → inUnit (g x)) →
  Σ ℕ (λ B → HasDeriv (λ x → qmul (UCFun.f Q (g x)) (UCFun.f P x)) (λ x → h (g x))
    (λ k → δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (UCFun.ω Q (k + 2 + B) + B))))
chain-rule P Q g h δ₁ δ₂ hg hh hmap = B , step
  where
  CP = ucf-bound P
  CQ = ucf-bound Q
  Cp Cq : QExpr
  Cp = fst CP
  Cq = fst CQ
  K = qadd Cp qone
  M = qadd (qadd K K) Cq
  B : ℕ
  B = fst (qexpr-bound M)
  Pw = qofInt (pow2 B)
  hM : qle M Pw
  hM = lin (envR (M ∷ Pw ∷ [])) ((q₀ ⊟ pzero , q₁) ∷ []) (1 ∷ []) 0 0 q₀ q₁ (fst (snd (qexpr-bound M)) , tt) refl
  ek = envR (Cp ∷ Cq ∷ Pw ∷ [])
  k0 : qle qzero K
  k0 = lin ek ((pzero , q₀) ∷ []) (1 ∷ []) 0 1 pzero (q₀ ⊞ pone) (fst (snd CP) , tt) refl
  kM : qle K Pw
  kM = lin ek ((pzero , q₀) ∷ (pzero , q₁) ∷ ((((q₀ ⊞ pone) ⊞ (q₀ ⊞ pone)) ⊞ q₁) , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 1
    (q₀ ⊞ pone) q₂ (fst (snd CP) , fst (snd CQ) , hM , tt) refl
  step : HasDeriv (λ x → qmul (UCFun.f Q (g x)) (UCFun.f P x)) (λ x → h (g x))
    (λ k → δ₁ (k + 2 + B) + (δ₂ (k + 2 + B) + (UCFun.ω Q (k + 2 + B) + B)))
  step k x y hx hy hxy hΔ =
    lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (((q₁ ⊠ q₂) ⊟ q₁₁) ⊠ q₃) q₀ ps refl ,
    lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ (((q₁ ⊠ q₂) ⊞ q₁₁) ⊠ q₃) ps refl
    where
    j = k + 2 + B
    δk = δ₁ j + (δ₂ j + (UCFun.ω Q j + B))
    e1 = qle-trans (qsub y x) (qeps δk) (qeps (δ₁ j)) hΔ
      (rc-qeps-anti {δ₁ j} {δk} (≤-+-r (δ₁ j) (δ₂ j + (UCFun.ω Q j + B))))
    e2 = qle-trans (qsub y x) (qeps δk) (qeps (δ₂ j + B)) hΔ
      (rc-qeps-anti {δ₂ j + B} {δk} (≤-trans (+-mono-l (δ₂ j) (≤-+-l (UCFun.ω Q j) B))
        (≤-+-l (δ₁ j) (δ₂ j + (UCFun.ω Q j + B)))))
    e3 = qle-trans (qsub y x) (qeps δk) (qeps (UCFun.ω Q j + B)) hΔ
      (rc-qeps-anti {UCFun.ω Q j + B} {δk} (≤-trans (≤-+-l (δ₂ j) (UCFun.ω Q j + B))
        (≤-+-l (δ₁ j) (δ₂ j + (UCFun.ω Q j + B)))))
    d : QExpr
    d = qsub y x
    d0 : qle qzero d
    d0 = lin (envR (x ∷ y ∷ [])) ((q₀ , q₁) ∷ []) (1 ∷ []) 0 0 pzero (q₁ ⊟ q₀) (hxy , tt) refl
    e = qeps j
    ej1 : qle e qone
    ej1 = qle-trans (qeps j) (qeps 0) qone (rc-qeps-anti {zero} {j} z≤n) e0-le
    hX = hmap x hx
    hY = hmap y hy
    px = UCFun.f P x
    qX = UCFun.f Q (g x)
    A = hg j x y hx hy hxy e1
    tg = centre (g y) (g x) px e y x (fst A) (snd A)
    lg = size (g y) (g x) px e y x Cp (fst A) (snd A) (snd (snd CP) x hx) ej1 d0
    Dv = qsub (g y) (g x)
    s2 = lip-small Dv K d B (δ₂ j) lg k0 kM d0 e2
    s3 = lip-small Dv K d B (UCFun.ω Q j) lg k0 kM d0 e3
    Ot = chain-outer Q h δ₂ hh j (g x) (g y) K d hX hY lg s2 s3
    Tq = qmul-close qX (qsub Dv (qmul px d)) Cq (qmul e d) (snd (snd CQ) (g x) hX) tg
    ed0 = qmul-nonneg e d (qeps-nonneg j) d0
    r2 = qmul-le-mul-of-nonneg M Pw (qmul e d) hM ed0
    r4 = qmul-le-mul-of-nonneg (qmul Pw e) (qeps (k + 2)) d
      (qle-of-qEq (qmul Pw e) (qeps (k + 2)) (qpow2-mul-eps B (k + 2))) d0
    r5 = qmul-le-mul-of-nonneg (qeps (k + 2)) (qeps k) d (qeps-le-add k 2) d0
    -- the exact decomposition of the increment of h ∘ g (7 atoms, ring)
    ie = envR (h (g y) ∷ h (g x) ∷ qX ∷ g y ∷ g x ∷ px ∷ d ∷ [])
    sumE = (((q₀ ⊟ q₁) ⊟ (q₂ ⊠ (q₃ ⊟ q₄))) ⊞ (q₂ ⊠ ((q₃ ⊟ q₄) ⊟ (q₅ ⊠ q₆)))) ⊞ ((q₂ ⊠ q₅) ⊠ q₆)
    ident = qring ie (q₀ ⊟ q₁) sumE refl
    Sv = qsub (h (g y)) (h (g x))
    Ov = qsub (qsub (h (g y)) (h (g x))) (qmul qX Dv)
    Rv = qmul qX (qsub Dv (qmul px d))
    SUMv = qadd (qadd Ov Rv) (qmul (qmul qX px) d)
    -- atoms (opaque): S, qX, px, d, O, R, ε_j, K, Cq, 2^B, ε_{k+2}, ε_k
    env = envR (Sv ∷ qX ∷ px ∷ d ∷ Ov ∷ Rv ∷ e ∷ K ∷ Cq ∷ Pw ∷ qeps (k + 2) ∷ qeps k ∷ [])
    eD = q₆ ⊠ q₃
    MP = (q₇ ⊞ q₇) ⊞ q₈
    SUM = (q₄ ⊞ q₅) ⊞ ((q₁ ⊠ q₂) ⊠ q₃)
    hs = (q₄ ⊟ pzero , (q₆ ⊞ q₆) ⊠ (q₇ ⊠ q₃)) ∷ (⊟ ((q₆ ⊞ q₆) ⊠ (q₇ ⊠ q₃)) , q₄ ⊟ pzero) ∷
         (q₅ ⊟ pzero , q₈ ⊠ eD) ∷ (⊟ (q₈ ⊠ eD) , q₅ ⊟ pzero) ∷
         (MP ⊠ eD , q₉ ⊠ eD) ∷ ((q₉ ⊠ q₆) ⊠ q₃ , q₁₀ ⊠ q₃) ∷ (q₁₀ ⊠ q₃ , q₁₁ ⊠ q₃) ∷
         (q₀ , SUM) ∷ (SUM , q₀) ∷ []
    ps : hypsOK env hs
    ps = fst Ot , snd Ot , fst Tq , snd Tq , r2 , r4 , r5 ,
         qle-of-qEq Sv SUMv ident , qle-of-qEq SUMv Sv (qEq-symm Sv SUMv ident) , tt
