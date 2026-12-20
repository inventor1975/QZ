-- VR.Numbers.RealsIVT — the intermediate value theorem for every uniformly continuous act (curator 2026-12-16
-- 19:13 «идём дальше»). Twin of ../VR/VRCycle/VR/Numbers/RealsIVT.lean. A function is an act: f on rationals with
-- rational values and its modulus of uniform continuity on [0,1] in hand. f(0) ≤ 0 ≤ f(1) ⇒ bisection gives a real
-- c ∈ [0,1] with f(c) ≈ 0 — exactly: the sign of f at a rational is decidable. Not claimed: the same when the values at
-- rationals are reals (there the sign test is LPO). No `with` on symbolic case splits (RealsUncountable, measured).
-- The linear steps are checked Farkas certificates. --safe --without-K, no postulates.
module VR.Numbers.RealsIVT where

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
open import VR.Numbers.RealsUncountable using (flip-le)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

inUnit : QExpr → Set
inUnit x = qle qzero x × qle x qone

-- A uniformly continuous function on [0,1], as an act: values on rationals, modulus in hand.
record UCFun : Set where
  field
    f : QExpr → QExpr
    ω : ℕ → ℕ
    hω : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps (ω k)) → qclose (f x) (f y) (qeps k)

pickP : {P A : Set} → Dec P → A → A → A
pickP (yes _) u v = u
pickP (no _) u v = v

pick-casesP : {P A : Set} (d : Dec P) (u v : A) → (P × (pickP d u v ≡ u)) ⊎ ((¬ P) × (pickP d u v ≡ v))
pick-casesP (yes p) u v = inl (p , refl)
pick-casesP (no p) u v = inr (p , refl)

-- The two possible steps of the lower end, checked once on variables.
bis-right : (a e1 en : QExpr) → qle (qadd e1 e1) en → qle qzero e1 →
  qle a (qadd a e1) × qle (qadd (qadd a e1) e1) (qadd a en)
bis-right a e1 en h2 h0 =
  lin env hs (0 ∷ 1 ∷ []) 0 0 q₀ (q₀ ⊞ q₁) (h2 , h0 , tt) refl ,
  lin env hs (1 ∷ 0 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊞ q₁) (q₀ ⊞ q₂) (h2 , h0 , tt) refl
  where
  env = envR (a ∷ e1 ∷ en ∷ [])
  hs = (q₁ ⊞ q₁ , q₂) ∷ (pzero , q₁) ∷ []

bis-left : (a e1 en : QExpr) → qle (qadd e1 e1) en → qle qzero e1 → qle a a × qle (qadd a e1) (qadd a en)
bis-left a e1 en h2 h0 =
  qle-refl a , lin (envR (a ∷ e1 ∷ en ∷ [])) ((q₁ ⊞ q₁ , q₂) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₁) (q₀ ⊞ q₂)
    (h2 , h0 , tt) refl

module UC (F : UCFun) where
  open UCFun F

  -- f on a real of [0,1].
  onR : (x : RExpr) → ((n : ℕ) → inUnit (seq x n)) → RExpr
  onR x hx = rexpr (λ n → f (seq x n)) (λ k → fst (cauchy x (ω k)) , λ m n hm hn →
    hω k (seq x m) (seq x n) (hx m) (hx n) (snd (cauchy x (ω k)) m n hm hn))

  mid : QExpr → ℕ → QExpr
  mid a n = qadd a (qeps (suc n))

  -- One bisection step on [a, b] of width ε_n.
  stp : QExpr → QExpr → ℕ → QExpr × QExpr
  stp a b n = pickP (qle-dec (f (mid a n)) qzero) (mid a n , b) (a , mid a n)

  bis : ℕ → QExpr × QExpr
  bis zero = qzero , qone
  bis (suc n) = stp (fst (bis n)) (snd (bis n)) n

  lo hi : ℕ → QExpr
  lo n = fst (bis n)
  hi n = snd (bis n)

  StepCase : ℕ → Set
  StepCase n = (qle (f (mid (lo n) n)) qzero × (bis (suc n) ≡ (mid (lo n) n , hi n)))
    ⊎ ((¬ qle (f (mid (lo n) n)) qzero) × (bis (suc n) ≡ (lo n , mid (lo n) n)))

  step-cases : (n : ℕ) → StepCase n
  step-cases n = pick-casesP (qle-dec (f (mid (lo n) n)) qzero) (mid (lo n) n , hi n) (lo n , mid (lo n) n)

  half : (n : ℕ) → qle (qadd (qeps (suc n)) (qeps (suc n))) (qeps n)
  half n = qle-of-qEq (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) (qeps-succ-add n)

  half' : (n : ℕ) → qle (qeps n) (qadd (qeps (suc n)) (qeps (suc n)))
  half' n = qle-of-qEq (qeps n) (qadd (qeps (suc n)) (qeps (suc n)))
    (qEq-symm (qadd (qeps (suc n)) (qeps (suc n))) (qeps n) (qeps-succ-add n))

  StepP : ℕ → QExpr → Set
  StepP n c = qle (lo n) c × qle (qadd c (qeps (suc n))) (qadd (lo n) (qeps n))

  step-gen : (n : ℕ) → StepCase n → StepP n (lo (suc n))
  step-gen n (inl (_ , e)) = subst (StepP n) (sym (cong fst e))
    (bis-right (lo n) (qeps (suc n)) (qeps n) (half n) (qeps-nonneg (suc n)))
  step-gen n (inr (_ , e)) = subst (StepP n) (sym (cong fst e))
    (bis-left (lo n) (qeps (suc n)) (qeps n) (half n) (qeps-nonneg (suc n)))

  step-le : (n : ℕ) → StepP n (lo (suc n))
  step-le n = step-gen n (step-cases n)

  NestP : ℕ → ℕ → Set
  NestP n m = qle (lo n) (lo m) × qle (qadd (lo m) (qeps m)) (qadd (lo n) (qeps n))

  nest-step : (n m : ℕ) → NestP n m → NestP n (suc m)
  nest-step n m h =
    qle-trans (lo n) (lo m) (lo (suc m)) (fst h) (fst (step-le m)) ,
    qle-trans (qadd (lo (suc m)) (qeps (suc m))) (qadd (lo m) (qeps m)) (qadd (lo n) (qeps n)) (snd (step-le m)) (snd h)

  plus : ℕ → ℕ → ℕ
  plus n zero = n
  plus n (suc d) = suc (plus n d)

  nest-d : (n d : ℕ) → NestP n (plus n d)
  nest-d n zero = qle-refl (lo n) , qle-refl (qadd (lo n) (qeps n))
  nest-d n (suc d) = nest-step n (plus n d) (nest-d n d)

  plus-zero : (d : ℕ) → plus zero d ≡ d
  plus-zero zero = refl
  plus-zero (suc d) = cong suc (plus-zero d)

  plus-suc : (n d : ℕ) → plus (suc n) d ≡ suc (plus n d)
  plus-suc n zero = refl
  plus-suc n (suc d) = cong suc (plus-suc n d)

  le-plus : {n m : ℕ} → n ≤ m → Σ ℕ (λ d → plus n d ≡ m)
  le-plus {zero} {m} z≤n = m , plus-zero m
  le-plus {suc n} {suc m} (s≤s h) = fst (le-plus h) , trans (plus-suc n (fst (le-plus h))) (cong suc (snd (le-plus h)))

  nest : {n m : ℕ} → n ≤ m → NestP n m
  nest {n} h = subst (NestP n) (snd (le-plus h)) (nest-d n (fst (le-plus h)))

  close-in : (k m n : ℕ) → k ≤ m → k ≤ n → qclose (lo m) (lo n) (qeps k)
  close-in k m n hm hn =
    lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ q₁) q₅ ps refl ,
    lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₅) (q₀ ⊟ q₁) ps refl
    where
    env = envR (lo m ∷ lo n ∷ lo k ∷ qeps m ∷ qeps n ∷ qeps k ∷ [])
    hs = (q₂ , q₀) ∷ (q₀ ⊞ q₃ , q₂ ⊞ q₅) ∷ (q₂ , q₁) ∷ (q₁ ⊞ q₄ , q₂ ⊞ q₅) ∷ (pzero , q₃) ∷ (pzero , q₄) ∷ []
    ps = fst (nest hm) , snd (nest hm) , fst (nest hn) , snd (nest hn) , qeps-nonneg m , qeps-nonneg n , tt

  -- The root, one act: the lower ends of the bisection.
  root : RExpr
  root = rexpr lo (λ k → k , λ m n hm hn → close-in k m n hm hn)

  e0-le : qle (qeps zero) qone
  e0-le = qle-of-qEq (qeps zero) qone qeps-zero

  lo-unit : (m : ℕ) → inUnit (lo m)
  lo-unit m = fst (nest {zero} {m} z≤n) ,
    lin (envR (lo m ∷ qeps m ∷ qeps zero ∷ [])) ((q₀ ⊞ q₁ , pzero ⊞ q₂) ∷ (pzero , q₁) ∷ (q₂ , pone) ∷ [])
      (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₀ pone (snd (nest {zero} {m} z≤n) , qeps-nonneg m , e0-le , tt) refl

  -- The bisection invariant: f(lo) ≤ 0 ≤ f(hi) and hi = lo + ε_n.
  InvP : QExpr × QExpr → ℕ → Set
  InvP p n = qle (f (fst p)) qzero × qle qzero (f (snd p)) × qle (snd p) (qadd (fst p) (qeps n)) ×
    qle (qadd (fst p) (qeps n)) (snd p)

  inv-gen : (n : ℕ) → InvP (bis n) n → StepCase n → InvP (bis (suc n)) (suc n)
  inv-gen n (a1 , a2 , a3 , a4) (inl (hq , e)) = subst (λ p → InvP p (suc n)) (sym e)
    (hq , a2 ,
     lin env ((q₁ , q₀ ⊞ q₃) ∷ (q₃ , q₂ ⊞ q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₁ ((q₀ ⊞ q₂) ⊞ q₂) (a3 , half' n , tt) refl ,
     lin env ((q₀ ⊞ q₃ , q₁) ∷ (q₂ ⊞ q₂ , q₃) ∷ []) (1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₂) ⊞ q₂) q₁ (a4 , half n , tt) refl)
    where env = envR (lo n ∷ hi n ∷ qeps (suc n) ∷ qeps n ∷ [])
  inv-gen n (a1 , a2 , a3 , a4) (inr (hq , e)) = subst (λ p → InvP p (suc n)) (sym e)
    (a1 , flip-le {f (mid (lo n) n)} {qzero} hq (qle-total (f (mid (lo n) n)) qzero) ,
     qle-refl (mid (lo n) n) , qle-refl (mid (lo n) n))

  inv : qle (f qzero) qzero → qle qzero (f qone) → (n : ℕ) → InvP (bis n) n
  inv h0 h1 zero = h0 , h1 ,
    lin env ((pone , q₀) ∷ (q₀ , pone) ∷ []) (1 ∷ 0 ∷ []) 0 0 pone (pzero ⊞ q₀) (e0-ge , e0-le , tt) refl ,
    lin env ((pone , q₀) ∷ (q₀ , pone) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pzero ⊞ q₀) pone (e0-ge , e0-le , tt) refl
    where
    env = envR (qeps zero ∷ [])
    e0-ge : qle qone (qeps zero)
    e0-ge = qle-of-qEq qone (qeps zero) (qEq-symm (qeps zero) qone qeps-zero)
  inv h0 h1 (suc n) = inv-gen n (inv h0 h1 n) (step-cases n)

  hi-unit : qle (f qzero) qzero → qle qzero (f qone) → (n : ℕ) → inUnit (hi n)
  hi-unit h0 h1 n =
    lin env ((pzero , q₀) ∷ (q₀ ⊞ q₂ , q₁) ∷ (pzero , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero q₁
      (fst (lo-unit n) , snd (snd (snd (inv h0 h1 n))) , qeps-nonneg n , tt) refl ,
    lin env ((q₁ , q₀ ⊞ q₂) ∷ (q₀ ⊞ q₂ , pzero ⊞ q₃) ∷ (q₃ , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₁ pone
      (fst (snd (snd (inv h0 h1 n))) , snd (nest {zero} {n} z≤n) , e0-le , tt) refl
    where env = envR (lo n ∷ hi n ∷ qeps n ∷ qeps zero ∷ [])

  -- f(root) ≈ 0.
  root-zero : (h0 : qle (f qzero) qzero) (h1 : qle qzero (f qone)) → rEq (onR root lo-unit) rzero
  root-zero h0 h1 k = ω k , go
    where
    go : (n : ℕ) → ω k ≤ n → qclose (f (lo n)) qzero (qeps k)
    go n hn =
      lin env2 hs2 (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊟ pzero) q₂ ps2 refl ,
      lin env2 hs2 (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₂) (q₀ ⊟ pzero) ps2 refl
      where
      I = inv h0 h1 n
      env1 = envR (lo n ∷ hi n ∷ qeps n ∷ qeps (ω k) ∷ [])
      hs1 = (q₁ , q₀ ⊞ q₂) ∷ (q₀ ⊞ q₂ , q₁) ∷ (pzero , q₂) ∷ (q₂ , q₃) ∷ []
      ps1 = fst (snd (snd I)) , snd (snd (snd I)) , qeps-nonneg n , rc-qeps-anti hn , tt
      hc : qclose (lo n) (hi n) (qeps (ω k))
      hc = lin env1 hs1 (0 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 (q₀ ⊟ q₁) q₃ ps1 refl ,
           lin env1 hs1 (1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (⊟ q₃) (q₀ ⊟ q₁) ps1 refl
      hf : qle (qneg (qeps k)) (qsub (f (lo n)) (f (hi n)))
      hf = snd (hω k (lo n) (hi n) (lo-unit n) (hi-unit h0 h1 n) hc)
      env2 = envR (f (lo n) ∷ f (hi n) ∷ qeps k ∷ [])
      hs2 = (q₀ , pzero) ∷ (pzero , q₁) ∷ (pzero , q₂) ∷ (⊟ q₂ , q₀ ⊟ q₁) ∷ []
      ps2 = fst I , fst (snd I) , qeps-nonneg k , hf , tt

open UC public

-- The intermediate value theorem for every uniformly continuous act on [0,1].
ivt : (F : UCFun) → qle (UCFun.f F qzero) qzero → qle qzero (UCFun.f F qone) →
  Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR F c hc) rzero))
ivt F h0 h1 = root F , lo-unit F , root-zero F h0 h1

-- Non-vacuity: f x = x − 1/2.
halfShift : UCFun
halfShift = record { f = λ x → qsub x (qeps 1) ; ω = λ k → k ; hω = hw }
  where
  hw : (k : ℕ) (x y : QExpr) → inUnit x → inUnit y → qclose x y (qeps k) →
    qclose (qsub x (qeps 1)) (qsub y (qeps 1)) (qeps k)
  hw k x y _ _ h =
    lin env hs (1 ∷ 0 ∷ []) 0 0 ((q₀ ⊟ q₂) ⊟ (q₁ ⊟ q₂)) q₃ (fst h , snd h , tt) refl ,
    lin env hs (0 ∷ 1 ∷ []) 0 0 (⊟ q₃) ((q₀ ⊟ q₂) ⊟ (q₁ ⊟ q₂)) (fst h , snd h , tt) refl
    where
    env = envR (x ∷ y ∷ qeps 1 ∷ qeps k ∷ [])
    hs = (q₀ ⊟ q₁ , q₃) ∷ (⊟ q₃ , q₀ ⊟ q₁) ∷ []

halfShift-root : Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR halfShift c hc) rzero))
halfShift-root = ivt halfShift
  (lin (envR (qeps 1 ∷ [])) ((pzero , q₀) ∷ []) (1 ∷ []) 0 0 (pzero ⊟ q₀) pzero (qeps-nonneg 1 , tt) refl)
  (lin (envR (qeps 1 ∷ qeps zero ∷ [])) ((q₀ ⊞ q₀ , q₁) ∷ (q₁ , pone) ∷ (pzero , q₀) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0
    pzero (pone ⊟ q₀)
    (qle-of-qEq (qadd (qeps 1) (qeps 1)) (qeps zero) (qeps-succ-add 0) ,
     qle-of-qEq (qeps zero) qone qeps-zero , qeps-nonneg 1 , tt) refl)
