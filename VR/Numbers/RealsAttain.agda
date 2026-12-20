-- VR.Numbers.RealsAttain — attaining the maximum costs LLPO (curator 2026-12-18 13:00 «берем все, что идет нашим
-- курсом»). Twin of ../VR/VRCycle/VR/Numbers/RealsAttain.lean.
--   hump α β     tents of slope 1 on the bands [1/4 + ε_{j+3}, 1/4 + ε_{j+2}] for α j = true, and their mirror
--                x ↦ 1 − x for β j = true; a finite maximum of rationals at each rational (the fuel), a UCFun, ω k = k
--   peak-l/-r    the value ε_{t+4} at the peak 1/4 + 3·ε_{t+4} (and at its mirror)
--   clu-near-half  at least 1/2 − 1/64: only the band 0 reaches, below 1/64
--   llpo-of-dominate  every act has a real c ∈ [0,1] above all its rational values ⇒ LLPO (two-row form)
--   llpo-of-attain    every act attains its supremum (f(c) = S, RealsMax) ⇒ LLPO
--   llpo-of-llpo1, llpo1-of-llpo, llpo1-of-attain   the one-row and the two-row LLPO are the same (§7, addendum 39)
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 38 (23edb0d).
-- Not claimed: the converse; that VR refutes attainment (VR is consistent with classical logic).
-- CHANGED from Lean: the fuel is the bound of intExpr-bound (a Σ here, data), not O_inv of the denominator's
-- representation; index arithmetic is written with suc and RealsMax's plus; a Boolean case is a helper on Bool.
-- Linear steps are checked Farkas certificates, written by tools/gen/vrgen.py from tools/gen/RealsAttain.agda.in.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module VR.Numbers.RealsAttain where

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
open import VR.Numbers.RealsUncountable using (flip-le)
open import VR.Numbers.RealsIVT using (inUnit; UCFun; onR)
open import VR.Numbers.RealsMax using (qmx; qmx-cases; qmx-ge-l; qmx-ge-r; qmx-le; plus; plus-zero; plus-suc; e0-le; module MX)

open OCRN qocr using () renaming (le-of-cert to lin)
open OCRN intocr using () renaming (le-of-cert to ilin)
open UCFun

-- ═══ §1. One-Lipschitz acts ═══

Lip1 : (QExpr → QExpr) → Set
Lip1 g = (x y e : QExpr) → qclose x y e → qclose (g x) (g y) e

lip1-const : (c : QExpr) → Lip1 (λ _ → c)
lip1-const c x y e (h1 , h2) =
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 1 0 (padd (atom 0) (pneg (atom 0))) (atom 3) ((h1) , (h2) , tt) refl) ,
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 1 0 (pneg (atom 3)) (padd (atom 0) (pneg (atom 0))) ((h1) , (h2) , tt) refl)

lip1-sub-r : (c : QExpr) → Lip1 (λ x → qsub x c)
lip1-sub-r c x y e (h1 , h2) =
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 2) (pneg (atom 0))))) (atom 3) ((h1) , (h2) , tt) refl) ,
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg (atom 3)) (padd (padd (atom 1) (pneg (atom 0))) (pneg (padd (atom 2) (pneg (atom 0))))) ((h1) , (h2) , tt) refl)

lip1-sub-l : (c : QExpr) → Lip1 (λ x → qsub c x)
lip1-sub-l c x y e (h1 , h2) =
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 0) (pneg (atom 2))))) (atom 3) ((h1) , (h2) , tt) refl) ,
  (lin (envR ((c) ∷ (x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 3)) ∷ ((pneg (atom 3)) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (pneg (atom 3)) (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 0) (pneg (atom 2))))) ((h1) , (h2) , tt) refl)

lip1-neg : Lip1 qneg
lip1-neg x y e (h1 , h2) =
  (lin (envR ((x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (0 ∷ 1 ∷ []) 0 0 (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) (atom 2) ((h1) , (h2) , tt) refl) ,
  (lin (envR ((x) ∷ (y) ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((pneg (atom 2)) , (padd (atom 0) (pneg (atom 1)))) ∷ []) (1 ∷ 0 ∷ []) 0 0 (pneg (atom 2)) (padd (pneg (atom 0)) (pneg (pneg (atom 1)))) ((h1) , (h2) , tt) refl)

Case : QExpr → QExpr → Set
Case a b = (qle a b × (qmx a b ≡ b)) ⊎ ((¬ qle a b) × (qmx a b ≡ a))

nle-flip : (x y : QExpr) → ¬ qle x y → qle y x
nle-flip x y h = flip-le {x} {y} h (qle-total x y)

close-qmx-aux : (a a' b b' e : QExpr) → qclose a a' e → qclose b b' e → Case a b → Case a' b' →
  qclose (qmx a b) (qmx a' b') e
close-qmx-aux a a' b b' e ha hb (inl (h , e1)) (inl (h' , e2)) =
  subst (λ u → qclose u (qmx a' b') e) (sym e1) (subst (λ v → qclose b v e) (sym e2) hb)
close-qmx-aux a a' b b' e (a1 , a2) (b1 , b2) (inl (h , e1)) (inr (h' , e2)) =
  subst (λ u → qclose u (qmx a' b') e) (sym e1) (subst (λ v → qclose b v e) (sym e2)
    ((lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ []) (0 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 1))) (atom 4) ((a1) , (a2) , (b1) , (b2) , (h) , (nle-flip a' b' h') , tt) refl) ,
     (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 2) (pneg (atom 1))) ((a1) , (a2) , (b1) , (b2) , (h) , (nle-flip a' b' h') , tt) refl)))
close-qmx-aux a a' b b' e (a1 , a2) (b1 , b2) (inr (h , e1)) (inl (h' , e2)) =
  subst (λ u → qclose u (qmx a' b') e) (sym e1) (subst (λ v → qclose a v e) (sym e2)
    ((lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 3))) (atom 4) ((a1) , (a2) , (b1) , (b2) , (nle-flip a b h) , (h') , tt) refl) ,
     (lin (envR ((a) ∷ (a') ∷ (b) ∷ (b') ∷ (e) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 1) , (atom 3)) ∷ []) (0 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 3))) ((a1) , (a2) , (b1) , (b2) , (nle-flip a b h) , (h') , tt) refl)))
close-qmx-aux a a' b b' e ha hb (inr (h , e1)) (inr (h' , e2)) =
  subst (λ u → qclose u (qmx a' b') e) (sym e1) (subst (λ v → qclose a v e) (sym e2) ha)

close-qmx : (a a' b b' e : QExpr) → qclose a a' e → qclose b b' e → qclose (qmx a b) (qmx a' b') e
close-qmx a a' b b' e ha hb = close-qmx-aux a a' b b' e ha hb (qmx-cases a b) (qmx-cases a' b')

lip1-qmx : (g h : QExpr → QExpr) → Lip1 g → Lip1 h → Lip1 (λ x → qmx (g x) (h x))
lip1-qmx g h hg hh x y e c = close-qmx (g x) (g y) (h x) (h y) e (hg x y e c) (hh x y e c)

lip1-comp : (g h : QExpr → QExpr) → Lip1 g → Lip1 h → Lip1 (λ x → g (h x))
lip1-comp g h hg hh x y e c = hg (h x) (h y) e (hh x y e c)

-- The smaller of two rationals.
qmn : QExpr → QExpr → QExpr
qmn x y = qneg (qmx (qneg x) (qneg y))

qmn-le-l : (x y : QExpr) → qle (qmn x y) x
qmn-le-l x y = (lin (envR ((x) ∷ (qmx (qneg x) (qneg y)) ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((qmx-ge-l (qneg x) (qneg y)) , tt) refl)

qmn-le-r : (x y : QExpr) → qle (qmn x y) y
qmn-le-r x y = (lin (envR ((y) ∷ (qmx (qneg x) (qneg y)) ∷ [])) (((pneg (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (atom 0) ((qmx-ge-r (qneg x) (qneg y)) , tt) refl)

qmn-ge : (x y z : QExpr) → qle z x → qle z y → qle z (qmn x y)
qmn-ge x y z hx hy = (lin (envR ((z) ∷ (qmx (qneg x) (qneg y)) ∷ [])) (((atom 1) , (pneg (atom 0))) ∷ []) (1 ∷ []) 0 0 (atom 0) (pneg (atom 1)) ((h) , tt) refl)
  where
  h : qle (qmx (qneg x) (qneg y)) (qneg z)
  h = qmx-le (qneg x) (qneg y) (qneg z) (lin (envR ((x) ∷ (z) ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (pneg (atom 1)) ((hx) , tt) refl) (lin (envR ((y) ∷ (z) ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (pneg (atom 1)) ((hy) , tt) refl)

lip1-qmn : (g h : QExpr → QExpr) → Lip1 g → Lip1 h → Lip1 (λ x → qmn (g x) (h x))
lip1-qmn g h hg hh = lip1-comp qneg (λ x → qmx (qneg (g x)) (qneg (h x))) lip1-neg
  (lip1-qmx (λ x → qneg (g x)) (λ x → qneg (h x)) (lip1-comp qneg g lip1-neg hg) (lip1-comp qneg h lip1-neg hh))

-- ═══ §2. The tents and their finite maximum ═══

lo hi : ℕ → QExpr
lo j = qadd (qeps 2) (qeps (suc (suc (suc j))))
hi j = qadd (qeps 2) (qeps (suc (suc j)))

mnj : ℕ → QExpr → QExpr
mnj j x = qmn (qsub x (lo j)) (qsub (hi j) x)

tent : ℕ → QExpr → QExpr
tent j x = qmx qzero (mnj j x)

sel : Bool → QExpr → QExpr
sel true t = t
sel false t = qzero

term : (ℕ → Bool) → ℕ → QExpr → QExpr
term b j x = sel (b j) (tent j x)

cmax : (ℕ → Bool) → ℕ → QExpr → QExpr
cmax b zero x = qzero
cmax b (suc N) x = qmx (cmax b N x) (term b N x)

term-t : (b : ℕ → Bool) (j : ℕ) (x : QExpr) → b j ≡ true → term b j x ≡ tent j x
term-t b j x h = cong (λ c → sel c (tent j x)) h

lip1-tent : (j : ℕ) → Lip1 (tent j)
lip1-tent j = lip1-qmx (λ _ → qzero) (λ x → qmn (qsub x (lo j)) (qsub (hi j) x)) (lip1-const qzero)
  (lip1-qmn (λ x → qsub x (lo j)) (λ x → qsub (hi j) x) (lip1-sub-r (lo j)) (lip1-sub-l (hi j)))

lip1-sel : (j : ℕ) (c : Bool) → Lip1 (λ x → sel c (tent j x))
lip1-sel j true = lip1-tent j
lip1-sel j false = lip1-const qzero

lip1-term : (b : ℕ → Bool) (j : ℕ) → Lip1 (term b j)
lip1-term b j = lip1-sel j (b j)

lip1-cmax : (b : ℕ → Bool) (N : ℕ) → Lip1 (cmax b N)
lip1-cmax b zero = lip1-const qzero
lip1-cmax b (suc N) = lip1-qmx (cmax b N) (term b N) (lip1-cmax b N) (lip1-term b N)

tent-nonneg : (j : ℕ) (x : QExpr) → qle qzero (tent j x)
tent-nonneg j x = qmx-ge-l qzero (mnj j x)

sel-nonneg : (j : ℕ) (x : QExpr) (c : Bool) → qle qzero (sel c (tent j x))
sel-nonneg j x true = tent-nonneg j x
sel-nonneg j x false = qle-refl qzero

cmax-nonneg : (b : ℕ → Bool) (x : QExpr) (N : ℕ) → qle qzero (cmax b N x)
cmax-nonneg b x zero = qle-refl qzero
cmax-nonneg b x (suc N) = qle-trans qzero (cmax b N x) (cmax b (suc N) x) (cmax-nonneg b x N) (qmx-ge-l (cmax b N x) (term b N x))

-- ═══ §3. The fuel: past it, no band reaches the point ═══

fuel : QExpr → ℕ
fuel q = fst (intExpr-bound (den q))

den-le-fuel : (q : QExpr) → intLe (den q) (pow2 (fuel q))
den-le-fuel q = fst (snd (intExpr-bound (den q)))

pow2-mono : (F i : ℕ) → intLe (pow2 F) (pow2 (plus F i))
pow2-mono F zero = intLe-refl (pow2 F)
pow2-mono F (suc i) =
  (ilin (envI ((pow2 F) ∷ (pow2 (plus F i)) ∷ (pow2 (suc (plus F i))) ∷ [])) (((atom 0) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 2)) ∷ ((padd pzero pone) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 1 (atom 0) (atom 2) ((pow2-mono F i) , (intLe-of-intEq (iadd (pow2 (plus F i)) (pow2 (plus F i))) (pow2 (suc (plus F i))) (intEq-symm (pow2 (suc (plus F i))) (iadd (pow2 (plus F i)) (pow2 (plus F i))) (pow2-succ (plus F i)))) , (pow2-pos (plus F i)) , tt) refl)

four : intLe (pow2 2) (iadd (iadd oneI oneI) (iadd oneI oneI))
four = (ilin (envI ((pow2 2) ∷ (pow2 1) ∷ (pow2 zero) ∷ [])) (((atom 0) , (padd (atom 1) (atom 1))) ∷ ((atom 1) , (padd (atom 2) (atom 2))) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 2 ∷ 4 ∷ []) 0 0 (atom 0) (padd (padd pone pone) (padd pone pone)) ((intLe-of-intEq (pow2 2) (iadd (pow2 1) (pow2 1)) (pow2-succ 1)) , (intLe-of-intEq (pow2 1) (iadd (pow2 zero) (pow2 zero)) (pow2-succ zero)) , (intLe-refl oneI) , tt) refl)

past-go : (x : QExpr) (i : ℕ) → Dec (qle x (qeps 2)) → qle x (qeps 2) ⊎ qle (hi (plus (fuel x) i)) x
past-go x i (yes h) = inl h
past-go x i (no h) = inr
  (ilin (envI ((num x) ∷ (den x) ∷ (pow2 2) ∷ (pow2 (suc (suc (plus (fuel x) i)))) ∷ (pow2 (suc (plus (fuel x) i))) ∷ (pow2 (plus (fuel x) i)) ∷ (pow2 (fuel x)) ∷ [])) (((pmul (padd (pmul pone (atom 1)) pone) (atom 3)) , (pmul (pmul (atom 0) (atom 2)) (atom 3))) ∷ ((atom 1) , (atom 6)) ∷ ((atom 6) , (atom 5)) ∷ ((padd (atom 4) (atom 4)) , (atom 3)) ∷ ((padd (atom 5) (atom 5)) , (atom 4)) ∷ ((pmul (atom 2) (atom 1)) , (pmul (padd (padd pone pone) (padd pone pone)) (atom 1))) ∷ []) (1 ∷ 4 ∷ 4 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 (pmul (padd (pmul pone (atom 3)) (pmul pone (atom 2))) (atom 1)) (pmul (atom 0) (pmul (atom 2) (atom 3))) ((m) , (den-le-fuel x) , (pow2-mono (fuel x) i) , (intLe-of-intEq (iadd P1' P1') P' (intEq-symm P' (iadd P1' P1') (pow2-succ (suc (plus (fuel x) i))))) , (intLe-of-intEq (iadd Pi' Pi') P1' (intEq-symm P1' (iadd Pi' Pi') (pow2-succ (plus (fuel x) i)))) , (f4d) , tt) refl)
  where
  P' P1' Pi' : IntExpr
  P' = pow2 (suc (suc (plus (fuel x) i)))
  P1' = pow2 (suc (plus (fuel x) i))
  Pi' = pow2 (plus (fuel x) i)
  tot : intLe (imul oneI (den x)) (imul (num x) (pow2 2)) ⊎ intLe (imul (num x) (pow2 2)) (imul oneI (den x)) →
    intLe (imul oneI (den x)) (imul (num x) (pow2 2))
  tot (inl h') = h'
  tot (inr h') = ⊥-elim (h h')
  hlt : intLt (imul oneI (den x)) (imul (num x) (pow2 2))
  hlt = from (intLt-iff-le-not-le (imul oneI (den x)) (imul (num x) (pow2 2)))
    (tot (intLe-total (imul oneI (den x)) (imul (num x) (pow2 2))) , h)
  m : intLe (imul (iadd (imul oneI (den x)) oneI) P') (imul (imul (num x) (pow2 2)) P')
  m = intLe-mul-right (iadd (imul oneI (den x)) oneI) (imul (num x) (pow2 2)) P' (pow2-pos (suc (suc (plus (fuel x) i)))) hlt
  f4d : intLe (imul (pow2 2) (den x)) (imul (iadd (iadd oneI oneI) (iadd oneI oneI)) (den x))
  f4d = intLe-mul-right (pow2 2) (iadd (iadd oneI oneI) (iadd oneI oneI)) (den x) (den-pos x) four

-- Past the fuel, the point is at most 1/4 or at least the band's top.
past-fuel : (x : QExpr) (i : ℕ) → qle x (qeps 2) ⊎ qle (hi (plus (fuel x) i)) x
past-fuel x i = past-go x i (qle-dec x (qeps 2))

mn-past-aux : (x : QExpr) (i : ℕ) → qle x (qeps 2) ⊎ qle (hi (plus (fuel x) i)) x →
  qle (qmn (qsub x (lo (plus (fuel x) i))) (qsub (hi (plus (fuel x) i)) x)) qzero
mn-past-aux x i (inl h) =
  (lin (envR ((x) ∷ (qeps 2) ∷ (qeps (suc (suc (suc (plus (fuel x) i))))) ∷ (qmn (qsub x (lo (plus (fuel x) i))) (qsub (hi (plus (fuel x) i)) x)) ∷ [])) (((atom 3) , (padd (atom 0) (pneg (padd (atom 1) (atom 2))))) ∷ ((atom 0) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) pzero ((qmn-le-l (qsub x (lo (plus (fuel x) i))) (qsub (hi (plus (fuel x) i)) x)) , (h) , (qeps-nonneg (suc (suc (suc (plus (fuel x) i))))) , tt) refl)
mn-past-aux x i (inr h) =
  (lin (envR ((x) ∷ (hi (plus (fuel x) i)) ∷ (qmn (qsub x (lo (plus (fuel x) i))) (qsub (hi (plus (fuel x) i)) x)) ∷ [])) (((atom 2) , (padd (atom 1) (pneg (atom 0)))) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 2) pzero ((qmn-le-r (qsub x (lo (plus (fuel x) i))) (qsub (hi (plus (fuel x) i)) x)) , (h) , tt) refl)

zero-aux : (m : QExpr) → qle m qzero → Case qzero m → qEq (qmx qzero m) qzero
zero-aux m hm (inl (h , e)) = subst (λ u → qEq u qzero) (sym e) (qle-antisymm m qzero hm h)
zero-aux m hm (inr (_ , e)) = subst (λ u → qEq u qzero) (sym e) (qEq-refl qzero)

tent-zero-past : (x : QExpr) (i : ℕ) → qEq (tent (plus (fuel x) i) x) qzero
tent-zero-past x i = zero-aux (mnj (plus (fuel x) i) x) (mn-past-aux x i (past-fuel x i)) (qmx-cases qzero (mnj (plus (fuel x) i) x))

sel-zero : (j : ℕ) (x : QExpr) → qEq (tent j x) qzero → (c : Bool) → qEq (sel c (tent j x)) qzero
sel-zero j x h true = h
sel-zero j x h false = qEq-refl qzero

stable-aux : (C T R : QExpr) → qEq C R → qEq T qzero → qle qzero C → Case C T → qEq (qmx C T) R
stable-aux C T R hCR hT hC (inl (h , e)) = subst (λ u → qEq u R) (sym e) (qle-antisymm T R
  (lin (envR ((C) ∷ (T) ∷ (R) ∷ [])) (((atom 0) , (atom 2)) ∷ ((atom 2) , (atom 0)) ∷ ((atom 1) , pzero) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 0)) ∷ ((atom 0) , (atom 1)) ∷ []) (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (atom 1) (atom 2) ((qle-of-qEq C R hCR) , (qle-of-qEq R C (qEq-symm C R hCR)) , (qle-of-qEq T qzero hT) , (qle-of-qEq qzero T (qEq-symm T qzero hT)) , (hC) , (h) , tt) refl)
  (lin (envR ((C) ∷ (T) ∷ (R) ∷ [])) (((atom 0) , (atom 2)) ∷ ((atom 2) , (atom 0)) ∷ ((atom 1) , pzero) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 0)) ∷ ((atom 0) , (atom 1)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 2) (atom 1) ((qle-of-qEq C R hCR) , (qle-of-qEq R C (qEq-symm C R hCR)) , (qle-of-qEq T qzero hT) , (qle-of-qEq qzero T (qEq-symm T qzero hT)) , (hC) , (h) , tt) refl))
stable-aux C T R hCR hT hC (inr (_ , e)) = subst (λ u → qEq u R) (sym e) hCR

-- Past the fuel the maximum does not change.
cmax-stable : (b : ℕ → Bool) (x : QExpr) (i : ℕ) → qEq (cmax b (plus (fuel x) i) x) (cmax b (fuel x) x)
cmax-stable b x zero = qEq-refl (cmax b (fuel x) x)
cmax-stable b x (suc i) = stable-aux (cmax b (plus (fuel x) i) x) (term b (plus (fuel x) i) x) (cmax b (fuel x) x)
  (cmax-stable b x i) (sel-zero (plus (fuel x) i) x (tent-zero-past x i) (b (plus (fuel x) i)))
  (cmax-nonneg b x (plus (fuel x) i)) (qmx-cases (cmax b (plus (fuel x) i) x) (term b (plus (fuel x) i) x))

plus-comm : (a b : ℕ) → plus a b ≡ plus b a
plus-comm a zero = sym (plus-zero a)
plus-comm a (suc b) = trans (cong suc (plus-comm a b)) (sym (plus-suc b a))

-- The cluster at 1/4: the maximum over the bands the point can touch.
clu : (ℕ → Bool) → QExpr → QExpr
clu b x = cmax b (fuel x) x

lip1-clu : (b : ℕ → Bool) → Lip1 (clu b)
lip1-clu b x y e h = ((lin (envR ((clu b x) ∷ (clu b y) ∷ (cmax b M x) ∷ (cmax b M y) ∷ (e) ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ ((atom 1) , (atom 3)) ∷ []) (1 ∷ 0 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 4) ((fst c) , (snd c) , (qle-of-qEq (cmax b M x) (clu b x) hx) , (qle-of-qEq (clu b x) (cmax b M x) (qEq-symm (cmax b M x) (clu b x) hx)) , (qle-of-qEq (cmax b M y) (clu b y) hy) , (qle-of-qEq (clu b y) (cmax b M y) (qEq-symm (cmax b M y) (clu b y) hy)) , tt) refl) ,
  (lin (envR ((clu b x) ∷ (clu b y) ∷ (cmax b M x) ∷ (cmax b M y) ∷ (e) ∷ [])) (((padd (atom 2) (pneg (atom 3))) , (atom 4)) ∷ ((pneg (atom 4)) , (padd (atom 2) (pneg (atom 3)))) ∷ ((atom 2) , (atom 0)) ∷ ((atom 0) , (atom 2)) ∷ ((atom 3) , (atom 1)) ∷ ((atom 1) , (atom 3)) ∷ []) (0 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (pneg (atom 4)) (padd (atom 0) (pneg (atom 1))) ((fst c) , (snd c) , (qle-of-qEq (cmax b M x) (clu b x) hx) , (qle-of-qEq (clu b x) (cmax b M x) (qEq-symm (cmax b M x) (clu b x) hx)) , (qle-of-qEq (cmax b M y) (clu b y) hy) , (qle-of-qEq (clu b y) (cmax b M y) (qEq-symm (cmax b M y) (clu b y) hy)) , tt) refl))
  where
  M : ℕ
  M = plus (fuel x) (fuel y)
  hx : qEq (cmax b M x) (clu b x)
  hx = cmax-stable b x (fuel y)
  hy : qEq (cmax b M y) (clu b y)
  hy = subst (λ n → qEq (cmax b n y) (clu b y)) (plus-comm (fuel y) (fuel x)) (cmax-stable b y (fuel x))
  c : qclose (cmax b M x) (cmax b M y) e
  c = lip1-cmax b M x y e h

-- ═══ §4. Bounds of the cluster ═══

tent-le : (j : ℕ) (x U : QExpr) → qle qzero U → qle (qsub (hi j) x) U → qle (tent j x) U
tent-le j x U h0 h = qmx-le qzero (mnj j x) U h0 (qle-trans (mnj j x) (qsub (hi j) x) U (qmn-le-r (qsub x (lo j)) (qsub (hi j) x)) h)

sel-le : (j : ℕ) (x U : QExpr) (c : Bool) → qle qzero U → (c ≡ true → qle (tent j x) U) → qle (sel c (tent j x)) U
sel-le j x U true h0 h = h refl
sel-le j x U false h0 h = h0

term-le : (b : ℕ → Bool) (j : ℕ) (x U : QExpr) → qle qzero U → (b j ≡ true → qle (tent j x) U) → qle (term b j x) U
term-le b j x U h0 h = sel-le j x U (b j) h0 h

cmax-le : (b : ℕ → Bool) (x U : QExpr) → qle qzero U → ((j : ℕ) → qle (term b j x) U) → (N : ℕ) → qle (cmax b N x) U
cmax-le b x U h0 h zero = h0
cmax-le b x U h0 h (suc N) = qmx-le (cmax b N x) (term b N x) U (cmax-le b x U h0 h N) (h N)

clu-le : (b : ℕ → Bool) (x U : QExpr) → qle qzero U → ((j : ℕ) → qle (term b j x) U) → qle (clu b x) U
clu-le b x U h0 h = cmax-le b x U h0 h (fuel x)

cmax-ge-at : (b : ℕ → Bool) (x : QExpr) (t i : ℕ) → qle (term b t x) (cmax b (plus (suc t) i) x)
cmax-ge-at b x t zero = qmx-ge-r (cmax b t x) (term b t x)
cmax-ge-at b x t (suc i) = qle-trans (term b t x) (cmax b (plus (suc t) i) x) (cmax b (suc (plus (suc t) i)) x)
  (cmax-ge-at b x t i) (qmx-ge-l (cmax b (plus (suc t) i) x) (term b (plus (suc t) i) x))

clu-ge : (b : ℕ → Bool) (x : QExpr) (t : ℕ) → qle (term b t x) (clu b x)
clu-ge b x t = qle-trans (term b t x) (cmax b (plus (fuel x) (suc t)) x) (clu b x) g
  (qle-of-qEq (cmax b (plus (fuel x) (suc t)) x) (clu b x) (cmax-stable b x (suc t)))
  where
  g : qle (term b t x) (cmax b (plus (fuel x) (suc t)) x)
  g = subst (λ n → qle (term b t x) (cmax b n x)) (plus-comm (suc t) (fuel x)) (cmax-ge-at b x t (fuel x))

tf : true ≡ false → ⊥
tf ()

-- A row with no 1 gives a cluster of value 0.
clu-none : (b : ℕ → Bool) → ((n : ℕ) → b n ≡ false) → (x : QExpr) → qle (clu b x) qzero
clu-none b hb x = clu-le b x qzero (qle-refl qzero) (λ j → term-le b j x qzero (qle-refl qzero)
  (λ h → ⊥-elim (tf (trans (sym h) (hb j)))))

qeps-le-3 : (j : ℕ) → qle (qeps (suc (suc (suc j)))) (qeps 3)
qeps-le-3 zero = qle-refl (qeps 3)
qeps-le-3 (suc j) = qle-trans (qeps (suc (suc (suc (suc j))))) (qeps (suc (suc (suc j)))) (qeps 3) (qeps-succ-le (suc (suc (suc j)))) (qeps-le-3 j)

half-le : (k : ℕ) → qle (qadd (qeps (suc k)) (qeps (suc k))) (qeps k)
half-le k = qle-of-qEq (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k)

half-ge : (k : ℕ) → qle (qeps k) (qadd (qeps (suc k)) (qeps (suc k)))
half-ge k = qle-of-qEq (qeps k) (qadd (qeps (suc k)) (qeps (suc k))) (qEq-symm (qadd (qeps (suc k)) (qeps (suc k))) (qeps k) (qeps-succ-add k))

-- Near 1/2 (at least 1/2 − 1/64) only the band 0 reaches, and below 1/64.
module Near (b : ℕ → Bool) (x : QExpr) (hx : qle (qsub (qeps 1) (qeps 6)) x) where
  s3 : qle (qeps 6) (qeps 3)
  s3 = qle-trans (qeps 6) (qeps 5) (qeps 3) (qeps-succ-le 5) (qle-trans (qeps 5) (qeps 4) (qeps 3) (qeps-succ-le 4) (qeps-succ-le 3))
  hx' : qle (qadd (qeps 2) (qeps 3)) x
  hx' = (lin (envR ((qeps 1) ∷ (qeps 2) ∷ (qeps 3) ∷ (qeps 6) ∷ (x) ∷ [])) (((padd (atom 0) (pneg (atom 3))) , (atom 4)) ∷ ((atom 3) , (atom 2)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (atom 2)) (atom 4) ((hx) , (s3) , (half-le 1) , (half-le 2) , tt) refl)
  far : (j : ℕ) → qle (qsub (hi (suc j)) x) qzero
  far j = (lin (envR ((qeps 2) ∷ (qeps 3) ∷ (qeps (suc (suc (suc j)))) ∷ (x) ∷ [])) (((atom 2) , (atom 1)) ∷ ((padd (atom 0) (atom 1)) , (atom 3)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 0) (atom 2)) (pneg (atom 3))) pzero ((qeps-le-3 j) , (hx') , tt) refl)
  near0 : qle (qsub (hi zero) x) (qeps 6)
  near0 = (lin (envR ((qeps 1) ∷ (qeps 2) ∷ (qeps 6) ∷ (x) ∷ [])) (((padd (atom 0) (pneg (atom 2))) , (atom 3)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 1) (atom 1)) (pneg (atom 3))) (atom 2) ((hx) , (half-le 1) , tt) refl)
  p6 : qle qzero (qeps 6)
  p6 = qeps-nonneg 6
  t-small : (j : ℕ) → qle (term b j x) (qeps 6)
  t-small zero = term-le b zero x (qeps 6) p6 (λ _ → tent-le zero x (qeps 6) p6 near0)
  t-small (suc j) = term-le b (suc j) x (qeps 6) p6 (λ _ → tent-le (suc j) x (qeps 6) p6 (qle-trans (qsub (hi (suc j)) x) qzero (qeps 6) (far j) p6))
  t-zero : b zero ≡ false → (j : ℕ) → qle (term b j x) qzero
  t-zero hb0 zero = term-le b zero x qzero (qle-refl qzero) (λ h → ⊥-elim (tf (trans (sym h) hb0)))
  t-zero hb0 (suc j) = term-le b (suc j) x qzero (qle-refl qzero) (λ _ → tent-le (suc j) x qzero (qle-refl qzero) (far j))

clu-near-half : (b : ℕ → Bool) (x : QExpr) → qle (qsub (qeps 1) (qeps 6)) x →
  qle (clu b x) (qeps 6) × (b zero ≡ false → qle (clu b x) qzero)
clu-near-half b x hx = clu-le b x (qeps 6) (Near.p6 b x hx) (Near.t-small b x hx) ,
  λ hb0 → clu-le b x qzero (qle-refl qzero) (Near.t-zero b x hx hb0)

-- ═══ §5. The act and its peaks ═══

hv : (ℕ → Bool) → (ℕ → Bool) → QExpr → QExpr
hv α β x = qmx (clu α x) (clu β (qsub qone x))

-- At a variable point (no concrete point inside: a definitional check through `qle` at a concrete point runs the
-- fuel's integer bound and does not finish — measured 2026-12-18, killed at 6 GB); instantiated afterwards.
hv-ge-l : (α β : ℕ → Bool) (x : QExpr) → qle (clu α x) (hv α β x)
hv-ge-l α β x = qmx-ge-l (clu α x) (clu β (qsub qone x))

hv-ge-r : (α β : ℕ → Bool) (x : QExpr) → qle (clu β (qsub qone x)) (hv α β x)
hv-ge-r α β x = qmx-ge-r (clu α x) (clu β (qsub qone x))

hv-le : (α β : ℕ → Bool) (x U : QExpr) → qle (clu α x) U → qle (clu β (qsub qone x)) U → qle (hv α β x) U
hv-le α β x U h1 h2 = qmx-le (clu α x) (clu β (qsub qone x)) U h1 h2

-- P1. The act of a pair of rows: one-Lipschitz on all rationals, so a UCFun with ω k = k.
hump : (ℕ → Bool) → (ℕ → Bool) → UCFun
hump α β = record { f = hv α β ; ω = λ k → k ;
  hω = λ k x y _ _ h → lip1-qmx (clu α) (λ z → clu β (qsub qone z)) (lip1-clu α)
    (lip1-comp (clu β) (qsub qone) (lip1-clu β) (lip1-sub-l qone)) x y (qeps k) h }

-- The peak of the band t: 1/4 + 3·ε_{t+4}.
pk : ℕ → QExpr
pk t = qadd (qeps 2) (qadd (qeps (suc (suc (suc t)))) (qeps (suc (suc (suc (suc t))))))

tent-peak : (t : ℕ) (y : QExpr) → qEq y (pk t) → qle (qeps (suc (suc (suc (suc t))))) (tent t y)
tent-peak t y hy = (lin (envR ((qeps (suc (suc (suc (suc t))))) ∷ (tent t y) ∷ (tent t (pk t)) ∷ [])) (((atom 0) , (atom 2)) ∷ ((pneg pzero) , (padd (atom 1) (pneg (atom 2)))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 1) ((atpk) , (snd c') , tt) refl)
  where
  hA : qle (qeps (suc (suc (suc (suc t))))) (qsub (pk t) (lo t))
  hA = (lin (envR ((qeps 2) ∷ (qeps (suc (suc (suc t)))) ∷ (qeps (suc (suc (suc (suc t))))) ∷ [])) ((pzero , (atom 0)) ∷ []) (0 ∷ []) 0 0 (atom 2) (padd (padd (atom 0) (padd (atom 1) (atom 2))) (pneg (padd (atom 0) (atom 1)))) ((qeps-nonneg 2) , tt) refl)
  hB : qle (qeps (suc (suc (suc (suc t))))) (qsub (hi t) (pk t))
  hB = (lin (envR ((qeps 2) ∷ (qeps (suc (suc t))) ∷ (qeps (suc (suc (suc t)))) ∷ (qeps (suc (suc (suc (suc t))))) ∷ [])) (((atom 1) , (padd (atom 2) (atom 2))) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((atom 2) , (padd (atom 3) (atom 3))) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ []) (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 3) (padd (padd (atom 0) (atom 1)) (pneg (padd (atom 0) (padd (atom 2) (atom 3))))) ((half-ge (suc (suc t))) , (half-le (suc (suc t))) , (half-ge (suc (suc (suc t)))) , (half-le (suc (suc (suc t)))) , tt) refl)
  atpk : qle (qeps (suc (suc (suc (suc t))))) (tent t (pk t))
  atpk = qle-trans (qeps (suc (suc (suc (suc t))))) (mnj t (pk t)) (tent t (pk t))
    (qmn-ge (qsub (pk t) (lo t)) (qsub (hi t) (pk t)) (qeps (suc (suc (suc (suc t))))) hA hB) (qmx-ge-r qzero (mnj t (pk t)))
  c : qclose y (pk t) qzero
  c = (lin (envR ((y) ∷ (pk t) ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 0)) ∷ []) (1 ∷ 0 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) pzero ((qle-of-qEq y (pk t) hy) , (qle-of-qEq (pk t) y (qEq-symm y (pk t) hy)) , tt) refl) ,
      (lin (envR ((y) ∷ (pk t) ∷ [])) (((atom 0) , (atom 1)) ∷ ((atom 1) , (atom 0)) ∷ []) (0 ∷ 1 ∷ []) 0 0 (pneg pzero) (padd (atom 0) (pneg (atom 1))) ((qle-of-qEq y (pk t) hy) , (qle-of-qEq (pk t) y (qEq-symm y (pk t) hy)) , tt) refl)
  c' : qclose (tent t y) (tent t (pk t)) qzero
  c' = lip1-tent t y (pk t) qzero c

pk-unit : (t : ℕ) → inUnit (pk t)
pk-unit t =
  (lin (envR ((qeps 2) ∷ (qeps (suc (suc (suc t)))) ∷ (qeps (suc (suc (suc (suc t))))) ∷ [])) ((pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 pzero (padd (atom 0) (padd (atom 1) (atom 2))) ((qeps-nonneg 2) , (qeps-nonneg (suc (suc (suc t)))) , (qeps-nonneg (suc (suc (suc (suc t))))) , tt) refl) ,
  (lin (envR ((qeps zero) ∷ (qeps 1) ∷ (qeps 2) ∷ (qeps 3) ∷ (qeps (suc (suc (suc t)))) ∷ (qeps (suc (suc (suc (suc t))))) ∷ [])) (((atom 4) , (atom 3)) ∷ ((atom 5) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ ((atom 0) , pone) ∷ []) (2 ∷ 2 ∷ 2 ∷ 2 ∷ 1 ∷ 1 ∷ []) 1 1 (padd (atom 2) (padd (atom 4) (atom 5))) pone ((qeps-le-3 t) , (qle-trans (qeps (suc (suc (suc (suc t))))) (qeps (suc (suc (suc t)))) (qeps 3) (qeps-succ-le (suc (suc (suc t)))) (qeps-le-3 t)) , (half-le 2) , (half-le 1) , (half-le zero) , (e0-le) , tt) refl)

-- P2. The peak, left: α t = true → the act is at least ε_{t+4} at pk t.
peak-l : (α β : ℕ → Bool) (t : ℕ) → α t ≡ true → qle (qeps (suc (suc (suc (suc t))))) (hv α β (pk t))
peak-l α β t ha = qle-trans (qeps (suc (suc (suc (suc t))))) (clu α (pk t)) (hv α β (pk t))
  (qle-trans (qeps (suc (suc (suc (suc t))))) (tent t (pk t)) (clu α (pk t)) (tent-peak t (pk t) (qEq-refl (pk t))) g)
  (hv-ge-l α β (pk t))
  where
  g : qle (tent t (pk t)) (clu α (pk t))
  g = subst (λ u → qle u (clu α (pk t))) (term-t α t (pk t) ha) (clu-ge α (pk t) t)

-- P2. The peak, right: β t = true → the act is at least ε_{t+4} at 1 − pk t.
peak-r : (α β : ℕ → Bool) (t : ℕ) → β t ≡ true → qle (qeps (suc (suc (suc (suc t))))) (hv α β (qsub qone (pk t)))
peak-r α β t hb = qle-trans (qeps (suc (suc (suc (suc t))))) (clu β y) (hv α β (qsub qone (pk t)))
  (qle-trans (qeps (suc (suc (suc (suc t))))) (tent t y) (clu β y) (tent-peak t y hy) g)
  (hv-ge-r α β (qsub qone (pk t)))
  where
  y : QExpr
  y = qsub qone (qsub qone (pk t))
  hy : qEq y (pk t)
  hy = qle-antisymm y (pk t) (lin (envR ((pk t) ∷ [])) (((atom 0) , (atom 0)) ∷ []) (0 ∷ []) 0 0 (padd pone (pneg (padd pone (pneg (atom 0))))) (atom 0) ((qle-refl (pk t)) , tt) refl) (lin (envR ((pk t) ∷ [])) (((atom 0) , (atom 0)) ∷ []) (0 ∷ []) 0 0 (atom 0) (padd pone (pneg (padd pone (pneg (atom 0))))) ((qle-refl (pk t)) , tt) refl)
  g : qle (tent t y) (clu β y)
  g = subst (λ u → qle u (clu β y)) (term-t β t y hb) (clu-ge β y t)

pkr-unit : (t : ℕ) → inUnit (qsub qone (pk t))
pkr-unit t = (lin (envR ((pk t) ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) ((snd (pk-unit t)) , tt) refl) , (lin (envR ((pk t) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (padd pone (pneg (atom 0))) pone ((fst (pk-unit t)) , tt) refl)

-- ═══ §6. LLPO ═══

-- LLPO, in its two-row form: of two rows that do not both contain a 1, one is all zeros.
LLPO : Set
LLPO = (α β : ℕ → Bool) → ((m n : ℕ) → α m ≡ true → β n ≡ true → ⊥) →
  ((n : ℕ) → α n ≡ false) ⊎ ((n : ℕ) → β n ≡ false)

-- A value v at a rational is not below a real x that stays at most u, when u + 2ε_k ≤ v.
no-dom : (v u : QExpr) (x : RExpr) → rle (rofQ v) x → (k N : ℕ) → ((m : ℕ) → N ≤ m → qle (seq x m) u) →
  qle (qadd (qadd u (qeps k)) (qeps k)) v → ⊥
no-dom v u x h k N hu hv = snd (to (qlt-iff-le-not-le qzero (qeps k)) (qeps-pos k)) le0
  where
  N' : ℕ
  N' = fst (h k)
  a : qle (qsub v (seq x (N + N'))) (qeps k)
  a = snd (h k) (N + N') (≤-+-l N N')
  b : qle (seq x (N + N')) u
  b = hu (N + N') (≤-+-r N N')
  le0 : qle (qeps k) qzero
  le0 = (lin (envR ((v) ∷ (u) ∷ (seq x (N + N')) ∷ (qeps k) ∷ [])) (((padd (atom 0) (pneg (atom 2))) , (atom 3)) ∷ ((atom 2) , (atom 1)) ∷ ((padd (padd (atom 1) (atom 3)) (atom 3)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 3) pzero ((a) , (b) , (hv) , tt) refl)

-- The two value gaps, at a variable value V.
gap0 : (t : ℕ) → t ≡ zero → (V : QExpr) → qle (qeps (suc (suc (suc (suc t))))) V →
  qle (qadd (qadd (qeps 6) (qeps 6)) (qeps 6)) V
gap0 .zero refl V h = (lin (envR ((qeps (suc (suc (suc (suc zero))))) ∷ (qeps 5) ∷ (qeps 6) ∷ (V) ∷ [])) (((atom 0) , (atom 3)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ ((padd (atom 2) (atom 2)) , (atom 1)) ∷ (pzero , (atom 2)) ∷ []) (1 ∷ 1 ∷ 2 ∷ 1 ∷ []) 0 0 (padd (padd (atom 2) (atom 2)) (atom 2)) (atom 3) ((h) , (half-le (suc (suc (suc (suc zero))))) , (half-le 5) , (qeps-nonneg 6) , tt) refl)

gapn : (n : ℕ) (V : QExpr) → qle (qeps (suc (suc (suc (suc n))))) V →
  qle (qadd (qadd qzero (qeps (suc (suc (suc (suc (suc n))))))) (qeps (suc (suc (suc (suc (suc n))))))) V
gapn n V h = (lin (envR ((qeps (suc (suc (suc (suc n))))) ∷ (qeps (suc (suc (suc (suc (suc n)))))) ∷ (V) ∷ [])) (((atom 0) , (atom 2)) ∷ ((padd (atom 1) (atom 1)) , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (padd pzero (atom 1)) (atom 1)) (atom 2) ((h) , (half-le (suc (suc (suc (suc n))))) , tt) refl)

bcase : (c : Bool) → (c ≡ true) ⊎ (c ≡ false)
bcase true = inl refl
bcase false = inr refl

Dom : UCFun → Set
Dom F = Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → (q : QExpr) → inUnit q → rle (rofQ (f F q)) (onR F c hc)))

module LL (α β : ℕ → Bool) (hab : (m n : ℕ) → α m ≡ true → β n ≡ true → ⊥) (D : Dom (hump α β)) where
  c : RExpr
  c = fst D
  hc : (n : ℕ) → inUnit (seq c n)
  hc = fst (snd D)
  hdom : (q : QExpr) → inUnit q → rle (rofQ (hv α β q)) (onR (hump α β) c hc)
  hdom = snd (snd D)
  N : ℕ
  N = fst (cauchy c 6)
  hN : (m n : ℕ) → N ≤ m → N ≤ n → qclose (seq c m) (seq c n) (qeps 6)
  hN = snd (cauchy c 6)
  p6 : qle qzero (qeps 6)
  p6 = qeps-nonneg 6

  -- the point stays at most 1/2 + 1/64: the right cluster is empty
  -- z is zero, passed as a variable: instantiating a peak at the literal zero sends Agda's conversion through the
  -- fuel's integer bound at a concrete point (measured 2026-12-18: killed at 6 GB).
  module R (z : ℕ) (hz : z ≡ zero) (hle : qle (seq c N) (qeps 1)) (n : ℕ) (hbn : β n ≡ true) where
    αz : (m : ℕ) → α m ≡ false
    αz m = go (bcase (α m))
      where
      go : (α m ≡ true) ⊎ (α m ≡ false) → α m ≡ false
      go (inl e) = ⊥-elim (hab m n e hbn)
      go (inr e) = e
    near : (m : ℕ) → N ≤ m → qle (qsub (qeps 1) (qeps 6)) (qsub qone (seq c m))
    near m hm = (lin (envR ((seq c m) ∷ (seq c N) ∷ (qeps zero) ∷ (qeps 1) ∷ (qeps 6) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 4)) ∷ ((atom 1) , (atom 3)) ∷ ((padd (atom 3) (atom 3)) , (atom 2)) ∷ ((atom 2) , pone) ∷ []) (1 ∷ 1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (padd pone (pneg (atom 0))) ((fst (hN m N hm ≤-refl)) , (hle) , (half-le zero) , (e0-le) , tt) refl)
    contra : ⊥
    contra = go (bcase (β z))
      where
      go : (β z ≡ true) ⊎ (β z ≡ false) → ⊥
      go (inl hb0) = no-dom (hv α β (qsub qone (pk z))) (qeps 6) (onR (hump α β) c hc) (hdom (qsub qone (pk z)) (pkr-unit z)) 6 N
        (λ m hm → hv-le α β (seq c m) (qeps 6) (qle-trans (clu α (seq c m)) qzero (qeps 6) (clu-none α αz (seq c m)) p6)
          (fst (clu-near-half β (qsub qone (seq c m)) (near m hm))))
        (gap0 z hz (hv α β (qsub qone (pk z))) (peak-r α β z hb0))
      go (inr hb0) = no-dom (hv α β (qsub qone (pk n))) qzero (onR (hump α β) c hc) (hdom (qsub qone (pk n)) (pkr-unit n))
        (suc (suc (suc (suc (suc n))))) N
        (λ m hm → hv-le α β (seq c m) qzero (clu-none α αz (seq c m)) (snd (clu-near-half β (qsub qone (seq c m)) (near m hm)) (subst (λ k → β k ≡ false) hz hb0)))
        (gapn n (hv α β (qsub qone (pk n))) (peak-r α β n hbn))

  -- the point stays at least 1/2 − 1/64: the left cluster is empty
  module L (z : ℕ) (hz : z ≡ zero) (hge : qle (qeps 1) (seq c N)) (n : ℕ) (han : α n ≡ true) where
    βz : (m : ℕ) → β m ≡ false
    βz m = go (bcase (β m))
      where
      go : (β m ≡ true) ⊎ (β m ≡ false) → β m ≡ false
      go (inl e) = ⊥-elim (hab n m han e)
      go (inr e) = e
    near : (m : ℕ) → N ≤ m → qle (qsub (qeps 1) (qeps 6)) (seq c m)
    near m hm = (lin (envR ((seq c m) ∷ (seq c N) ∷ (qeps 1) ∷ (qeps 6) ∷ [])) (((pneg (atom 3)) , (padd (atom 0) (pneg (atom 1)))) ∷ ((atom 2) , (atom 1)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 3))) (atom 0) ((snd (hN m N hm ≤-refl)) , (hge) , tt) refl)
    contra : ⊥
    contra = go (bcase (α z))
      where
      go : (α z ≡ true) ⊎ (α z ≡ false) → ⊥
      go (inl ha0) = no-dom (hv α β (pk z)) (qeps 6) (onR (hump α β) c hc) (hdom (pk z) (pk-unit z)) 6 N
        (λ m hm → hv-le α β (seq c m) (qeps 6) (fst (clu-near-half α (seq c m) (near m hm)))
          (qle-trans (clu β (qsub qone (seq c m))) qzero (qeps 6) (clu-none β βz (qsub qone (seq c m))) p6))
        (gap0 z hz (hv α β (pk z)) (peak-l α β z ha0))
      go (inr ha0) = no-dom (hv α β (pk n)) qzero (onR (hump α β) c hc) (hdom (pk n) (pk-unit n))
        (suc (suc (suc (suc (suc n))))) N
        (λ m hm → hv-le α β (seq c m) qzero (snd (clu-near-half α (seq c m) (near m hm)) (subst (λ k → α k ≡ false) hz ha0)) (clu-none β βz (qsub qone (seq c m))))
        (gapn n (hv α β (pk n)) (peak-l α β n han))

  allz : (r : ℕ → Bool) → ((n : ℕ) → r n ≡ true → ⊥) → (n : ℕ) → r n ≡ false
  allz r h n = go (bcase (r n))
    where
    go : (r n ≡ true) ⊎ (r n ≡ false) → r n ≡ false
    go (inl e) = ⊥-elim (h n e)
    go (inr e) = e

  decide : Dec (qle (seq c N) (qeps 1)) → ((n : ℕ) → α n ≡ false) ⊎ ((n : ℕ) → β n ≡ false)
  decide (yes hle) = inr (allz β (λ n hbn → R.contra zero refl hle n hbn))
  decide (no hgt) = inl (allz α (λ n han → L.contra zero refl (nle-flip (seq c N) (qeps 1) hgt) n han))

-- P3/P4. If every act has a real c ∈ [0,1] above all its rational values, then LLPO.
llpo-of-dominate : ((F : UCFun) → Dom F) → LLPO
llpo-of-dominate H α β hab = LL.decide α β hab D (qle-dec (seq (LL.c α β hab D) (LL.N α β hab D)) (qeps 1))
  where
  D : Dom (hump α β)
  D = H (hump α β)

-- P4. In particular: if every act attains its supremum (f(c) = S, RealsMax), then LLPO.
llpo-of-attain : ((F : UCFun) → Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR F c hc) (MX.sup F)))) → LLPO
llpo-of-attain H = llpo-of-dominate λ F → fst (H F) , fst (snd (H F)) , λ q hq →
  rle-trans (rofQ (f F q)) (MX.sup F) (onR F (fst (H F)) (fst (snd (H F))))
    (MX.sup-upper F (rofQ q) (λ _ → hq))
    (rle-of-rEq (MX.sup F) (onR F (fst (H F)) (fst (snd (H F)))) (rEq-symm (onR F (fst (H F)) (fst (snd (H F)))) (MX.sup F) (snd (snd (H F)))))

-- ═══ §7. The one-row and the two-row LLPO ═══
-- CHANGED from Lean: the odd place is suc (n + n) (Prelude's + recurses on its first argument, n + n + 1 does not
-- reduce); Boolean case splits are helpers on Bool, not `with`.

-- LLPO in its one-row form: a row with at most one 1 has all even places 0 or all odd places 0.
LLPO1 : Set
LLPO1 = (a : ℕ → Bool) → ((m n : ℕ) → a m ≡ true → a n ≡ true → m ≡ n) →
  ((n : ℕ) → a (n + n) ≡ false) ⊎ ((n : ℕ) → a (suc (n + n)) ≡ false)

-- Interleave two rows: α n at n + n, β n at suc (n + n).
il : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
il α β zero = α zero
il α β (suc zero) = β zero
il α β (suc (suc k)) = il (λ n → α (suc n)) (λ n → β (suc n)) k

dbl-suc : (n : ℕ) → suc n + suc n ≡ suc (suc (n + n))
dbl-suc n = cong suc (+-suc n n)

il-even : (n : ℕ) (α β : ℕ → Bool) → il α β (n + n) ≡ α n
il-even zero α β = refl
il-even (suc n) α β = trans (cong (il α β) (dbl-suc n)) (il-even n (λ k → α (suc k)) (λ k → β (suc k)))

il-odd : (n : ℕ) (α β : ℕ → Bool) → il α β (suc (n + n)) ≡ β n
il-odd zero α β = refl
il-odd (suc n) α β = trans (cong (λ k → il α β (suc k)) (dbl-suc n)) (il-odd n (λ k → α (suc k)) (λ k → β (suc k)))

-- No 1 before the place k; the first 1 of a row, alone.
noneBefore : (ℕ → Bool) → ℕ → Bool
noneBefore s zero = true
noneBefore s (suc k) = noneBefore s k && not (s k)

first : (ℕ → Bool) → ℕ → Bool
first s k = s k && noneBefore s k

and-l : (x y : Bool) → (x && y) ≡ true → x ≡ true
and-l true y h = refl
and-l false y ()

and-r : (x y : Bool) → (x && y) ≡ true → y ≡ true
and-r true y h = h
and-r false y ()

and-tt : (x y : Bool) → x ≡ true → y ≡ true → (x && y) ≡ true
and-tt true true refl refl = refl

and-ff : (x y : Bool) → x ≡ false → (x && y) ≡ false
and-ff false y refl = refl

and-nt : (x y : Bool) → y ≡ true → (x && not y) ≡ false
and-nt true true refl = refl
and-nt false true refl = refl

first-s : (s : ℕ → Bool) (k : ℕ) → first s k ≡ true → s k ≡ true
first-s s k h = and-l (s k) (noneBefore s k) h

first-nb : (s : ℕ → Bool) (k : ℕ) → first s k ≡ true → noneBefore s k ≡ true
first-nb s k h = and-r (s k) (noneBefore s k) h

≤-unsuc : {m n : ℕ} → suc m ≤ suc n → m ≤ n
≤-unsuc (s≤s p) = p

nb-lt-aux : (s : ℕ → Bool) (i k : ℕ) → s i ≡ true → (i ≡ k) ⊎ (suc i ≤ k) →
  ((suc i ≤ k) → noneBefore s k ≡ false) → noneBefore s (suc k) ≡ false
nb-lt-aux s i k hi (inl e) ih = and-nt (noneBefore s k) (s k) (subst (λ j → s j ≡ true) e hi)
nb-lt-aux s i k hi (inr q) ih = and-ff (noneBefore s k) (not (s k)) (ih q)

nb-false-of-lt : (s : ℕ → Bool) (i : ℕ) → s i ≡ true → (k : ℕ) → suc i ≤ k → noneBefore s k ≡ false
nb-false-of-lt s i hi zero ()
nb-false-of-lt s i hi (suc k) (s≤s p) = nb-lt-aux s i k hi (≤-split p) (nb-false-of-lt s i hi k)

mutual
  nb-false-ex : (s : ℕ → Bool) (k : ℕ) → noneBefore s k ≡ false → Σ ℕ (λ i → (suc i ≤ k) × (s i ≡ true))
  nb-false-ex s zero ()
  nb-false-ex s (suc k) h = nb-go s k (noneBefore s k) refl (s k) refl h

  nb-go : (s : ℕ → Bool) (k : ℕ) (b : Bool) → noneBefore s k ≡ b → (c : Bool) → s k ≡ c → (b && not c) ≡ false →
    Σ ℕ (λ i → (suc i ≤ suc k) × (s i ≡ true))
  nb-go s k false e c ec h = fst w , ≤-trans (fst (snd w)) ≤-suc , snd (snd w)
    where
    w : Σ ℕ (λ i → (suc i ≤ k) × (s i ≡ true))
    w = nb-false-ex s k e
  nb-go s k true e true ec h = k , ≤-refl , ec
  nb-go s k true e false ec ()

mutual
  ex-first : (s : ℕ → Bool) (j : ℕ) → Σ ℕ (λ i → (i ≤ j) × (s i ≡ true)) → Σ ℕ (λ k → (k ≤ j) × (first s k ≡ true))
  ex-first s zero (_ , z≤n , si) = zero , z≤n , and-tt (s zero) true si refl
  ex-first s (suc j) (i , hi , si) = ex-go s j i hi si (noneBefore s (suc j)) refl

  ex-go : (s : ℕ → Bool) (j i : ℕ) → i ≤ suc j → s i ≡ true → (b : Bool) → noneBefore s (suc j) ≡ b →
    Σ ℕ (λ k → (k ≤ suc j) × (first s k ≡ true))
  ex-go s j i hi si false e = fst r , ≤-trans (fst (snd r)) ≤-suc , snd (snd r)
    where
    w : Σ ℕ (λ i' → (suc i' ≤ suc j) × (s i' ≡ true))
    w = nb-false-ex s (suc j) e
    r : Σ ℕ (λ k → (k ≤ j) × (first s k ≡ true))
    r = ex-first s j (fst w , ≤-unsuc (fst (snd w)) , snd (snd w))
  ex-go s j i hi si true e = top (≤-split hi)
    where
    top : (i ≡ suc j) ⊎ (suc i ≤ suc j) → Σ ℕ (λ k → (k ≤ suc j) × (first s k ≡ true))
    top (inl eq) = suc j , ≤-refl , and-tt (s (suc j)) (noneBefore s (suc j)) (subst (λ t → s t ≡ true) eq si) e
    top (inr q) = ⊥-elim (tf (trans (sym e) (nb-false-of-lt s i si (suc j) q)))

cmp-suc : {m n : ℕ} → (suc m ≤ n) ⊎ ((m ≡ n) ⊎ (suc n ≤ m)) →
  (suc (suc m) ≤ suc n) ⊎ ((suc m ≡ suc n) ⊎ (suc (suc n) ≤ suc m))
cmp-suc (inl l) = inl (s≤s l)
cmp-suc (inr (inl e)) = inr (inl (cong suc e))
cmp-suc (inr (inr l)) = inr (inr (s≤s l))

cmp : (m n : ℕ) → (suc m ≤ n) ⊎ ((m ≡ n) ⊎ (suc n ≤ m))
cmp zero zero = inr (inl refl)
cmp zero (suc n) = inl (s≤s z≤n)
cmp (suc m) zero = inr (inr (s≤s z≤n))
cmp (suc m) (suc n) = cmp-suc (cmp m n)

first-unique : (s : ℕ → Bool) (m n : ℕ) → first s m ≡ true → first s n ≡ true → m ≡ n
first-unique s m n hm hn = fu (cmp m n)
  where
  fu : (suc m ≤ n) ⊎ ((m ≡ n) ⊎ (suc n ≤ m)) → m ≡ n
  fu (inl l) = ⊥-elim (tf (trans (sym (first-nb s n hn)) (nb-false-of-lt s m (first-s s m hm) n l)))
  fu (inr (inl e)) = e
  fu (inr (inr l)) = ⊥-elim (tf (trans (sym (first-nb s m hm)) (nb-false-of-lt s n (first-s s n hn) m l)))

Parity : ℕ → Set
Parity k = Σ ℕ (λ i → k ≡ i + i) ⊎ Σ ℕ (λ i → k ≡ suc (i + i))

parity-suc : (k : ℕ) → Parity k → Parity (suc k)
parity-suc k (inl (i , e)) = inr (i , cong suc e)
parity-suc k (inr (i , e)) = inl (suc i , trans (cong suc e) (sym (dbl-suc i)))

parity : (k : ℕ) → Parity k
parity zero = inl (zero , refl)
parity (suc k) = parity-suc k (parity k)

suc-zero : {a : ℕ} → suc a ≡ zero → ⊥
suc-zero ()

even-ne-odd : (m n : ℕ) → m + m ≡ suc (n + n) → ⊥
even-ne-odd zero n ()
even-ne-odd (suc m) zero h = suc-zero (suc-inj (trans (sym (dbl-suc m)) h))
even-ne-odd (suc m) (suc n) h = even-ne-odd m n (suc-inj (suc-inj (trans (sym (dbl-suc m)) (trans h (cong suc (dbl-suc n))))))

all-false : (r : ℕ → Bool) → ((n : ℕ) → r n ≡ true → ⊥) → (n : ℕ) → r n ≡ false
all-false r h n = go (bcase (r n))
  where
  go : (r n ≡ true) ⊎ (r n ≡ false) → r n ≡ false
  go (inl e) = ⊥-elim (h n e)
  go (inr e) = e

side-ev : (α β : ℕ → Bool) → ((m n : ℕ) → α m ≡ true → β n ≡ true → ⊥) →
  ((n : ℕ) → first (il α β) (n + n) ≡ false) → (n : ℕ) → α n ≡ true → ⊥
side-ev α β hab hev n han = pick (ex-first (il α β) (n + n) (n + n , ≤-refl , trans (il-even n α β) han))
  where
  at : (k : ℕ) → first (il α β) k ≡ true → Parity k → ⊥
  at k hf (inl (i , e)) = tf (trans (sym hf) (trans (cong (first (il α β)) e) (hev i)))
  at k hf (inr (i , e)) = hab n i han (trans (sym (il-odd i α β)) (trans (cong (il α β) (sym e)) (first-s (il α β) k hf)))
  pick : Σ ℕ (λ k → (k ≤ n + n) × (first (il α β) k ≡ true)) → ⊥
  pick (k , _ , hf) = at k hf (parity k)

side-od : (α β : ℕ → Bool) → ((m n : ℕ) → α m ≡ true → β n ≡ true → ⊥) →
  ((n : ℕ) → first (il α β) (suc (n + n)) ≡ false) → (n : ℕ) → β n ≡ true → ⊥
side-od α β hab hod n hbn = pick (ex-first (il α β) (suc (n + n)) (suc (n + n) , ≤-refl , trans (il-odd n α β) hbn))
  where
  at : (k : ℕ) → first (il α β) k ≡ true → Parity k → ⊥
  at k hf (inl (i , e)) = hab i n (trans (sym (il-even i α β)) (trans (cong (il α β) (sym e)) (first-s (il α β) k hf))) hbn
  at k hf (inr (i , e)) = tf (trans (sym hf) (trans (cong (first (il α β)) e) (hod i)))
  pick : Σ ℕ (λ k → (k ≤ suc (n + n)) × (first (il α β) k ≡ true)) → ⊥
  pick (k , _ , hf) = at k hf (parity k)

-- P1. One-row ⇒ two-row: interleave the rows and keep only the first 1.
llpo-of-llpo1 : LLPO1 → LLPO
llpo-of-llpo1 H α β hab = go (H (first (il α β)) (λ m n hm hn → first-unique (il α β) m n hm hn))
  where
  go : ((n : ℕ) → first (il α β) (n + n) ≡ false) ⊎ ((n : ℕ) → first (il α β) (suc (n + n)) ≡ false) →
    ((n : ℕ) → α n ≡ false) ⊎ ((n : ℕ) → β n ≡ false)
  go (inl hev) = inl (all-false α (side-ev α β hab hev))
  go (inr hod) = inr (all-false β (side-od α β hab hod))

-- P2. Two-row ⇒ one-row: the even and the odd places of the row.
llpo1-of-llpo : LLPO → LLPO1
llpo1-of-llpo H a hmo = H (λ n → a (n + n)) (λ n → a (suc (n + n)))
  (λ m n ha hb → even-ne-odd m n (hmo (m + m) (suc (n + n)) ha hb))

-- Addendum 38 in its frozen one-row form: attaining the maximum ⇒ LLPO (one row with at most one 1).
llpo1-of-attain : ((F : UCFun) → Σ RExpr (λ c → Σ ((n : ℕ) → inUnit (seq c n)) (λ hc → rEq (onR F c hc) (MX.sup F)))) → LLPO1
llpo1-of-attain H = llpo1-of-llpo (llpo-of-attain H)
