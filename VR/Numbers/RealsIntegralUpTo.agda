-- VR.Numbers.RealsIntegralUpTo — the integral over [0,x] (curator 2026-12-16 20:33 «да»).
-- Twin of ../VR/VRCycle/VR/Numbers/RealsIntegralUpTo.lean. The same global dyadic grid on [0,1], each cell [a, a+ε_d]
-- clipped at x (weight wcl = clip(x − a, 0, ε_d)); for every rational x the clipped sums are Cauchy with modulus ω —
-- a real ∫₀^x f; ∫₀^1 f = ∫f; ∫₀^0 f = 0; lo ≤ f ≤ hi on [0,1], x ∈ [0,1] ⇒ lo·x ≤ every sum ≤ hi·x; the constant c
-- gives c·x. Not claimed: additivity in x, the fundamental theorem. No `with` on symbolic splits; every linear and ring
-- step over generic atoms. --safe --without-K.
module VR.Numbers.RealsIntegralUpTo where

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
open import VR.Numbers.RealsOmniscience using (le-total)
open import VR.Numbers.RealsUncountable using (flip-le)
open import VR.Numbers.RealsIVT using (inUnit; UCFun; pickP; pick-casesP)
open import VR.Numbers.RealsMax using (Box; In; in-unit; box-left; box-right; in-left; in-right; in-lo; box0;
  plus; plus-suc; plus-zero)
open import VR.Numbers.RealsIntegral using (R; flat; integral; base-gen; constF)
open import VR.Numbers.RealsIntegralLaws using (close-gen2; small)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

infixl 7 _⊠_
_⊠_ : PE → PE → PE
_⊠_ = pmul

-- ── The clipped weight clip(x − a, 0, e): two decisions ─────────────────────────────────────────────────────────
inner-of : QExpr → QExpr → QExpr → QExpr
inner-of a e x = pickP (qle-dec (qadd a e) x) e (qsub x a)

wcl : QExpr → QExpr → QExpr → QExpr
wcl a e x = pickP (qle-dec x a) qzero (inner-of a e x)

WCase : QExpr → QExpr → QExpr → Set
WCase a e x = (qle x a × qEq (wcl a e x) qzero) ⊎
  ((qle a x × (qle (qadd a e) x × qEq (wcl a e x) e)) ⊎ (qle a x × (qle x (qadd a e) × qEq (wcl a e x) (qsub x a))))

wc-in : (a e x : QExpr) → (qle (qadd a e) x × (inner-of a e x ≡ e)) ⊎ ((¬ qle (qadd a e) x) × (inner-of a e x ≡ qsub x a)) →
  (qle (qadd a e) x × qEq (inner-of a e x) e) ⊎ (qle x (qadd a e) × qEq (inner-of a e x) (qsub x a))
wc-in a e x (inl (p , eq)) = inl (p , subst (λ v → qEq v e) (sym eq) (qEq-refl e))
wc-in a e x (inr (p , eq)) =
  inr (flip-le {qadd a e} {x} p (qle-total (qadd a e) x) , subst (λ v → qEq v (qsub x a)) (sym eq) (qEq-refl (qsub x a)))

wc-lift : (a e x : QExpr) → qle a x → wcl a e x ≡ inner-of a e x →
  (qle (qadd a e) x × qEq (inner-of a e x) e) ⊎ (qle x (qadd a e) × qEq (inner-of a e x) (qsub x a)) → WCase a e x
wc-lift a e x h eq (inl (p , q)) = inr (inl (h , p , subst (λ w → qEq w e) (sym eq) q))
wc-lift a e x h eq (inr (p , q)) = inr (inr (h , p , subst (λ w → qEq w (qsub x a)) (sym eq) q))

wc-out : (a e x : QExpr) → (qle x a × (wcl a e x ≡ qzero)) ⊎ ((¬ qle x a) × (wcl a e x ≡ inner-of a e x)) → WCase a e x
wc-out a e x (inl (h , eq)) = inl (h , subst (λ v → qEq v qzero) (sym eq) (qEq-refl qzero))
wc-out a e x (inr (h , eq)) =
  wc-lift a e x (flip-le {x} {a} h (qle-total x a)) eq (wc-in a e x (pick-casesP (qle-dec (qadd a e) x) e (qsub x a)))

wcl-cases : (a e x : QExpr) → WCase a e x
wcl-cases a e x = wc-out a e x (pick-casesP (qle-dec x a) qzero (inner-of a e x))

-- atoms: q₀ = w, q₁ = a, q₂ = e, q₃ = x
eqL : (u v : QExpr) → qEq u v → qle u v
eqL u v h = qle-of-qEq u v h

eqR : (u v : QExpr) → qEq u v → qle v u
eqR u v h = qle-of-qEq v u (qEq-symm u v h)

wl-c : (a e x : QExpr) → qle qzero e → qle x a → WCase a e x → qEq (wcl a e x) qzero
wl-c a e x he h (inl (_ , q)) = q
wl-c a e x he h (inr (inl (h1 , h2 , q))) =
  qle-antisymm w qzero
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ pzero ps refl) (lin env hs (0 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 pzero q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , q₂) ∷ (q₂ , q₀) ∷ (q₃ , q₁) ∷ (q₁ ⊞ q₂ , q₃) ∷ (pzero , q₂) ∷ []
  ps = eqL w e q , eqR w e q , h , h2 , he , tt
wl-c a e x he h (inr (inr (h1 , h2 , q))) =
  qle-antisymm w qzero
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ pzero ps refl) (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 pzero q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , q₃ ⊟ q₁) ∷ (q₃ ⊟ q₁ , q₀) ∷ (q₃ , q₁) ∷ (q₁ , q₃) ∷ []
  ps = eqL w (qsub x a) q , eqR w (qsub x a) q , h , h1 , tt

wcl-left : (a e x : QExpr) → qle qzero e → qle x a → qEq (wcl a e x) qzero
wcl-left a e x he h = wl-c a e x he h (wcl-cases a e x)

wf-c : (a e x : QExpr) → qle qzero e → qle (qadd a e) x → WCase a e x → qEq (wcl a e x) e
wf-c a e x he h (inl (h1 , q)) =
  qle-antisymm w e
    (lin env hs (1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 q₀ q₂ ps refl) (lin env hs (0 ∷ 1 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 q₂ q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , pzero) ∷ (pzero , q₀) ∷ (q₃ , q₁) ∷ (q₁ ⊞ q₂ , q₃) ∷ (pzero , q₂) ∷ []
  ps = eqL w qzero q , eqR w qzero q , h1 , h , he , tt
wf-c a e x he h (inr (inl (_ , _ , q))) = q
wf-c a e x he h (inr (inr (h1 , h2 , q))) =
  qle-antisymm w e
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ q₂ ps refl) (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 q₂ q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , q₃ ⊟ q₁) ∷ (q₃ ⊟ q₁ , q₀) ∷ (q₃ , q₁ ⊞ q₂) ∷ (q₁ ⊞ q₂ , q₃) ∷ []
  ps = eqL w (qsub x a) q , eqR w (qsub x a) q , h2 , h , tt

wcl-full : (a e x : QExpr) → qle qzero e → qle (qadd a e) x → qEq (wcl a e x) e
wcl-full a e x he h = wf-c a e x he h (wcl-cases a e x)

wm-c : (a e x : QExpr) → qle a x → qle x (qadd a e) → WCase a e x → qEq (wcl a e x) (qsub x a)
wm-c a e x h1 h2 (inl (c1 , q)) =
  qle-antisymm w (qsub x a)
    (lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 q₀ (q₃ ⊟ q₁) ps refl) (lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 (q₃ ⊟ q₁) q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , pzero) ∷ (pzero , q₀) ∷ (q₃ , q₁) ∷ (q₁ , q₃) ∷ []
  ps = eqL w qzero q , eqR w qzero q , c1 , h1 , tt
wm-c a e x h1 h2 (inr (inl (c1 , c2 , q))) =
  qle-antisymm w (qsub x a)
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ (q₃ ⊟ q₁) ps refl) (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₃ ⊟ q₁) q₀ ps refl)
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , q₂) ∷ (q₂ , q₀) ∷ (q₁ ⊞ q₂ , q₃) ∷ (q₃ , q₁ ⊞ q₂) ∷ []
  ps = eqL w e q , eqR w e q , c2 , h2 , tt
wm-c a e x h1 h2 (inr (inr (_ , _ , q))) = q

wcl-mid : (a e x : QExpr) → qle a x → qle x (qadd a e) → qEq (wcl a e x) (qsub x a)
wcl-mid a e x h1 h2 = wm-c a e x h1 h2 (wcl-cases a e x)

wn-c : (a e x : QExpr) → qle qzero e → WCase a e x → qle qzero (wcl a e x) × qle (wcl a e x) e
wn-c a e x he (inl (_ , q)) =
  eqR (wcl a e x) qzero q , lin (envR (wcl a e x ∷ e ∷ [])) ((q₀ , pzero) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ q₁
    (eqL (wcl a e x) qzero q , he , tt) refl
wn-c a e x he (inr (inl (_ , _ , q))) =
  lin (envR (wcl a e x ∷ e ∷ [])) ((q₁ , q₀) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 pzero q₀ (eqR (wcl a e x) e q , he , tt) refl ,
  eqL (wcl a e x) e q
wn-c a e x he (inr (inr (h1 , h2 , q))) =
  lin env hs (0 ∷ 1 ∷ 1 ∷ 0 ∷ []) 0 0 pzero q₀ ps refl , lin env hs (1 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 q₀ q₂ ps refl
  where
  w = wcl a e x
  env = envR (w ∷ a ∷ e ∷ x ∷ [])
  hs = (q₀ , q₃ ⊟ q₁) ∷ (q₃ ⊟ q₁ , q₀) ∷ (q₁ , q₃) ∷ (q₃ , q₁ ⊞ q₂) ∷ []
  ps = eqL w (qsub x a) q , eqR w (qsub x a) q , h1 , h2 , tt

wcl-nonneg : (a e x : QExpr) → qle qzero e → qle qzero (wcl a e x)
wcl-nonneg a e x he = fst (wn-c a e x he (wcl-cases a e x))

wcl-le : (a e x : QExpr) → qle qzero e → qle (wcl a e x) e
wcl-le a e x he = snd (wn-c a e x he (wcl-cases a e x))

-- W = W1 + W2 from the three values, when v = v1 + v2.
fin : (W W1 W2 v v1 v2 : QExpr) → qEq W v → qEq W1 v1 → qEq W2 v2 → qle v (qadd v1 v2) → qle (qadd v1 v2) v →
  qEq W (qadd W1 W2)
fin W W1 W2 v v1 v2 e e1 e2 h1 h2 =
  qle-antisymm W (qadd W1 W2)
    (lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 q₀ (q₁ ⊞ q₂) ps refl)
    (lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₁ ⊞ q₂) q₀ ps refl)
  where
  env = envR (W ∷ W1 ∷ W2 ∷ v ∷ v1 ∷ v2 ∷ [])
  hs = (q₀ , q₃) ∷ (q₃ , q₀) ∷ (q₄ , q₁) ∷ (q₁ , q₄) ∷ (q₅ , q₂) ∷ (q₂ , q₅) ∷ (q₃ , q₄ ⊞ q₅) ∷ (q₄ ⊞ q₅ , q₃) ∷ []
  ps = eqL W v e , eqR W v e , eqR W1 v1 e1 , eqL W1 v1 e1 , eqR W2 v2 e2 , eqL W2 v2 e2 , h1 , h2 , tt

-- atoms for the split: q₀ = a, q₁ = e', q₂ = e, q₃ = x
module Split (a e' e x : QExpr) (h0 : qle qzero e') (hd : qEq (qadd e' e') e) where
  env = envR (a ∷ e' ∷ e ∷ x ∷ [])
  d1 = qle-of-qEq (qadd e' e') e hd
  d2 = qle-of-qEq e (qadd e' e') (qEq-symm (qadd e' e') e hd)
  he : qle qzero e
  he = lin env ((pzero , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (2 ∷ 1 ∷ []) 0 0 pzero q₂ (h0 , d1 , tt) refl
  W = wcl a e x
  W1 = wcl a e' x
  W2 = wcl (qadd a e') e' x

  caseA : qle x (qadd a e') → qle x a ⊎ qle a x → qEq W (qadd W1 W2)
  caseA hA (inl h1) =
    fin W W1 W2 qzero qzero qzero (wcl-left a e x he h1) (wcl-left a e' x h0 h1) (wcl-left (qadd a e') e' x h0 hA)
      (lin env [] [] 0 0 pzero (pzero ⊞ pzero) tt refl) (lin env [] [] 0 0 (pzero ⊞ pzero) pzero tt refl)
  caseA hA (inr h2) =
    fin W W1 W2 (qsub x a) (qsub x a) qzero
      (wcl-mid a e x h2 (lin env ((q₃ , q₀ ⊞ q₁) ∷ (pzero , q₁) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₃ (q₀ ⊞ q₂)
        (hA , h0 , d1 , tt) refl))
      (wcl-mid a e' x h2 hA) (wcl-left (qadd a e') e' x h0 hA)
      (lin env [] [] 0 0 (q₃ ⊟ q₀) ((q₃ ⊟ q₀) ⊞ pzero) tt refl) (lin env [] [] 0 0 ((q₃ ⊟ q₀) ⊞ pzero) (q₃ ⊟ q₀) tt refl)

  caseB : qle (qadd a e') x → qle x (qadd a e) ⊎ qle (qadd a e) x → qEq W (qadd W1 W2)
  caseB hB (inl h1) =
    fin W W1 W2 (qsub x a) e' (qsub x (qadd a e'))
      (wcl-mid a e x (lin env ((q₀ ⊞ q₁ , q₃) ∷ (pzero , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ q₃ (hB , h0 , tt) refl) h1)
      (wcl-full a e' x h0 hB)
      (wcl-mid (qadd a e') e' x hB (lin env ((q₃ , q₀ ⊞ q₂) ∷ (q₂ , q₁ ⊞ q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₃ ((q₀ ⊞ q₁) ⊞ q₁)
        (h1 , d2 , tt) refl))
      (lin env [] [] 0 0 (q₃ ⊟ q₀) (q₁ ⊞ (q₃ ⊟ (q₀ ⊞ q₁))) tt refl)
      (lin env [] [] 0 0 (q₁ ⊞ (q₃ ⊟ (q₀ ⊞ q₁))) (q₃ ⊟ q₀) tt refl)
  caseB hB (inr h2) =
    fin W W1 W2 e e' e' (wcl-full a e x he h2) (wcl-full a e' x h0 hB)
      (wcl-full (qadd a e') e' x h0 (lin env ((q₀ ⊞ q₂ , q₃) ∷ (q₁ ⊞ q₁ , q₂) ∷ []) (1 ∷ 1 ∷ []) 0 0 ((q₀ ⊞ q₁) ⊞ q₁) q₃
        (h2 , d1 , tt) refl))
      d2 d1

  split : qle x (qadd a e') ⊎ qle (qadd a e') x → qEq W (qadd W1 W2)
  split (inl hA) = caseA hA (qle-total x a)
  split (inr hB) = caseB hB (qle-total x (qadd a e))

-- The clipped weight splits over the two halves.
wcl-add : (a e' e x : QExpr) → qle qzero e' → qEq (qadd e' e') e → qEq (wcl a e x) (qadd (wcl a e' x) (wcl (qadd a e') e' x))
wcl-add a e' e x h0 hd = Split.split a e' e x h0 hd (qle-total x (qadd a e'))

-- ── Generic steps ──────────────────────────────────────────────────────────────────────────────────────────────
distl : (c u v : QExpr) → qEq (qmul c (qadd u v)) (qadd (qmul c u) (qmul c v))
distl c u v = qring (envR (c ∷ u ∷ v ∷ [])) (q₀ ⊠ (q₁ ⊞ q₂)) ((q₀ ⊠ q₁) ⊞ (q₀ ⊠ q₂)) refl

mul0 : (c : QExpr) → qEq (qmul c qzero) qzero
mul0 c = qring (envR (c ∷ [])) (q₀ ⊠ pzero) pzero refl

add00 : qEq (qadd qzero qzero) qzero
add00 = qring (envR []) (pzero ⊞ pzero) pzero refl

sub0 : (x : QExpr) → qEq (qsub x qzero) x
sub0 x = qring (envR (x ∷ [])) (q₀ ⊟ pzero) q₀ refl

sum-lo : (E A B C D : QExpr) → qle E (qadd A B) → qle A C → qle B D → qle E (qadd C D)
sum-lo E A B C D h1 h2 h3 =
  lin (envR (E ∷ A ∷ B ∷ C ∷ D ∷ [])) ((q₀ , q₁ ⊞ q₂) ∷ (q₁ , q₃) ∷ (q₂ , q₄) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 q₀ (q₃ ⊞ q₄)
    (h1 , h2 , h3 , tt) refl

sum-hi : (E A B C D : QExpr) → qle (qadd A B) E → qle C A → qle D B → qle (qadd C D) E
sum-hi E A B C D h1 h2 h3 =
  lin (envR (E ∷ A ∷ B ∷ C ∷ D ∷ [])) ((q₁ ⊞ q₂ , q₀) ∷ (q₃ , q₁) ∷ (q₄ , q₂) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (q₃ ⊞ q₄) q₀
    (h1 , h2 , h3 , tt) refl

step-gen2 : (Lm Ln Rm Rn b1 b2 b : QExpr) → qle Lm (qadd Ln b1) → qle Ln (qadd Lm b1) → qle Rm (qadd Rn b2) →
  qle Rn (qadd Rm b2) → qle (qadd b1 b2) b →
  qle (qadd Lm Rm) (qadd (qadd Ln Rn) b) × qle (qadd Ln Rn) (qadd (qadd Lm Rm) b)
step-gen2 Lm Ln Rm Rn b1 b2 b h1 h2 h3 h4 h5 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 (q₀ ⊞ q₂) ((q₁ ⊞ q₃) ⊞ q₆) ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ 1 ∷ []) 0 0 (q₁ ⊞ q₃) ((q₀ ⊞ q₂) ⊞ q₆) ps refl
  where
  env = envR (Lm ∷ Ln ∷ Rm ∷ Rn ∷ b1 ∷ b2 ∷ b ∷ [])
  hs = (q₀ , q₁ ⊞ q₄) ∷ (q₁ , q₀ ⊞ q₄) ∷ (q₂ , q₃ ⊞ q₅) ∷ (q₃ , q₂ ⊞ q₅) ∷ (q₄ ⊞ q₅ , q₆) ∷ []
  ps = h1 , h2 , h3 , h4 , h5 , tt

le-shift : (x o : QExpr) → qle x qone → qle qone o → qle x (qadd qzero o)
le-shift x o h1 h2 = lin (envR (x ∷ o ∷ [])) ((q₀ , pone) ∷ (pone , q₁) ∷ []) (1 ∷ 1 ∷ []) 0 0 q₀ (pzero ⊞ q₁) (h1 , h2 , tt) refl

bnd-gen : (lo hi W x I : QExpr) → qEq W x → qle (qmul lo W) I → qle I (qmul hi W) → qle (qmul lo x) I × qle I (qmul hi x)
bnd-gen lo hi W x I e h1 h2 =
  lin env hs (1 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (q₀ ⊠ q₃) q₄ ps refl ,
  lin env hs (0 ∷ 1 ∷ 0 ∷ 1 ∷ []) 0 0 q₄ (q₁ ⊠ q₃) ps refl
  where
  env = envR (lo ∷ hi ∷ W ∷ x ∷ I ∷ [])
  ml = qmul-respects lo lo W x (qEq-refl lo) e
  mh = qmul-respects hi hi W x (qEq-refl hi) e
  hs = (q₀ ⊠ q₃ , q₀ ⊠ q₂) ∷ (q₁ ⊠ q₂ , q₁ ⊠ q₃) ∷ (q₀ ⊠ q₂ , q₄) ∷ (q₄ , q₁ ⊠ q₂) ∷ []
  ps = eqR (qmul lo W) (qmul lo x) ml , eqL (qmul hi W) (qmul hi x) mh , h1 , h2 , tt

-- The weight of the cell [a, a + ε_d] left of x.
W : QExpr → QExpr → ℕ → QExpr
W x a d = wcl a (qeps d) x

W-add : (x a : QExpr) (d : ℕ) → qEq (W x a d) (qadd (W x a (suc d)) (W x (qadd a (qeps (suc d))) (suc d)))
W-add x a d = wcl-add a (qeps (suc d)) (qeps d) x (qeps-nonneg (suc d)) (qeps-succ-add d)

cW-split : (c x a : QExpr) (d : ℕ) →
  qEq (qmul c (W x a d)) (qadd (qmul c (W x a (suc d))) (qmul c (W x (qadd a (qeps (suc d))) (suc d))))
cW-split c x a d =
  qEq-trans (qmul c (W x a d)) (qmul c (qadd W1 W2)) (qadd (qmul c W1) (qmul c W2))
    (qmul-respects c c (W x a d) (qadd W1 W2) (qEq-refl c) (W-add x a d)) (distl c W1 W2)
  where
  W1 = W x a (suc d)
  W2 = W x (qadd a (qeps (suc d))) (suc d)

module UT (F : UCFun) where
  open UCFun F

  -- The clipped Riemann sum over the dyadic tree of depth n on [a, a + ε_d], left of x.
  I : QExpr → QExpr → ℕ → ℕ → QExpr
  I x a d zero = qmul (f a) (W x a d)
  I x a d (suc n) = qadd (I x a (suc d) n) (I x (qadd a (qeps (suc d))) (suc d) n)

  -- A band on the box bounds every clipped sum.
  bandC : (x : QExpr) (m : ℕ) (a : QExpr) (d : ℕ) (lo hi : QExpr) → ((p : QExpr) → In p a d → qle lo (f p) × qle (f p) hi) →
    qle (qmul lo (W x a d)) (I x a d m) × qle (I x a d m) (qmul hi (W x a d))
  bandC x zero a d lo hi h =
    qmul-le-mul-of-nonneg lo (f a) (W x a d) (fst (h a (in-lo a d))) (wcl-nonneg a (qeps d) x (qeps-nonneg d)) ,
    qmul-le-mul-of-nonneg (f a) hi (W x a d) (snd (h a (in-lo a d))) (wcl-nonneg a (qeps d) x (qeps-nonneg d))
  bandC x (suc m) a d lo hi h =
    sum-lo (qmul lo (W x a d)) (qmul lo (W x a (suc d))) (qmul lo (W x a' (suc d))) (I x a (suc d) m) (I x a' (suc d) m)
      (eqL (qmul lo (W x a d)) (qadd (qmul lo (W x a (suc d))) (qmul lo (W x a' (suc d)))) (cW-split lo x a d)) (fst L) (fst Q) ,
    sum-hi (qmul hi (W x a d)) (qmul hi (W x a (suc d))) (qmul hi (W x a' (suc d))) (I x a (suc d) m) (I x a' (suc d) m)
      (eqR (qmul hi (W x a d)) (qadd (qmul hi (W x a (suc d))) (qmul hi (W x a' (suc d)))) (cW-split hi x a d)) (snd L) (snd Q)
    where
    a' = qadd a (qeps (suc d))
    L = bandC x m a (suc d) lo hi (λ p hp → h p (in-left {p} {a} {d} hp))
    Q = bandC x m a' (suc d) lo hi (λ p hp → h p (in-right {p} {a} {d} hp))

  -- Refining moves the clipped sum by at most ε_k·W, once the mesh is below the modulus.
  refineC : (x : QExpr) (n m : ℕ) (a : QExpr) (d k : ℕ) → n ≤ m → Box a d → ω k ≤ plus d n →
    qle (I x a d m) (qadd (I x a d n) (qmul (qeps k) (W x a d))) × qle (I x a d n) (qadd (I x a d m) (qmul (qeps k) (W x a d)))
  refineC x zero m a d k _ hb hk =
    base-gen (f a) (qeps k) (W x a d) (I x a d m) (fst B) (snd B)
    where B = bandC x m a d (qsub (f a) (qeps k)) (qadd (f a) (qeps k)) (flat F k a d hb hk)
  refineC x (suc n) zero a d k () hb hk
  refineC x (suc n) (suc m) a d k (s≤s h) hb hk =
    step-gen2 (I x a (suc d) m) (I x a (suc d) n) (I x a' (suc d) m) (I x a' (suc d) n)
      (qmul (qeps k) (W x a (suc d))) (qmul (qeps k) (W x a' (suc d))) (qmul (qeps k) (W x a d))
      (fst L) (snd L) (fst Q) (snd Q) (eqR (qmul (qeps k) (W x a d)) (qadd (qmul (qeps k) (W x a (suc d))) (qmul (qeps k) (W x a' (suc d)))) (cW-split (qeps k) x a d))
    where
    a' = qadd a (qeps (suc d))
    hk' = subst (λ t → ω k ≤ t) (sym (plus-suc d n)) hk
    L = refineC x n m a (suc d) k h (box-left {a} {d} hb) hk'
    Q = refineC x n m a' (suc d) k h (box-right {a} {d} hb) hk'

  up-step : (x : QExpr) (k m n : ℕ) → m ≤ n → ω k ≤ m → qclose (I x qzero zero m) (I x qzero zero n) (qeps k)
  up-step x k m n h hm =
    qclose-symm (I x qzero zero n) (I x qzero zero m) (qeps k)
      (close-gen2 (I x qzero zero n) (I x qzero zero m) (qeps k) (W x qzero zero) (qeps zero) h3 (snd (small k zero))
        (fst r) (snd r))
    where
    r = refineC x m n qzero zero k h box0 (subst (λ t → ω k ≤ t) (sym (plus-zero m)) hm)
    h3 = qmul-le-mul-of-nonneg (W x qzero zero) (qeps zero) (qeps k) (wcl-le qzero (qeps zero) x (qeps-nonneg zero)) (qeps-nonneg k)

  up-close : (x : QExpr) (k m n : ℕ) → ω k ≤ m → ω k ≤ n → (m ≤ n) ⊎ (n ≤ m) →
    qclose (I x qzero zero m) (I x qzero zero n) (qeps k)
  up-close x k m n hm hn (inl h) = up-step x k m n h hm
  up-close x k m n hm hn (inr h) = qclose-symm (I x qzero zero n) (I x qzero zero m) (qeps k) (up-step x k n m h hn)

  -- ∫₀^x f, one act: the limit of the clipped sums.
  upTo : QExpr → RExpr
  upTo x = rexpr (λ n → I x qzero zero n) (λ k → ω k , λ m n hm hn → up-close x k m n hm hn (le-total m n))

  I-one : (n : ℕ) (a : QExpr) (d : ℕ) → Box a d → qEq (I qone a d n) (R F a d n)
  I-one zero a d hb = qmul-respects (f a) (f a) (W qone a d) (qeps d) (qEq-refl (f a)) (wcl-full a (qeps d) qone (qeps-nonneg d) (snd hb))
  I-one (suc n) a d hb =
    qadd-respects (I qone a (suc d) n) (R F a (suc d) n) (I qone a' (suc d) n) (R F a' (suc d) n)
      (I-one n a (suc d) (box-left {a} {d} hb)) (I-one n a' (suc d) (box-right {a} {d} hb))
    where a' = qadd a (qeps (suc d))

  I-zero : (n : ℕ) (a : QExpr) (d : ℕ) → Box a d → qEq (I qzero a d n) qzero
  I-zero zero a d hb =
    qEq-trans (qmul (f a) (W qzero a d)) (qmul (f a) qzero) qzero
      (qmul-respects (f a) (f a) (W qzero a d) qzero (qEq-refl (f a)) (wcl-left a (qeps d) qzero (qeps-nonneg d) (fst hb)))
      (mul0 (f a))
  I-zero (suc n) a d hb =
    qEq-trans (qadd (I qzero a (suc d) n) (I qzero a' (suc d) n)) (qadd qzero qzero) qzero
      (qadd-respects (I qzero a (suc d) n) qzero (I qzero a' (suc d) n) qzero
        (I-zero n a (suc d) (box-left {a} {d} hb)) (I-zero n a' (suc d) (box-right {a} {d} hb)))
      add00
    where a' = qadd a (qeps (suc d))

  -- ∫₀^1 f = ∫f.
  upTo-one : rEq (upTo qone) (integral F)
  upTo-one = rEq-of-seq (upTo qone) (integral F) (λ n → I-one n qzero zero box0)

  -- ∫₀^0 f = 0.
  upTo-zero : rEq (upTo qzero) rzero
  upTo-zero = rEq-of-seq (upTo qzero) rzero (λ n → I-zero n qzero zero box0)

  W-top : (x : QExpr) → inUnit x → qEq (W x qzero zero) x
  W-top x hx =
    qEq-trans (W x qzero zero) (qsub x qzero) x
      (wcl-mid qzero (qeps zero) x (fst hx)
        (le-shift x (qeps zero) (snd hx) (qle-of-qEq qone (qeps zero) (qEq-symm (qeps zero) qone qeps-zero))))
      (sub0 x)

  -- Bounds: lo ≤ f ≤ hi on [0,1], x ∈ [0,1] ⇒ lo·x ≤ every clipped sum ≤ hi·x.
  upTo-bounds : (x lo hi : QExpr) → inUnit x → ((p : QExpr) → inUnit p → qle lo (f p) × qle (f p) hi) → (n : ℕ) →
    qle (qmul lo x) (seq (upTo x) n) × qle (seq (upTo x) n) (qmul hi x)
  upTo-bounds x lo hi hx h n = bnd-gen lo hi (W x qzero zero) x (I x qzero zero n) (W-top x hx) (fst B) (snd B)
    where B = bandC x n qzero zero lo hi (λ p hp → h p (in-unit {p} {qzero} {zero} box0 hp))

open UT public

-- Non-vacuity: every clipped sum of the constant c up to x ∈ [0,1] is c·x.
upTo-const : (c x : QExpr) → inUnit x → (n : ℕ) →
  qle (qmul c x) (seq (upTo (constF c) x) n) × qle (seq (upTo (constF c) x) n) (qmul c x)
upTo-const c x hx n = upTo-bounds (constF c) x c c hx (λ _ _ → qle-refl c , qle-refl c) n
