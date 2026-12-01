-- VR.Numbers.ZSlope — the derivative sign makes the value monotone, without the mean value theorem. Twin of
-- ../ZTL/lean/ZSlope.lean (2026-11-27). For expressions built from constants, quantities, +, −, × over VR's operational
-- rationals, both premises of ZTL.ZCertify are discharged: value-sound (the interval reading encloses the value) and
-- slope-sound (a derivative reading [l, h] in i gives l·d ≤ f(p') − f(p) ≤ h·d for points differing in i by d ≥ 0,
-- by the exact identity Δ(uv) = u(p')·Δv + v(p)·Δu — no limit, no intermediate point). Then certificate-sound-E: the
-- kernel's certificate rule with no premise left. Each arithmetic step is one `lin` certificate (tools/lincert.py).
-- Not ported: Lean's nonvacuity example (x² on [1, 2]). --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZSlope where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (atom; padd; pmul; pneg; pzero; pone; envOf)
open import VR.Meta.OCRNorm
open import VR.Numbers.Ordered using (qocr)
open import VR.Numbers.RationalsOp
open import VR.Numbers.RealsOp using (qsub; qmul-nonneg)
open import VR.Numbers.ZExp using (scale; qadd-le-add)
open import ZTL.ZCertify using (Ord; Point; Box; InBox; upd; endOf; Mono; upd-end-inbox; upd-at; Tree; Accepts; Leaf; interval;
  monotone; LeafOK; certificate-sound)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)

-- VR's operational rationals as a ZCertify order (total, decidable — no excluded middle used)
qOrd : Ord QExpr
qOrd = record { le = qle ; le-refl = qle-refl ; le-trans = λ {a} {b} {c} → qle-trans a b c ; le-total = qle-total }

-- expressions over indexed quantities
data E : Set where
  ec : QExpr → E
  ev : ℕ → E
  eadd esub emul : E → E → E

eval : Point QExpr → E → QExpr
eval p (ec c) = c
eval p (ev i) = p i
eval p (eadd u v) = qadd (eval p u) (eval p v)
eval p (esub u v) = qsub (eval p u) (eval p v)
eval p (emul u v) = qmul (eval p u) (eval p v)

-- the quantities an expression reads
Uses : E → ℕ → Set
Uses (ec _) j = ⊥
Uses (ev i) j = j ≡ i
Uses (eadd u v) j = Uses u j ⊎ Uses v j
Uses (esub u v) j = Uses u j ⊎ Uses v j
Uses (emul u v) j = Uses u j ⊎ Uses v j

-- the value depends on the quantities it reads only (ZCertify's dep)
eval-dep : (p q : Point QExpr) (e : E) → ((j : ℕ) → Uses e j → p j ≡ q j) → eval p e ≡ eval q e
eval-dep p q (ec c) h = refl
eval-dep p q (ev i) h = h i refl
eval-dep p q (eadd u v) h = cong₂ qadd (eval-dep p q u (λ j hj → h j (inl hj))) (eval-dep p q v (λ j hj → h j (inr hj)))
eval-dep p q (esub u v) h = cong₂ qsub (eval-dep p q u (λ j hj → h j (inl hj))) (eval-dep p q v (λ j hj → h j (inr hj)))
eval-dep p q (emul u v) h = cong₂ qmul (eval-dep p q u (λ j hj → h j (inl hj))) (eval-dep p q v (λ j hj → h j (inr hj)))

-- ── the four corners bound a product ────────────────────────────────────────
Corners : QExpr → QExpr → QExpr → QExpr → QExpr → QExpr → Set
Corners l h a1 a2 b1 b2 =
  (qle l (qmul a1 b1) × qle l (qmul a1 b2) × qle l (qmul a2 b1) × qle l (qmul a2 b2)) ×
  (qle (qmul a1 b1) h × qle (qmul a1 b2) h × qle (qmul a2 b1) h × qle (qmul a2 b2) h)

nn-sub : {x y : QExpr} → qle x y → qle qzero (qsub y x)
nn-sub {x} {y} h = lin (envOf qzero (x ∷ y ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) (h , tt) refl

neg-nn : {x : QExpr} → qle x qzero → qle qzero (qneg x)
neg-nn {x} h = lin (envOf qzero (x ∷ [])) (((atom 0) , pzero) ∷ []) (1 ∷ []) 0 0 pzero (pneg (atom 0)) (h , tt) refl

-- below the corners is below every product of the box
mul-lo : {a1 a2 b1 b2 a b l : QExpr} → qle a1 a → qle a a2 → qle b1 b → qle b b2 →
  qle l (qmul a1 b1) → qle l (qmul a1 b2) → qle l (qmul a2 b1) → qle l (qmul a2 b2) → qle l (qmul a b)
mul-lo {a1} {a2} {b1} {b2} {a} {b} {l} ha1 ha2 hb1 hb2 c11 c12 c21 c22 = go (qle-total qzero b) (qle-total qzero a1) (qle-total qzero a2)
  where
  go : (qle qzero b ⊎ qle b qzero) → (qle qzero a1 ⊎ qle a1 qzero) → (qle qzero a2 ⊎ qle a2 qzero) → qle l (qmul a b)
  go (inl hb) (inl ha) _ = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ l ∷ [])) ((pzero , (pmul (padd (atom 4) (pneg (atom 0))) (atom 5))) ∷ (pzero , (pmul (atom 0) (padd (atom 5) (pneg (atom 2))))) ∷ ((atom 6) , (pmul (atom 0) (atom 2))) ∷ ((atom 6) , (pmul (atom 0) (atom 3))) ∷ ((atom 6) , (pmul (atom 1) (atom 2))) ∷ ((atom 6) , (pmul (atom 1) (atom 3))) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 (atom 6) (pmul (atom 4) (atom 5)) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a a1) b (nn-sub {a1} {a} ha1) hb
    f2 = qmul-nonneg a1 (qsub b b1) ha (nn-sub {b1} {b} hb1)
  go (inl hb) (inr ha) _ = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ l ∷ [])) ((pzero , (pmul (padd (atom 4) (pneg (atom 0))) (atom 5))) ∷ (pzero , (pmul (pneg (atom 0)) (padd (atom 3) (pneg (atom 5))))) ∷ ((atom 6) , (pmul (atom 0) (atom 2))) ∷ ((atom 6) , (pmul (atom 0) (atom 3))) ∷ ((atom 6) , (pmul (atom 1) (atom 2))) ∷ ((atom 6) , (pmul (atom 1) (atom 3))) ∷ []) (1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 (atom 6) (pmul (atom 4) (atom 5)) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a a1) b (nn-sub {a1} {a} ha1) hb
    f2 = qmul-nonneg (qneg a1) (qsub b2 b) (neg-nn {a1} ha) (nn-sub {b} {b2} hb2)
  go (inr hb) _ (inl ha) = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ l ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 4))) (pneg (atom 5)))) ∷ (pzero , (pmul (atom 1) (padd (atom 5) (pneg (atom 2))))) ∷ ((atom 6) , (pmul (atom 0) (atom 2))) ∷ ((atom 6) , (pmul (atom 0) (atom 3))) ∷ ((atom 6) , (pmul (atom 1) (atom 2))) ∷ ((atom 6) , (pmul (atom 1) (atom 3))) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (atom 6) (pmul (atom 4) (atom 5)) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a2 a) (qneg b) (nn-sub {a} {a2} ha2) (neg-nn {b} hb)
    f2 = qmul-nonneg a2 (qsub b b1) ha (nn-sub {b1} {b} hb1)
  go (inr hb) _ (inr ha) = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ l ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 4))) (pneg (atom 5)))) ∷ (pzero , (pmul (pneg (atom 1)) (padd (atom 3) (pneg (atom 5))))) ∷ ((atom 6) , (pmul (atom 0) (atom 2))) ∷ ((atom 6) , (pmul (atom 0) (atom 3))) ∷ ((atom 6) , (pmul (atom 1) (atom 2))) ∷ ((atom 6) , (pmul (atom 1) (atom 3))) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (atom 6) (pmul (atom 4) (atom 5)) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a2 a) (qneg b) (nn-sub {a} {a2} ha2) (neg-nn {b} hb)
    f2 = qmul-nonneg (qneg a2) (qsub b2 b) (neg-nn {a2} ha) (nn-sub {b} {b2} hb2)

-- above the corners is above every product of the box
mul-hi : {a1 a2 b1 b2 a b h : QExpr} → qle a1 a → qle a a2 → qle b1 b → qle b b2 →
  qle (qmul a1 b1) h → qle (qmul a1 b2) h → qle (qmul a2 b1) h → qle (qmul a2 b2) h → qle (qmul a b) h
mul-hi {a1} {a2} {b1} {b2} {a} {b} {h} ha1 ha2 hb1 hb2 c11 c12 c21 c22 = go (qle-total qzero b) (qle-total qzero a1) (qle-total qzero a2)
  where
  go : (qle qzero b ⊎ qle b qzero) → (qle qzero a1 ⊎ qle a1 qzero) → (qle qzero a2 ⊎ qle a2 qzero) → qle (qmul a b) h
  go (inl hb) _ (inl ha) = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ h ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 4))) (atom 5))) ∷ (pzero , (pmul (atom 1) (padd (atom 3) (pneg (atom 5))))) ∷ ((pmul (atom 0) (atom 2)) , (atom 6)) ∷ ((pmul (atom 0) (atom 3)) , (atom 6)) ∷ ((pmul (atom 1) (atom 2)) , (atom 6)) ∷ ((pmul (atom 1) (atom 3)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ 1 ∷ []) 0 0 (pmul (atom 4) (atom 5)) (atom 6) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a2 a) b (nn-sub {a} {a2} ha2) hb
    f2 = qmul-nonneg a2 (qsub b2 b) ha (nn-sub {b} {b2} hb2)
  go (inl hb) _ (inr ha) = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ h ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg (atom 4))) (atom 5))) ∷ (pzero , (pmul (pneg (atom 1)) (padd (atom 5) (pneg (atom 2))))) ∷ ((pmul (atom 0) (atom 2)) , (atom 6)) ∷ ((pmul (atom 0) (atom 3)) , (atom 6)) ∷ ((pmul (atom 1) (atom 2)) , (atom 6)) ∷ ((pmul (atom 1) (atom 3)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 0 ∷ 1 ∷ 0 ∷ []) 0 0 (pmul (atom 4) (atom 5)) (atom 6) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a2 a) b (nn-sub {a} {a2} ha2) hb
    f2 = qmul-nonneg (qneg a2) (qsub b b1) (neg-nn {a2} ha) (nn-sub {b1} {b} hb1)
  go (inr hb) (inl ha) _ = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ h ∷ [])) ((pzero , (pmul (padd (atom 4) (pneg (atom 0))) (pneg (atom 5)))) ∷ (pzero , (pmul (atom 0) (padd (atom 3) (pneg (atom 5))))) ∷ ((pmul (atom 0) (atom 2)) , (atom 6)) ∷ ((pmul (atom 0) (atom 3)) , (atom 6)) ∷ ((pmul (atom 1) (atom 2)) , (atom 6)) ∷ ((pmul (atom 1) (atom 3)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 0 ∷ 1 ∷ 0 ∷ 0 ∷ []) 0 0 (pmul (atom 4) (atom 5)) (atom 6) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a a1) (qneg b) (nn-sub {a1} {a} ha1) (neg-nn {b} hb)
    f2 = qmul-nonneg a1 (qsub b2 b) ha (nn-sub {b} {b2} hb2)
  go (inr hb) (inr ha) _ = lin (envOf qzero (a1 ∷ a2 ∷ b1 ∷ b2 ∷ a ∷ b ∷ h ∷ [])) ((pzero , (pmul (padd (atom 4) (pneg (atom 0))) (pneg (atom 5)))) ∷ (pzero , (pmul (pneg (atom 0)) (padd (atom 5) (pneg (atom 2))))) ∷ ((pmul (atom 0) (atom 2)) , (atom 6)) ∷ ((pmul (atom 0) (atom 3)) , (atom 6)) ∷ ((pmul (atom 1) (atom 2)) , (atom 6)) ∷ ((pmul (atom 1) (atom 3)) , (atom 6)) ∷ []) (1 ∷ 1 ∷ 1 ∷ 0 ∷ 0 ∷ 0 ∷ []) 0 0 (pmul (atom 4) (atom 5)) (atom 6) (f1 , f2 , c11 , c12 , c21 , c22 , tt) refl
    where
    f1 = qmul-nonneg (qsub a a1) (qneg b) (nn-sub {a1} {a} ha1) (neg-nn {b} hb)
    f2 = qmul-nonneg (qneg a1) (qsub b b1) (neg-nn {a1} ha) (nn-sub {b1} {b} hb1)

-- ── the value reading ───────────────────────────────────────────────────────
-- what the kernel checks of an interval reading [l, h] of e over the piece B
data VRead (B : Box QExpr) : E → QExpr → QExpr → Set where
  v-const : {c l h : QExpr} → qle l c → qle c h → VRead B (ec c) l h
  v-var : {i : ℕ} {l h : QExpr} → qle l (fst (B i)) → qle (snd (B i)) h → VRead B (ev i) l h
  v-add : {u v : E} {l1 h1 l2 h2 l h : QExpr} → VRead B u l1 h1 → VRead B v l2 h2 →
    qle l (qadd l1 l2) → qle (qadd h1 h2) h → VRead B (eadd u v) l h
  v-sub : {u v : E} {l1 h1 l2 h2 l h : QExpr} → VRead B u l1 h1 → VRead B v l2 h2 →
    qle l (qsub l1 h2) → qle (qsub h1 l2) h → VRead B (esub u v) l h
  v-mul : {u v : E} {l1 h1 l2 h2 l h : QExpr} → VRead B u l1 h1 → VRead B v l2 h2 →
    Corners l h l1 h1 l2 h2 → VRead B (emul u v) l h

-- THE INTERVAL READING ENCLOSES THE VALUE (ZCertify's iv-sound, for this grammar)
value-sound : {B : Box QExpr} {p : Point QExpr} → InBox qOrd B p → {e : E} {l h : QExpr} → VRead B e l h →
  qle l (eval p e) × qle (eval p e) h
value-sound hp (v-const h1 h2) = h1 , h2
value-sound {B} {p} hp (v-var {i} {l} {h} h1 h2) = qle-trans l (fst (B i)) (p i) h1 (fst (hp i)) , qle-trans (p i) (snd (B i)) h (snd (hp i)) h2
value-sound {B} {p} hp (v-add {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) =
  qle-trans l (qadd l1 l2) (qadd U V) hl (qadd-le-add {l1} {U} {l2} {V} (fst ih1) (fst ih2)) ,
  qle-trans (qadd U V) (qadd h1 h2) h (qadd-le-add {U} {h1} {V} {h2} (snd ih1) (snd ih2)) hh
  where
  U = eval p u ; V = eval p v
  ih1 = value-sound {B} {p} hp r1 ; ih2 = value-sound {B} {p} hp r2
value-sound {B} {p} hp (v-sub {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) = lin (envOf qzero (l ∷ l1 ∷ h2 ∷ U ∷ V ∷ [])) (((atom 0) , (padd (atom 1) (pneg (atom 2)))) ∷ ((atom 1) , (atom 3)) ∷ ((atom 4) , (atom 2)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (atom 0) (padd (atom 3) (pneg (atom 4))) (hl , a1 , b2 , tt) refl , lin (envOf qzero (h ∷ h1 ∷ l2 ∷ U ∷ V ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ ((atom 3) , (atom 1)) ∷ ((atom 2) , (atom 4)) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (atom 3) (pneg (atom 4))) (atom 0) (hh , a2 , b1 , tt) refl
  where
  U = eval p u ; V = eval p v
  ih1 = value-sound {B} {p} hp r1 ; ih2 = value-sound {B} {p} hp r2
  a1 = fst ih1 ; a2 = snd ih1 ; b1 = fst ih2 ; b2 = snd ih2
value-sound {B} {p} hp (v-mul {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hc) =
  mul-lo {l1} {h1} {l2} {h2} {eval p u} {eval p v} {l} (fst ih1) (snd ih1) (fst ih2) (snd ih2)
    (fst (fst hc)) (fst (snd (fst hc))) (fst (snd (snd (fst hc)))) (snd (snd (snd (fst hc)))) ,
  mul-hi {l1} {h1} {l2} {h2} {eval p u} {eval p v} {h} (fst ih1) (snd ih1) (fst ih2) (snd ih2)
    (fst (snd hc)) (fst (snd (snd hc))) (fst (snd (snd (snd hc)))) (snd (snd (snd (snd hc))))
  where
  ih1 = value-sound {B} {p} hp r1 ; ih2 = value-sound {B} {p} hp r2

-- ── the derivative reading and the slope ────────────────────────────────────
-- the sum rule, and the product rule U·Dv + V·Du with each product interval checked at its corners
data DRead (B : Box QExpr) (i : ℕ) : E → QExpr → QExpr → Set where
  d-const : {c l h : QExpr} → qle l qzero → qle qzero h → DRead B i (ec c) l h
  d-self : {l h : QExpr} → qle l qone → qle qone h → DRead B i (ev i) l h
  d-other : {j : ℕ} {l h : QExpr} → ¬ (j ≡ i) → qle l qzero → qle qzero h → DRead B i (ev j) l h
  d-add : {u v : E} {l1 h1 l2 h2 l h : QExpr} → DRead B i u l1 h1 → DRead B i v l2 h2 →
    qle l (qadd l1 l2) → qle (qadd h1 h2) h → DRead B i (eadd u v) l h
  d-sub : {u v : E} {l1 h1 l2 h2 l h : QExpr} → DRead B i u l1 h1 → DRead B i v l2 h2 →
    qle l (qsub l1 h2) → qle (qsub h1 l2) h → DRead B i (esub u v) l h
  d-mul : {u v : E} {lu hu lv hv du1 du2 dv1 dv2 m1 M1 m2 M2 l h : QExpr} →
    VRead B u lu hu → VRead B v lv hv → DRead B i u du1 du2 → DRead B i v dv1 dv2 →
    Corners m1 M1 lu hu dv1 dv2 → Corners m2 M2 lv hv du1 du2 →
    qle l (qadd m1 m2) → qle (qadd M1 M2) h → DRead B i (emul u v) l h

-- a corner bound, scaled: m below the corners of [a1,a2] × [b1,b2], a in [a1, a2], t in [b1·d, b2·d], d ≥ 0
scaled : {a1 a2 a b1 b2 t d m M : QExpr} → qle a1 a → qle a a2 → qle qzero d → qle (qmul b1 d) t → qle t (qmul b2 d) →
  Corners m M a1 a2 b1 b2 → qle (qmul m d) (qmul a t) × qle (qmul a t) (qmul M d)
scaled {a1} {a2} {a} {b1} {b2} {t} {d} {m} {M} ha1 ha2 hd ht1 ht2 hc =
  mul-lo {a1} {a2} {qmul b1 d} {qmul b2 d} {a} {t} {qmul m d} ha1 ha2 ht1 ht2
    (lo {a1} {b1} (fst (fst hc))) (lo {a1} {b2} (fst (snd (fst hc)))) (lo {a2} {b1} (fst (snd (snd (fst hc))))) (lo {a2} {b2} (snd (snd (snd (fst hc))))) ,
  mul-hi {a1} {a2} {qmul b1 d} {qmul b2 d} {a} {t} {qmul M d} ha1 ha2 ht1 ht2
    (hi {a1} {b1} (fst (snd hc))) (hi {a1} {b2} (fst (snd (snd hc)))) (hi {a2} {b1} (fst (snd (snd (snd hc))))) (hi {a2} {b2} (snd (snd (snd (snd hc)))))
  where
  lo : {x y : QExpr} → qle m (qmul x y) → qle (qmul m d) (qmul x (qmul y d))
  lo {x} {y} h = qle-respects (qmul m d) (qmul m d) (qmul (qmul x y) d) (qmul x (qmul y d)) (qEq-refl (qmul m d)) (qmul-assoc x y d)
                   (scale {m} {qmul x y} {d} h hd)
  hi : {x y : QExpr} → qle (qmul x y) M → qle (qmul x (qmul y d)) (qmul M d)
  hi {x} {y} h = qle-respects (qmul (qmul x y) d) (qmul x (qmul y d)) (qmul M d) (qmul M d) (qmul-assoc x y d) (qEq-refl (qmul M d))
                   (scale {qmul x y} {M} {d} h hd)

-- THE SLOPE: two points of the piece differing only in quantity i, by d = p' i − p i ≥ 0; a derivative reading [l, h]
-- in i: l·d ≤ f(p') − f(p) ≤ h·d. Induction on the reading; the product step is Δ(uv) = u(p')·Δv + v(p)·Δu.
slope-sound : {B : Box QExpr} {i : ℕ} {p p' : Point QExpr} → InBox qOrd B p → InBox qOrd B p' → ((j : ℕ) → ¬ (j ≡ i) → p' j ≡ p j) →
  qle qzero (qsub (p' i) (p i)) → {e : E} {l h : QExpr} → DRead B i e l h →
  qle (qmul l (qsub (p' i) (p i))) (qsub (eval p' e) (eval p e)) × qle (qsub (eval p' e) (eval p e)) (qmul h (qsub (p' i) (p i)))
slope-sound {B} {i} {p} {p'} hp hp' hfix hd (d-const {c} {l} {h} hl hh) = lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (pneg (atom 0)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (atom 2) (pneg (atom 2))) (f1 , tt) refl , lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 2))) (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (f2 , tt) refl
  where
  Pp = p' i ; P = p i
  f1 = qmul-nonneg (qneg l) (qsub Pp P) (neg-nn {l} hl) hd
  f2 = qmul-nonneg h (qsub Pp P) hh hd
slope-sound {B} {i} {p} {p'} hp hp' hfix hd (d-self {l} {h} hl hh) = lin (envOf qzero (l ∷ h ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (padd pone (pneg (atom 0))) (padd (atom 2) (pneg (atom 3))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 2) (pneg (atom 3)))) (padd (atom 2) (pneg (atom 3))) (f1 , tt) refl , lin (envOf qzero (l ∷ h ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (padd (atom 1) (pneg pone)) (padd (atom 2) (pneg (atom 3))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 3))) (pmul (atom 1) (padd (atom 2) (pneg (atom 3)))) (f2 , tt) refl
  where
  Pp = p' i ; P = p i
  f1 = qmul-nonneg (qsub qone l) (qsub Pp P) (lin (envOf qzero (l ∷ [])) (((atom 0) , pone) ∷ []) (1 ∷ []) 0 0 pzero (padd pone (pneg (atom 0))) (hl , tt) refl) hd
  f2 = qmul-nonneg (qsub h qone) (qsub Pp P) (lin (envOf qzero (h ∷ [])) ((pone , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg pone)) (hh , tt) refl) hd
slope-sound {B} {i} {p} {p'} hp hp' hfix hd (d-other {j} {l} {h} hj hl hh) =
  subst (λ z → qle (qmul l (qsub (p' i) (p i))) (qsub z (p j)) × qle (qsub z (p j)) (qmul h (qsub (p' i) (p i))))
    (sym (hfix j hj)) (lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (pneg (atom 0)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (atom 2) (pneg (atom 2))) (f1 , tt) refl , lin (envOf qzero (l ∷ h ∷ c ∷ Pp ∷ P ∷ [])) ((pzero , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ []) 0 0 (padd (atom 2) (pneg (atom 2))) (pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) (f2 , tt) refl)
  where
  Pp = p' i ; P = p i ; c = p j
  f1 = qmul-nonneg (qneg l) (qsub Pp P) (neg-nn {l} hl) hd
  f2 = qmul-nonneg h (qsub Pp P) hh hd
slope-sound {B} {i} {p} {p'} hp hp' hfix hd (d-add {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) = lin (envOf qzero (l ∷ l1 ∷ l2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 5) (pneg (atom 6)))) ∷ ((pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 7) (pneg (atom 8)))) ∷ ((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (padd (atom 5) (atom 7)) (pneg (padd (atom 6) (atom 8)))) ((fst ih1) , (fst ih2) , s1 , tt) refl , lin (envOf qzero (h ∷ h1 ∷ h2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((padd (atom 5) (pneg (atom 6))) , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ ((padd (atom 7) (pneg (atom 8))) , (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 5) (atom 7)) (pneg (padd (atom 6) (atom 8)))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) ((snd ih1) , (snd ih2) , s2 , tt) refl
  where
  Pp = p' i ; P = p i ; Up = eval p' u ; U = eval p u ; Vp = eval p' v ; V = eval p v
  ih1 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r2
  s1 = scale {l} {qadd l1 l2} {qsub Pp P} hl hd
  s2 = scale {qadd h1 h2} {h} {qsub Pp P} hh hd
slope-sound {B} {i} {p} {p'} hp hp' hfix hd (d-sub {u} {v} {l1} {h1} {l2} {h2} {l} {h} r1 r2 hl hh) = lin (envOf qzero (l ∷ l1 ∷ h2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 5) (pneg (atom 6)))) ∷ ((padd (atom 7) (pneg (atom 8))) , (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (padd (atom 5) (pneg (atom 7))) (pneg (padd (atom 6) (pneg (atom 8))))) ((fst ih1) , (snd ih2) , s1 , tt) refl , lin (envOf qzero (h ∷ h1 ∷ l2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((padd (atom 5) (pneg (atom 6))) , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) , (padd (atom 7) (pneg (atom 8)))) ∷ ((pmul (padd (atom 1) (pneg (atom 2))) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (padd (atom 5) (pneg (atom 7))) (pneg (padd (atom 6) (pneg (atom 8))))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) ((snd ih1) , (fst ih2) , s2 , tt) refl
  where
  Pp = p' i ; P = p i ; Up = eval p' u ; U = eval p u ; Vp = eval p' v ; V = eval p v
  ih1 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r2
  s1 = scale {l} {qsub l1 h2} {qsub Pp P} hl hd
  s2 = scale {qsub h1 l2} {h} {qsub Pp P} hh hd
slope-sound {B} {i} {p} {p'} hp hp' hfix hd
  (d-mul {u} {v} {lu} {hu} {lv} {hv} {du1} {du2} {dv1} {dv2} {m1} {M1} {m2} {M2} {l} {h} ru rv r1 r2 c1 c2 hl hh) = lin (envOf qzero (l ∷ m1 ∷ m2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((pmul (atom 1) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 5) (padd (atom 7) (pneg (atom 8))))) ∷ ((pmul (atom 2) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 8) (padd (atom 5) (pneg (atom 6))))) ∷ ((pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) , (pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) (padd (pmul (atom 5) (atom 7)) (pneg (pmul (atom 6) (atom 8)))) ((fst K1) , (fst K2) , s1 , tt) refl , lin (envOf qzero (h ∷ M1 ∷ M2 ∷ Pp ∷ P ∷ Up ∷ U ∷ Vp ∷ V ∷ [])) (((pmul (atom 5) (padd (atom 7) (pneg (atom 8)))) , (pmul (atom 1) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (atom 8) (padd (atom 5) (pneg (atom 6)))) , (pmul (atom 2) (padd (atom 3) (pneg (atom 4))))) ∷ ((pmul (padd (atom 1) (atom 2)) (padd (atom 3) (pneg (atom 4)))) , (pmul (atom 0) (padd (atom 3) (pneg (atom 4))))) ∷ []) (1 ∷ 1 ∷ 1 ∷ []) 0 0 (padd (pmul (atom 5) (atom 7)) (pneg (pmul (atom 6) (atom 8)))) (pmul (atom 0) (padd (atom 3) (pneg (atom 4)))) ((snd K1) , (snd K2) , s2 , tt) refl
  where
  Pp = p' i ; P = p i ; Up = eval p' u ; U = eval p u ; Vp = eval p' v ; V = eval p v
  D = qsub Pp P
  ih1 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r1 ; ih2 = slope-sound {B} {i} {p} {p'} hp hp' hfix hd r2
  vu = value-sound {B} {p'} hp' ru ; vv = value-sound {B} {p} hp rv
  K1 = scaled {lu} {hu} {Up} {dv1} {dv2} {qsub Vp V} {D} {m1} {M1} (fst vu) (snd vu) hd (fst ih2) (snd ih2) c1
  K2 = scaled {lv} {hv} {V} {du1} {du2} {qsub Up U} {D} {m2} {M2} (fst vv) (snd vv) hd (fst ih1) (snd ih1) c2
  s1 = scale {l} {qadd m1 m2} {D} hl hd
  s2 = scale {qadd M1 M2} {h} {D} hh hd

-- ── monotone: ZCertify.Mono, proved ─────────────────────────────────────────
upd-other : (p : Point QExpr) (i : ℕ) (v : QExpr) (j : ℕ) → ¬ (j ≡ i) → upd p i v j ≡ p j
upd-other p i v j hj with j ≟ℕ i
... | yes e = ⊥-elim (hj e)
... | no _ = refl

-- a derivative read non-negative: moving i to the top of its interval never lowers the value
mono-up : {B : Box QExpr} {i : ℕ} {e : E} {l h : QExpr} → DRead B i e l h → qle qzero l → Mono qOrd qOrd (λ p → eval p e) B i true
mono-up {B} {i} {e} {l} {h} r hl p hp = lin (envOf qzero (l ∷ Pp ∷ P ∷ Ep ∷ Ev ∷ [])) (((pmul (atom 0) (padd (atom 1) (pneg (atom 2)))) , (padd (atom 3) (pneg (atom 4)))) ∷ (pzero , (pmul (atom 0) (padd (atom 1) (pneg (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 4) (atom 3) (s , f , tt) refl
  where
  p' = upd p i (endOf B true i)
  hp' = upd-end-inbox qOrd {B} {p} i true hp
  Pi = p i ; T = snd (B i)
  hd : qle qzero (qsub (p' i) (p i))
  hd = subst (λ z → qle qzero (qsub z (p i))) (sym (upd-at p i (endOf B true i))) (lin (envOf qzero (Pi ∷ T ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 1) (pneg (atom 0))) ((snd (hp i)) , tt) refl)
  s = fst (slope-sound {B} {i} {p} {p'} hp hp' (upd-other p i (endOf B true i)) hd r)
  f = qmul-nonneg l (qsub (p' i) (p i)) hl hd
  Pp = p' i ; P = p i ; Ep = eval p' e ; Ev = eval p e

-- a derivative read non-positive: moving i to the bottom of its interval never lowers the value
mono-down : {B : Box QExpr} {i : ℕ} {e : E} {l h : QExpr} → DRead B i e l h → qle h qzero → Mono qOrd qOrd (λ p → eval p e) B i false
mono-down {B} {i} {e} {l} {h} r hh p hp = lin (envOf qzero (h ∷ Pi ∷ Q ∷ Ep ∷ Eq ∷ [])) (((padd (atom 3) (pneg (atom 4))) , (pmul (atom 0) (padd (atom 1) (pneg (atom 2))))) ∷ (pzero , (pmul (pneg (atom 0)) (padd (atom 1) (pneg (atom 2))))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 3) (atom 4) (s , f , tt) refl
  where
  q = upd p i (endOf B false i)
  hq = upd-end-inbox qOrd {B} {p} i false hp
  Pi = p i ; T = fst (B i) ; Q = q i
  hd : qle qzero (qsub (p i) (q i))
  hd = subst (λ z → qle qzero (qsub (p i) z)) (sym (upd-at p i (endOf B false i))) (lin (envOf qzero (Pi ∷ T ∷ [])) (((atom 1) , (atom 0)) ∷ []) (1 ∷ []) 0 0 pzero (padd (atom 0) (pneg (atom 1))) ((fst (hp i)) , tt) refl)
  s = snd (slope-sound {B} {i} {q} {p} hq hp (λ j hj → sym (upd-other p i (endOf B false i) j hj)) hd r)
  f = qmul-nonneg (qneg h) (qsub (p i) (q i)) (neg-nn {h} hh) hd
  Ep = eval p e ; Eq = eval q e

-- ── the certificate rule, with no premise left ──────────────────────────────
IvOK : E → QExpr → Box QExpr → Set
IvOK e c B = Σ QExpr (λ l → Σ QExpr (λ h → VRead B e l h × qle h c))

DerivOK : E → Box QExpr → ℕ → Bool → Set
DerivOK e B i true = Σ QExpr (λ l → Σ QExpr (λ h → DRead B i e l h × qle qzero l))
DerivOK e B i false = Σ QExpr (λ l → Σ QExpr (λ h → DRead B i e l h × qle h qzero))

-- THE CERTIFICATE RULE IS SOUND, PREMISE-FREE, for + − × over VR's operational rationals
certificate-sound-E : (e : E) (ns : List ℕ) (c : QExpr) → ((j : ℕ) → Uses e j → j ∈ ns) →
  (t : Tree QExpr Leaf) (B : Box QExpr) → Accepts (LeafOK qOrd (λ p → eval p e) ns c (IvOK e c) (DerivOK e)) B t →
  (p : Point QExpr) → InBox qOrd B p → qle (eval p e) c
certificate-sound-E e ns c hns =
  certificate-sound qOrd qOrd (λ p → eval p e) ns c (λ p q h → eval-dep p q e (λ j hj → h j (hns j hj))) (IvOK e c) (DerivOK e) ivs ds
  where
  ivs : (B : Box QExpr) → IvOK e c B → (p : Point QExpr) → InBox qOrd B p → qle (eval p e) c
  ivs B (l , (h , (r , hc))) p hp = qle-trans (eval p e) h c (snd (value-sound {B} {p} hp r)) hc
  ds : (B : Box QExpr) (i : ℕ) (s : Bool) → DerivOK e B i s → Mono qOrd qOrd (λ p → eval p e) B i s
  ds B i true (l , (h , (r , hl))) = mono-up r hl
  ds B i false (l , (h , (r , hh))) = mono-down r hh
