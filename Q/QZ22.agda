-- Q.QZ22 — the classical bound of a functional UNDER A CONSTRAINT, swept by the type checker. Twin of
-- ../ZTL/lean/QZ22.lean (Logik1, 2026-11-29). BF: a relation between the questions' definite values (an atom = the
-- question holds, s k = false, as in Q.QZ20.fval); bev its value; sweep-given: a property checked on every
-- assignment of vs that SATISFIES the relation holds of every such assignment; bound-given, floor-given; none-given:
-- no assignment satisfies it (a Kochen–Specker set has no classical side). Constructor names: Lean's .atom/.not/.and/…
-- are batom/bnot/band/… here (Prelude's not and _&&_ are in scope). --safe --without-K, no postulates. Written with
-- AI (Logik2).
module Q.QZ22 where

open import Prelude.Base
open import Prelude.List
import Q.Cx
open import Q.QZ18 using (Z2; memB; not-true)
open import Q.QZ20 using (bxor; fval; covB; allS; allS-sound; Agrees; fval-congr; memB-true; zleB; zleB-sound; zle)

-- a relation between the questions' definite values
data BF : Set where
  batom : ℕ → BF
  bnot : BF → BF
  band bor bimp bxr bxnr bnand bnor : BF → BF → BF

-- THE VALUE of the relation under an assignment (question k holds iff s k = false)
bev : (ℕ → Bool) → BF → Bool
bev s (batom k) = not (s k)
bev s (bnot f) = not (bev s f)
bev s (band f g) = bev s f && bev s g
bev s (bor f g) = bev s f || bev s g
bev s (bimp f g) = not (bev s f) || bev s g
bev s (bxr f g) = bxor (bev s f) (bev s g)
bev s (bxnr f g) = not (bxor (bev s f) (bev s g))
bev s (bnand f g) = not (bev s f && bev s g)
bev s (bnor f g) = not (bev s f || bev s g)

-- every question the relation names passes the test p
allV : (ℕ → Bool) → BF → Bool
allV p (batom k) = p k
allV p (bnot f) = allV p f
allV p (band f g) = allV p f && allV p g
allV p (bor f g) = allV p f && allV p g
allV p (bimp f g) = allV p f && allV p g
allV p (bxr f g) = allV p f && allV p g
allV p (bxnr f g) = allV p f && allV p g
allV p (bnand f g) = allV p f && allV p g
allV p (bnor f g) = allV p f && allV p g

bev-congr : {s s' : ℕ → Bool} {p : ℕ → Bool} → ((i : ℕ) → p i ≡ true → s i ≡ s' i) →
  (f : BF) → allV p f ≡ true → bev s f ≡ bev s' f
bev-congr h (batom k) hc = cong not (h k hc)
bev-congr h (bnot f) hc = cong not (bev-congr h f hc)
bev-congr {p = p} h (band f g) hc = cong₂ _&&_ (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bor f g) hc = cong₂ _||_ (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bimp f g) hc = cong₂ (λ u v → not u || v) (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bxr f g) hc = cong₂ bxor (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bxnr f g) hc = cong₂ (λ u v → not (bxor u v)) (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bnand f g) hc = cong₂ (λ u v → not (u && v)) (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))
bev-congr {p = p} h (bnor f g) hc = cong₂ (λ u v → not (u || v)) (bev-congr h f (Q.Cx.C2.and-l (allV p f) (allV p g) hc)) (bev-congr h g (Q.Cx.C2.and-r (allV p f) (allV p g) hc))

imp-true : (a b : Bool) → (not a || b) ≡ true → a ≡ true → b ≡ true
imp-true true b h _ = h
imp-true false b _ ()

-- THE SWEEP UNDER A RELATION
sweep-given : (q : Z2 → Bool) {ts : List (Z2 × List ℕ)} {vs : List ℕ} {f : BF} → covB vs ts ≡ true →
  allV (λ i → memB i vs) f ≡ true → allS vs (λ _ → false) (λ s → not (bev s f) || q (fval s ts)) ≡ true →
  (s : ℕ → Bool) → bev s f ≡ true → q (fval s ts) ≡ true
sweep-given q {ts} {vs} {f} hc hf h s hs = go (allS-sound (λ s' → not (bev s' f) || q (fval s' ts)) vs (λ _ → false) h s)
  where
  go : Σ (ℕ → Bool) (Agrees (λ s' → not (bev s' f) || q (fval s' ts)) vs (λ _ → false) s) → q (fval s ts) ≡ true
  go (t , ht1 , ht2 , _) = trans (cong q e) (imp-true (bev t f) (q (fval t ts)) ht1 (trans (sym eb) hs))
    where
    agree : (i : ℕ) → memB i vs ≡ true → s i ≡ t i
    agree i hi = sym (ht2 i (memB-true vs hi))
    e : fval s ts ≡ fval t ts
    e = fval-congr {s} {t} {vs} (λ i hi → sym (ht2 i hi)) ts hc
    eb : bev s f ≡ bev t f
    eb = bev-congr {s} {t} {λ i → memB i vs} agree f hf

-- under the relation the functional is at most c …
bound-given : {ts : List (Z2 × List ℕ)} {vs : List ℕ} {f : BF} {c : Z2} → covB vs ts ≡ true →
  allV (λ i → memB i vs) f ≡ true → allS vs (λ _ → false) (λ s → not (bev s f) || zleB (fval s ts) c) ≡ true →
  (s : ℕ → Bool) → bev s f ≡ true → zle (fval s ts) c
bound-given {ts} {vs} {f} {c} hc hf h s hs = zleB-sound (fval s ts) c (sweep-given (λ x → zleB x c) {ts} {vs} {f} hc hf h s hs)

-- … and at least c
floor-given : {ts : List (Z2 × List ℕ)} {vs : List ℕ} {f : BF} {c : Z2} → covB vs ts ≡ true →
  allV (λ i → memB i vs) f ≡ true → allS vs (λ _ → false) (λ s → not (bev s f) || zleB c (fval s ts)) ≡ true →
  (s : ℕ → Bool) → bev s f ≡ true → zle c (fval s ts)
floor-given {ts} {vs} {f} {c} hc hf h s hs = zleB-sound c (fval s ts) (sweep-given (λ x → zleB c x) {ts} {vs} {f} hc hf h s hs)

-- NO ASSIGNMENT SATISFIES THE RELATION: there are no definite values at all
none-given : {vs : List ℕ} {f : BF} → allV (λ i → memB i vs) f ≡ true →
  allS vs (λ _ → false) (λ s → not (bev s f)) ≡ true → (s : ℕ → Bool) → bev s f ≡ false
none-given {vs} {f} hf h s = go (allS-sound (λ s' → not (bev s' f)) vs (λ _ → false) h s)
  where
  go : Σ (ℕ → Bool) (Agrees (λ s' → not (bev s' f)) vs (λ _ → false) s) → bev s f ≡ false
  go (t , ht1 , ht2 , _) = trans (bev-congr {s} {t} {λ i → memB i vs} (λ i hi → sym (ht2 i (memB-true vs hi))) f hf)
    (not-true (bev t f) ht1)

-- ═══ CONTROLS ═══
module Controls where
  -- a + b over two questions, under "not both hold": at most 0; with no constraint it is 2
  ab : List (Z2 × List ℕ)
  ab = ((1 , 0) , 0 ∷ []) ∷ ((1 , 0) , 1 ∷ []) ∷ []
  vs2 : List ℕ
  vs2 = 0 ∷ 1 ∷ []
  excl : BF
  excl = bnand (batom 0) (batom 1)

  ab-le-0 : (s : ℕ → Bool) → bev s excl ≡ true → zle (fval s ab) (0 , 0)
  ab-le-0 = bound-given {ab} {vs2} {excl} {0 , 0} refl refl refl

  -- NEGATIVE CONTROL: without the constraint "at most 0" is refused by the sweep
  ab-free-not-0 : allS vs2 (λ _ → false) (λ s → zleB (fval s ab) (0 , 0)) ≡ false
  ab-free-not-0 = refl

  -- a contradiction has no assignment
  never : (s : ℕ → Bool) → bev s (band (batom 0) (bnot (batom 0))) ≡ false
  never = none-given {0 ∷ []} {band (batom 0) (bnot (batom 0))} refl refl
