{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Generation — N20: a principle of ACTS, taken whole, is clean (curator 2026-12-16).
-- Twin of ../VR/VRCycle/VR/SetsNaive/Generation.lean. A principle = start + step; membership in the generated totality
-- on ZTL ground (least fixed point: T = start or step of a T; F = not start and every predecessor F).
--   clean               : a FREE principle over objects made by finitely many acts (Acc) decides EVERY object;
--   gabsolute           : a clean value is the same in every consistent fixed point (one object, not a choice);
--   whole-induction     : one act on the whole;
--   loop-free, given-not-acc, loop-quarantine, loop-underdetermined : the loop principle is free too, but its given
--                         object is not made by acts and sits in a truth-teller cell (UNDERDETERMINED, not PARADOX);
--   act-vs-description  : side by side with N15 (ω by description has no earned member).
-- Known mathematics (inductive definitions); new is only its placement on ZTL's ground next to N15/N19.
module VR.Sets.Naive.Generation where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground using (Val)
open import VR.Sets.Naive.OmegaN using (natω; omega-no-earned-member)

record Principle (A : Set) : Set where
  constructor mkP
  field
    start : A
    step : A → A
open Principle public

GJump : {A : Set} → Principle A → (Bool → A → Set) → Bool → A → Set
GJump {A} G P true x = (x ≡ start G) ⊎ Σ A (λ y → (x ≡ step G y) × P true y)
GJump {A} G P false x = ¬ (x ≡ start G) × ((y : A) → x ≡ step G y → P false y)

data GMem {A : Set} (G : Principle A) : Bool → A → Set where
  inStart : {x : A} → x ≡ start G → GMem G true x
  inStep : {x : A} (y : A) → x ≡ step G y → GMem G true y → GMem G true x
  out : {x : A} → ¬ (x ≡ start G) → ((y : A) → x ≡ step G y → GMem G false y) → GMem G false x

module General {A : Set} (G : Principle A) where

  fix-to : {b : Bool} {x : A} → GMem G b x → GJump G (GMem G) b x
  fix-to (inStart e) = inl e
  fix-to (inStep y e h) = inr (y , e , h)
  fix-to (out a f) = a , f

  fix-from : (b : Bool) (x : A) → GJump G (GMem G) b x → GMem G b x
  fix-from true x (inl e) = inStart e
  fix-from true x (inr (y , e , h)) = inStep y e h
  fix-from false x (a , f) = out a f

  gmem-fix : (b : Bool) (x : A) → GMem G b x ↔ GJump G (GMem G) b x
  gmem-fix b x = mk↔ fix-to (fix-from b x)

  -- Consistency (any principle).
  gconsistent : {b : Bool} {x : A} → GMem G b x → GMem G (not b) x → ⊥
  gconsistent (inStart e) (out a _) = a e
  gconsistent (inStep y e h) (out _ f) = gconsistent h (f y e)
  gconsistent (out a f) (inStart e) = a e
  gconsistent (out a f) (inStep y e h) = gconsistent (f y e) h

  record GFix : Set₁ where
    field
      gP : Bool → A → Set
      gfix : (b : Bool) (x : A) → gP b x ↔ GJump G gP b x
      gcons : (x : A) → gP true x → gP false x → ⊥
  open GFix public

  gleast : GFix
  gleast = record { gP = GMem G ; gfix = gmem-fix ; gcons = λ _ h h' → gconsistent h h' }

  gmem-least : (M : GFix) {b : Bool} {x : A} → GMem G b x → gP M b x
  gmem-least M {x = x} (inStart e) = from (gfix M true x) (inl e)
  gmem-least M {x = x} (inStep y e h) = from (gfix M true x) (inr (y , e , gmem-least M h))
  gmem-least M {x = x} (out a f) = from (gfix M false x) (a , λ y e → gmem-least M (f y e))

  -- Absoluteness: a grounded value holds in every consistent fixed point, its opposite in none.
  gabsolute : (M : GFix) {b : Bool} {x : A} → GMem G b x → gP M b x × ¬ gP M (not b) x
  gabsolute M {true} {x} h = gmem-least M h , λ h' → gcons M x (gmem-least M h) h'
  gabsolute M {false} {x} h = gmem-least M h , λ h' → gcons M x h' (gmem-least M h)

  -- One act on the whole.
  whole-induction : (Q : A → Set) → Q (start G) → ((y : A) → Q y → Q (step G y)) → {x : A} → GMem G true x → Q x
  whole-induction Q h0 hs h = key h refl
    where
    key : {b : Bool} {x : A} → GMem G b x → b ≡ true → Q x
    key (inStart refl) _ = h0
    key (inStep y refl h) _ = hs y (key h refl)
    key (out _ _) ()

  Pred : A → A → Set
  Pred y x = x ≡ step G y

  record Free : Set where
    field
      disj : (y : A) → ¬ (step G y ≡ start G)
      inj : {y y' : A} → step G y ≡ step G y' → y ≡ y'
      read : (x : A) → (x ≡ start G) ⊎ (Σ A (λ y → x ≡ step G y) ⊎ (¬ (x ≡ start G) × ((y : A) → ¬ (x ≡ step G y))))
  open Free public

  data Acc (x : A) : Set where
    acc : ((y : A) → Pred y x → Acc y) → Acc x

  -- A free principle over objects made by finitely many acts is clean.
  clean : Free → (x : A) → Acc x → GMem G true x ⊎ GMem G false x
  clean hF x (acc ih) with read hF x
  ... | inl hs = inl (inStart hs)
  ... | inr (inr (hn , hns)) = inr (out hn (λ y hy → ⊥-elim (hns y hy)))
  ... | inr (inl (y , hy)) with clean hF y (ih y hy)
  ...   | inl hT = inl (inStep y hy hT)
  ...   | inr hFy = inr (out (λ hs → disj hF y (trans (sym hy) hs))
                            (λ y' hy' → subst (GMem G false) (inj hF (trans (sym hy) hy')) hFy))

open General

------------------------------------------------------------------------
-- Instance: finite act-trees and the numerals

data ActTree : Set where
  emp : ActTree
  pair : ActTree → ActTree → ActTree

NumG : Principle ActTree
NumG = mkP emp (λ t → pair t emp)

num-read : (x : ActTree) → (x ≡ emp) ⊎ (Σ ActTree (λ y → x ≡ pair y emp) ⊎ (¬ (x ≡ emp) × ((y : ActTree) → ¬ (x ≡ pair y emp))))
num-read emp = inl refl
num-read (pair a emp) = inr (inl (a , refl))
num-read (pair a (pair c d)) = inr (inr ((λ ()) , (λ y ())))

num-inj : {y y' : ActTree} → pair y emp ≡ pair y' emp → y ≡ y'
num-inj refl = refl

num-free : Free NumG
num-free = record { disj = λ y () ; inj = num-inj ; read = num-read }

pair-inj₁ : {a b y : ActTree} → pair a b ≡ pair y emp → a ≡ y
pair-inj₁ refl = refl

acc-all : (t : ActTree) → Acc NumG t
acc-all emp = acc (λ y ())
acc-all (pair a b) = acc (λ y h → subst (Acc NumG) (pair-inj₁ h) (acc-all a))

-- The numerals, taken whole, are clean.
numerals-clean : (t : ActTree) → GMem NumG true t ⊎ GMem NumG false t
numerals-clean t = clean NumG num-free t (acc-all t)

two-in : GMem NumG true (pair (pair emp emp) emp)
two-in = inStep _ refl (inStep _ refl (inStart refl))

junk-out : GMem NumG false (pair emp (pair emp emp))
junk-out = out (λ ()) (λ y ())

------------------------------------------------------------------------
-- An object not made by acts: the self-loop

data LoopCarrier : Set where
  given : LoopCarrier
  made : ActTree → LoopCarrier

loopStep : LoopCarrier → LoopCarrier
loopStep given = given
loopStep (made t) = made (pair t emp)

LoopG : Principle LoopCarrier
LoopG = mkP (made emp) loopStep

loop-aux : {b : Bool} {x : LoopCarrier} → GMem LoopG b x → x ≡ given → ⊥
loop-aux (inStart refl) ()
loop-aux (inStep given refl h) refl = loop-aux h refl
loop-aux (inStep (made t) refl h) ()
loop-aux (out a f) refl = loop-aux (f given refl) refl

-- The given object is quarantined.
loop-quarantine : ¬ GMem LoopG true given × ¬ GMem LoopG false given
loop-quarantine = (λ h → loop-aux h refl) , (λ h → loop-aux h refl)

loop-inj : {y y' : LoopCarrier} → loopStep y ≡ loopStep y' → y ≡ y'
loop-inj {given} {given} _ = refl
loop-inj {given} {made t} ()
loop-inj {made t} {given} ()
loop-inj {made t} {made t'} refl = refl

loop-disj : (y : LoopCarrier) → ¬ (loopStep y ≡ made emp)
loop-disj given ()
loop-disj (made t) ()

not-step : (a c d : ActTree) (y : LoopCarrier) → ¬ (made (pair a (pair c d)) ≡ loopStep y)
not-step a c d given ()
not-step a c d (made t) ()

loop-read : (x : LoopCarrier) → (x ≡ made emp) ⊎ (Σ LoopCarrier (λ y → x ≡ loopStep y)
  ⊎ (¬ (x ≡ made emp) × ((y : LoopCarrier) → ¬ (x ≡ loopStep y))))
loop-read given = inr (inl (given , refl))
loop-read (made emp) = inl refl
loop-read (made (pair a emp)) = inr (inl (made a , refl))
loop-read (made (pair a (pair c d))) = inr (inr ((λ ()) , not-step a c d))

-- The loop principle IS free: freedom alone does not clean.
loop-free : Free LoopG
loop-free = record { disj = loop-disj ; inj = loop-inj ; read = loop-read }

-- The given object is not made by acts.
given-not-acc : (x : LoopCarrier) → Acc LoopG x → ¬ (x ≡ given)
given-not-acc .given (acc ih) refl = given-not-acc given (ih given refl) refl

data MemS (s : Bool) : Bool → LoopCarrier → Set where
  seed : MemS s s given
  sStart : {x : LoopCarrier} → x ≡ made emp → MemS s true x
  sStep : {x : LoopCarrier} (y : LoopCarrier) → x ≡ loopStep y → MemS s true y → MemS s true x
  sOut : {x : LoopCarrier} → ¬ (x ≡ made emp) → ((y : LoopCarrier) → x ≡ loopStep y → MemS s false y) → MemS s false x

memS-given : {s b : Bool} {x : LoopCarrier} → MemS s b x → x ≡ given → b ≡ s
memS-given seed _ = refl
memS-given (sStart refl) ()
memS-given (sStep given refl h) refl = memS-given h refl
memS-given (sStep (made t) refl h) ()
memS-given (sOut a f) refl = memS-given (f given refl) refl

pred-given : {y : LoopCarrier} → given ≡ loopStep y → y ≡ given
pred-given {given} _ = refl
pred-given {made t} ()

given-ne-start : ¬ (given ≡ made emp)
given-ne-start ()

seedJ : {s : Bool} → GJump LoopG (MemS s) s given
seedJ {true} = inr (given , refl , seed)
seedJ {false} = given-ne-start , λ y e → subst (MemS false false) (sym (pred-given e)) seed

sto : {s b : Bool} {x : LoopCarrier} → MemS s b x → GJump LoopG (MemS s) b x
sto {s} seed = seedJ {s}
sto (sStart e) = inl e
sto (sStep y e h) = inr (y , e , h)
sto (sOut a f) = a , f

sfrom : {s : Bool} (b : Bool) (x : LoopCarrier) → GJump LoopG (MemS s) b x → MemS s b x
sfrom true x (inl e) = sStart e
sfrom true x (inr (y , e , h)) = sStep y e h
sfrom false x (a , f) = sOut a f

not-self : (s : Bool) → ¬ (not s ≡ s)
not-self true ()
not-self false ()

memS-cons : {s b : Bool} {x : LoopCarrier} → MemS s b x → MemS s (not b) x → ⊥
memS-cons {s} seed h' = not-self s (memS-given h' refl)
memS-cons (sStart e) (sOut a _) = a e
memS-cons (sStart e) seed = given-ne-start e
memS-cons (sStep y e h) (sOut _ f) = memS-cons h (f y e)
memS-cons (sStep y e h) seed = memS-cons h (subst (MemS false false) (sym (pred-given e)) seed)
memS-cons (sOut a f) (sStart e) = a e
memS-cons (sOut a f) (sStep y e h) = memS-cons (f y e) h
memS-cons (sOut a f) seed = memS-cons (f given refl) seed

seeded : Bool → GFix LoopG
seeded s = record { gP = MemS s ; gfix = λ b x → mk↔ sto (sfrom b x) ; gcons = λ _ h h' → memS-cons h h' }

-- The given object is UNDERDETERMINED: in in one consistent fixed point, out in another.
loop-underdetermined : Σ₁ (GFix LoopG) (λ M → Lift₁ (gP M true given)) ×₁ Σ₁ (GFix LoopG) (λ M → Lift₁ (gP M false given))
loop-underdetermined = (seeded true ,₁ lift₁ seed) ,₁ (seeded false ,₁ lift₁ seed)

-- Act versus description, side by side.
act-vs-description :
  ((t : ActTree) → GMem NumG true t ⊎ GMem NumG false t) ×
  (({x : Tm} → Cl x → ¬ Val true (mem x natω)) × (¬ GMem LoopG true given × ¬ GMem LoopG false given))
act-vs-description = numerals-clean , (omega-no-earned-member , loop-quarantine)
