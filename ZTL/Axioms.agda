-- ZTL.Axioms — how ZTL reads Lean's axioms. Twin of ../ZTL/lean/ZAxiomsRead.lean.
--   propext:  fails on dirty data (p and p∧p are T together, ¬ tells them apart at Z); holds on clean values.
--   funext:   functions agreeing on every clean input need not be one (x∧x against x); but ONE lifted connective
--             is fixed by its clean values (funext-obs-lift1 / lift2).
--   LEM:      fails at Z, holds on clean values.
-- In Agda none of these is an axiom to begin with; here they are READINGS, proved by enumeration.
module ZTL.Axioms where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Replace using (verdict-eq)

------------------------------------------------------------------------
-- 1. propext

pp : (a : V) → (a ≡ T) ↔ (zand a a ≡ T)
pp T = mk↔ (λ _ → refl) (λ _ → refl)
pp F = mk↔ (λ ()) (λ ())
pp Z = mk↔ (λ ()) (λ ())

propext-fails-dirty : ((a : V) → (a ≡ T) ↔ (zand a a ≡ T)) × (znot (zand Z Z) ≡ T) × ¬ (znot Z ≡ T)
propext-fails-dirty = pp , refl , diff F T refl

-- Without "clean", "T exactly together" is not equality: F and Z are both "not T", and differ.
propext-needs-clean : ¬ ((a b : V) → (a ≡ T) ↔ (b ≡ T) → a ≡ b)
propext-needs-clean h = diff F Z refl (h F Z (mk↔ (λ ()) (λ ())))

-- On clean values, "T exactly together" is equality, and equal values are interchangeable in every context.
propext-clean : (a b : V) → ¬ (a ≡ Z) → ¬ (b ≡ Z) → (a ≡ T) ↔ (b ≡ T) → (f : V → V) → f a ≡ f b
propext-clean a b ha hb h f = cong f (verdict-eq a b ha hb h)

------------------------------------------------------------------------
-- 2. funext by observation

funext-obs-fails : ((x : V) → ¬ (x ≡ Z) → zand x x ≡ x) × ¬ (zand Z Z ≡ Z)
funext-obs-fails = clean , diff F Z refl
  where
  clean : (x : V) → ¬ (x ≡ Z) → zand x x ≡ x
  clean T _ = refl
  clean F _ = refl
  clean Z hx = ⊥-elim (hx refl)

if-inj : (a b : Bool) → (if a && true then T else F) ≡ (if b && true then T else F) → a ≡ b
if-inj true true _ = refl
if-inj true false ()
if-inj false true ()
if-inj false false _ = refl

-- One lifted connective is fixed by its clean values: agreeing on T and F is agreeing on Z too.
funext-obs-lift1 : (g h : Bool → Bool) → lift1 g T ≡ lift1 h T → lift1 g F ≡ lift1 h F → (x : V) → lift1 g x ≡ lift1 h x
funext-obs-lift1 g h hT hF T = hT
funext-obs-lift1 g h hT hF F = hF
funext-obs-lift1 g h hT hF Z =
  cong₂ (λ a b → if a && (b && true) then T else F) (if-inj (g true) (h true) hT) (if-inj (g false) (h false) hF)

tab2 : Bool → Bool → Bool → Bool → Bool → Bool → Bool
tab2 p q r t true true = p
tab2 p q r t true false = q
tab2 p q r t false true = r
tab2 p q r t false false = t

lift2-tab : (g : Bool → Bool → Bool) (x y : V) →
            lift2 g x y ≡ lift2 (tab2 (g true true) (g true false) (g false true) (g false false)) x y
lift2-tab g T T = refl
lift2-tab g T F = refl
lift2-tab g T Z = refl
lift2-tab g F T = refl
lift2-tab g F F = refl
lift2-tab g F Z = refl
lift2-tab g Z T = refl
lift2-tab g Z F = refl
lift2-tab g Z Z = refl

cong₄ : {A R : Set} (f : A → A → A → A → R) {a a' b b' c c' d d' : A} →
        a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → f a b c d ≡ f a' b' c' d'
cong₄ f refl refl refl refl = refl

-- The same for one two-argument connective: equal classical tables give equal ZTL tables, Z cells included.
funext-obs-lift2 : (g h : Bool → Bool → Bool) → ((a b : Bool) → g a b ≡ h a b) → (x y : V) → lift2 g x y ≡ lift2 h x y
funext-obs-lift2 g h hc x y =
  trans (lift2-tab g x y)
    (trans (cong₄ (λ p q r t → lift2 (tab2 p q r t) x y) (hc true true) (hc true false) (hc false true) (hc false false))
      (sym (lift2-tab h x y)))

------------------------------------------------------------------------
-- 3. Excluded middle

lem-fails-dirty : ¬ (zor Z (znot Z) ≡ T)
lem-fails-dirty = diff F T refl

lem-clean : (a : V) → ¬ (a ≡ Z) → zor a (znot a) ≡ T
lem-clean T _ = refl
lem-clean F _ = refl
lem-clean Z ha = ⊥-elim (ha refl)
