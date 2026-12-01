-- ZTL.Collections.Indisc — zero-trust identity of individuals, and identity of indiscernibles FAILING on marks.
-- Twin of ../ZTL/lean/ZEq.lean and ../ZTL/lean/ZIndisc.lean (five individuals: three grounded, two marked).
--   eqI is Z whenever a reference is dirty; reflexivity is earned, not free; an earned identity is Leibniz identity;
--   symmetry / transitivity survive as rules, the symmetry LAW falls; two marked references are indiscernible by
--   every generic predicate, yet not identical — and on grounded references indiscernibility does force identity.
module ZTL.Collections.Indisc where

open import Prelude.Base
open import ZTL.Values

data Indiv : Set where
  g0 g1 g2 m1 m2 : Indiv

_≟I_ : (a b : Indiv) → Dec (a ≡ b)
g0 ≟I g0 = yes refl
g0 ≟I g1 = no (λ ())
g0 ≟I g2 = no (λ ())
g0 ≟I m1 = no (λ ())
g0 ≟I m2 = no (λ ())
g1 ≟I g0 = no (λ ())
g1 ≟I g1 = yes refl
g1 ≟I g2 = no (λ ())
g1 ≟I m1 = no (λ ())
g1 ≟I m2 = no (λ ())
g2 ≟I g0 = no (λ ())
g2 ≟I g1 = no (λ ())
g2 ≟I g2 = yes refl
g2 ≟I m1 = no (λ ())
g2 ≟I m2 = no (λ ())
m1 ≟I g0 = no (λ ())
m1 ≟I g1 = no (λ ())
m1 ≟I g2 = no (λ ())
m1 ≟I m1 = yes refl
m1 ≟I m2 = no (λ ())
m2 ≟I g0 = no (λ ())
m2 ≟I g1 = no (λ ())
m2 ≟I g2 = no (λ ())
m2 ≟I m1 = no (λ ())
m2 ≟I m2 = yes refl

marked : Indiv → Bool
marked g0 = false
marked g1 = false
marked g2 = false
marked m1 = true
marked m2 = true

decV : {P : Set} → Dec P → V → V → V
decV (yes _) a b = a
decV (no _) a b = b

-- Zero-trust identity: Z whenever a reference is dirty.
eqI : Indiv → Indiv → V
eqI a b = if marked a || marked b then Z else decV (a ≟I b) T F

------------------------------------------------------------------------
-- Deciding by enumeration over the five individuals

allI : (Indiv → Bool) → Bool
allI P = P g0 && P g1 && P g2 && P m1 && P m2

allI-sound : (P : Indiv → Bool) → allI P ≡ true → (x : Indiv) → P x ≡ true
allI-sound P h g0 = &&-l (P g0) _ h
allI-sound P h g1 = &&-l (P g1) _ (&&-r (P g0) _ h)
allI-sound P h g2 = &&-l (P g2) _ (&&-r (P g1) _ (&&-r (P g0) _ h))
allI-sound P h m1 = &&-l (P m1) _ (&&-r (P g2) _ (&&-r (P g1) _ (&&-r (P g0) _ h)))
allI-sound P h m2 = &&-r (P m1) _ (&&-r (P g2) _ (&&-r (P g1) _ (&&-r (P g0) _ h)))

rule₂ : (C : Indiv → Indiv → Bool) → allI (λ a → allI (C a)) ≡ true → (a b : Indiv) → C a b ≡ true
rule₂ C h a b = allI-sound (C a) (allI-sound (λ a → allI (C a)) h a) b

rule₃ : (C : Indiv → Indiv → Indiv → Bool) → allI (λ a → allI (λ b → allI (C a b))) ≡ true →
        (a b c : Indiv) → C a b c ≡ true
rule₃ C h a b c = allI-sound (C a b) (allI-sound (λ b → allI (C a b)) (allI-sound (λ a → allI (λ b → allI (C a b))) h a) b) c

isYes : {P : Set} → Dec P → Bool
isYes (yes _) = true
isYes (no _) = false

==I-sound : (a b : Indiv) → isYes (a ≟I b) ≡ true → a ≡ b
==I-sound a b h with a ≟I b
... | yes e = e
... | no _ = ⊥-elim (true≢false (sym h))

==V-T : {x : V} → x ≡ T → (x ==V T) ≡ true
==V-T refl = refl

imp-elim : (p q : Bool) → (not p || q) ≡ true → p ≡ true → q ≡ true
imp-elim true q h _ = h
imp-elim false q _ ()

imp2-elim : (p q r : Bool) → (not p || not q || r) ≡ true → p ≡ true → q ≡ true → r ≡ true
imp2-elim true true r h _ _ = h
imp2-elim true false r _ _ ()
imp2-elim false q r _ ()

not-sound : (x : Bool) → not x ≡ true → x ≡ false
not-sound true ()
not-sound false _ = refl

------------------------------------------------------------------------
-- Reflexivity — earned, and not a free law

refl-ground : (eqI g0 g0 ≡ T) × (eqI g1 g1 ≡ T) × (eqI g2 g2 ≡ T)
refl-ground = refl , refl , refl

refl-marked : (eqI m1 m1 ≡ Z) × (eqI m2 m2 ≡ Z)
refl-marked = refl , refl

refl-not-free : ¬ ((x : Indiv) → eqI x x ≡ T)
refl-not-free h = diff Z T refl (h m1)

------------------------------------------------------------------------
-- Leibniz substitutivity — an earned equality is genuine identity

eq-forces-same : (a b : Indiv) → eqI a b ≡ T → a ≡ b
eq-forces-same a b h =
  ==I-sound a b (imp-elim (eqI a b ==V T) (isYes (a ≟I b))
    (rule₂ (λ a b → not (eqI a b ==V T) || isYes (a ≟I b)) refl a b) (==V-T h))

leibniz-congr : (f : Indiv → V) (a b : Indiv) → eqI a b ≡ T → f a ≡ f b
leibniz-congr f a b h = cong f (eq-forces-same a b h)

-- No laundering: equality is never earned through a marked reference.
no-laundering : (a b : Indiv) → eqI a b ≡ T → (marked a ≡ false) × (marked b ≡ false)
no-laundering a b h = not-sound (marked a) (&&-l (not (marked a)) _ both) , not-sound (marked b) (&&-r (not (marked a)) _ both)
  where
  both : (not (marked a) && not (marked b)) ≡ true
  both = imp-elim (eqI a b ==V T) _ (rule₂ (λ a b → not (eqI a b ==V T) || (not (marked a) && not (marked b))) refl a b) (==V-T h)

------------------------------------------------------------------------
-- Symmetry and transitivity — rules survive, the symmetry law falls

symm-rule : (a b : Indiv) → eqI a b ≡ T → eqI b a ≡ T
symm-rule a b h = ==V-sound (eqI b a) T
  (imp-elim (eqI a b ==V T) _ (rule₂ (λ a b → not (eqI a b ==V T) || (eqI b a ==V T)) refl a b) (==V-T h))

trans-rule : (a b c : Indiv) → eqI a b ≡ T → eqI b c ≡ T → eqI a c ≡ T
trans-rule a b c h1 h2 = ==V-sound (eqI a c) T
  (imp2-elim (eqI a b ==V T) (eqI b c ==V T) _
    (rule₃ (λ a b c → not (eqI a b ==V T) || not (eqI b c ==V T) || (eqI a c ==V T)) refl a b c) (==V-T h1) (==V-T h2))

symm-law-falls : ¬ ((a b : Indiv) → zxnor (eqI a b) (eqI b a) ≡ T)
symm-law-falls h = diff F T refl (h m1 m1)

------------------------------------------------------------------------
-- Identity of indiscernibles (ZIndisc)

-- A generic predicate: reads a marked reference as Z, splits the grounded ones by a named subset.
gp : Bool → Bool → Bool → Indiv → V
gp s0 s1 s2 g0 = if s0 then T else F
gp s0 s1 s2 g1 = if s1 then T else F
gp s0 s1 s2 g2 = if s2 then T else F
gp s0 s1 s2 m1 = Z
gp s0 s1 s2 m2 = Z

preds : List (Indiv → V)
preds = gp false false false ∷ gp false false true ∷ gp false true false ∷ gp false true true ∷
        gp true false false ∷ gp true false true ∷ gp true true false ∷ gp true true true ∷ []

indiscernible : Indiv → Indiv → Bool
indiscernible a b = all (λ P → P a ==V P b) preds

marks-indiscernible : indiscernible m1 m2 ≡ true
marks-indiscernible = refl

marks-not-identical : eqI m1 m2 ≡ Z
marks-not-identical = refl

indiscernibles-not-identical : ¬ ((a b : Indiv) → indiscernible a b ≡ true → eqI a b ≡ T)
indiscernibles-not-identical h = diff Z T refl (h m1 m2 refl)

and3 : {x y z : Bool} → x ≡ false → y ≡ false → z ≡ true → (not x && not y && z) ≡ true
and3 refl refl refl = refl

-- On grounded references indiscernibility DOES force earned identity.
holds-on-grounded : (a b : Indiv) → marked a ≡ false → marked b ≡ false → indiscernible a b ≡ true → eqI a b ≡ T
holds-on-grounded a b ha hb hi = ==V-sound (eqI a b) T
  (imp-elim (not (marked a) && not (marked b) && indiscernible a b) _
    (rule₂ (λ a b → not (not (marked a) && not (marked b) && indiscernible a b) || (eqI a b ==V T)) refl a b)
    (and3 ha hb hi))

witness-is-marked : (indiscernible m1 m2 ≡ true) × ¬ (eqI m1 m2 ≡ T) × (marked m1 ≡ true) × (marked m2 ≡ true)
witness-is-marked = refl , diff Z T refl , refl , refl

grounded-are-discernible : (indiscernible g0 g1 ≡ false) × (indiscernible g0 g2 ≡ false) × (indiscernible g1 g2 ≡ false)
grounded-are-discernible = refl , refl , refl
