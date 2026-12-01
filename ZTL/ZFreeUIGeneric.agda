-- ZTL.ZFreeUIGeneric — the free-logic repair of universal instantiation over an ARBITRARY domain: wherever ∀ᴳφ ∧ E!t is
-- earned, φ(t) is earned — any domain, any marking, any predicate, any (finite) range; no finiteness of the DOMAIN is
-- used. Valid for the right reason: on a marked term the premise is never designated; not vacuous; and the empty
-- range is no loophole — the refusal comes from the mark. Twin of ../ZTL/lean/ZFreeUIGeneric.lean.
module ZTL.ZFreeUIGeneric where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.ZEqGeneric using (module Generic)

module FreeUI {A : Set} (_≟_ : (a b : A) → Dec (a ≡ b)) where
  open Generic _≟_

  isT : V → Bool
  isT T = true
  isT F = false
  isT Z = false

  isT-true : (v : V) → isT v ≡ true → v ≡ T
  isT-true T _ = refl
  isT-true F ()
  isT-true Z ()

  -- Existence over an arbitrary domain: earned self-identity.
  EbangG : (A → Bool) → A → V
  EbangG marked t = eqG marked t t

  -- A marked element is not in the range; a grounded one must deliver T.
  stepG : (A → Bool) → (A → V) → A → Bool
  stepG marked φ x = if marked x then true else isT (φ x)

  allG : (A → Bool) → (A → V) → List A → Bool
  allG marked φ [] = true
  allG marked φ (x ∷ xs) = stepG marked φ x && allG marked φ xs

  -- The universal read strictly over its range.
  forallG : (A → Bool) → (A → V) → List A → V
  forallG marked φ dom = if allG marked φ dom then T else F

  ebangG-iff : (marked : A → Bool) (t : A) → (EbangG marked t ≡ T) ↔ (marked t ≡ false)
  ebangG-iff marked t = refl-iff-grounded marked t

  zand-T-left : (x y : V) → zand x y ≡ T → x ≡ T
  zand-T-left x y h = fst (to (and-T' x y) h)
    where
    and-T' : (x y : V) → (zand x y ≡ T) ↔ ((x ≡ T) × (y ≡ T))
    and-T' T T = mk↔ (λ _ → refl , refl) (λ _ → refl)
    and-T' T F = mk↔ (λ ()) (λ { (_ , ()) })
    and-T' T Z = mk↔ (λ ()) (λ { (_ , ()) })
    and-T' F y = mk↔ (λ h → ⊥-elim (fT y h)) (λ { (() , _) })
      where
      fT : (y : V) → ¬ (zand F y ≡ T)
      fT T ()
      fT F ()
      fT Z ()
    and-T' Z y = mk↔ (λ h → ⊥-elim (zT y h)) (λ { (() , _) })
      where
      zT : (y : V) → ¬ (zand Z y ≡ T)
      zT T ()
      zT F ()
      zT Z ()

  zand-T-right : (x y : V) → zand x y ≡ T → y ≡ T
  zand-T-right T T _ = refl
  zand-T-right T F ()
  zand-T-right T Z ()
  zand-T-right F T _ = refl
  zand-T-right F F ()
  zand-T-right F Z ()
  zand-T-right Z T _ = refl
  zand-T-right Z F ()
  zand-T-right Z Z ()

  and-l : {a b : Bool} → (a && b) ≡ true → a ≡ true
  and-l {true} _ = refl
  and-l {false} ()
  and-r : {a b : Bool} → (a && b) ≡ true → b ≡ true
  and-r {true} h = h
  and-r {false} ()

  -- An earned universal really does hold of every element of its range.
  allG-mem : (marked : A → Bool) (φ : A → V) (l : List A) → allG marked φ l ≡ true → (x : A) → x ∈ l → stepG marked φ x ≡ true
  allG-mem marked φ [] _ x ()
  allG-mem marked φ (y ∷ ys) h .y here = and-l {stepG marked φ y} h
  allG-mem marked φ (y ∷ ys) h x (there hx) = allG-mem marked φ ys (and-r {stepG marked φ y} h) x hx

  forallG-T : (marked : A → Bool) (φ : A → V) (dom : List A) → forallG marked φ dom ≡ T → allG marked φ dom ≡ true
  forallG-T marked φ dom h with allG marked φ dom
  ... | true = refl
  ... | false = ⊥-elim (FT h)

  -- An earned universal delivers every GROUNDED element of its range.
  forallG-delivers : (marked : A → Bool) (φ : A → V) (dom : List A) → forallG marked φ dom ≡ T → (x : A) → x ∈ dom →
    marked x ≡ false → φ x ≡ T
  forallG-delivers marked φ dom h x hx hg = isT-true (φ x) (step-g (allG-mem marked φ dom (forallG-T marked φ dom h) x hx))
    where
    step-g : stepG marked φ x ≡ true → isT (φ x) ≡ true
    step-g hs rewrite hg = hs

  -- THE SCHEMA: wherever ∀ᴳφ ∧ E!t is earned, φ(t) is earned too.
  free-ui-valid-generic : (marked : A → Bool) (φ : A → V) (dom : List A) (t : A) → t ∈ dom →
    zand (forallG marked φ dom) (EbangG marked t) ≡ T → φ t ≡ T
  free-ui-valid-generic marked φ dom t ht h =
    forallG-delivers marked φ dom (zand-T-left (forallG marked φ dom) (EbangG marked t) h) t ht (to (ebangG-iff marked t) (zand-T-right (forallG marked φ dom) (EbangG marked t) h))

  -- Valid FOR THE RIGHT REASON: on a marked term the premise is never designated.
  premise-undesignated-generic : (marked : A → Bool) (φ : A → V) (dom : List A) (t : A) → marked t ≡ true →
    ¬ (zand (forallG marked φ dom) (EbangG marked t) ≡ T)
  premise-undesignated-generic marked φ dom t hm h =
    true≢false (trans (sym hm) (to (ebangG-iff marked t) (zand-T-right (forallG marked φ dom) (EbangG marked t) h)))

  -- Nor is it vacuous.
  not-vacuous-generic : (marked : A → Bool) (φ : A → V) (dom : List A) (t : A) → marked t ≡ false →
    forallG marked φ dom ≡ T → zand (forallG marked φ dom) (EbangG marked t) ≡ T
  not-vacuous-generic marked φ dom t hg h = trans (cong₂ zand h (from (ebangG-iff marked t) hg)) refl

  -- The empty range is not a loophole.
  empty-range-still-refuses : (marked : A → Bool) (φ : A → V) (t : A) → marked t ≡ true →
    ¬ (zand (forallG marked φ []) (EbangG marked t) ≡ T)
  empty-range-still-refuses marked φ t hm = premise-undesignated-generic marked φ [] t hm

open FreeUI public
