-- ZTL.ZFreeUI — universal instantiation under the mark. CLASSICAL UI FAILS: from "everything grounded is φ" one may
-- not conclude φ of a term that denotes nothing (T → Z is F). THE FREE-LOGIC REPAIR HOLDS: ∀xφ ∧ E!t licenses φ(t) —
-- because the premise is never designated when t is non-denoting (E!t is Z there): the repair withholds the licence.
-- E! is earned self-identity. NOT claimed: anything beyond this five-individual domain.
-- Twin of ../ZTL/lean/ZFreeUI.lean.
module ZTL.ZFreeUI where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Collections.Indisc
open import ZTL.ZDesc

theKing : Indiv
theKing = theIota pEmpty

everything : Indiv → V
everything x = if marked x then Z else T

-- The universal over the GROUNDED domain, read strictly.
forallGrounded : (Indiv → V) → V
forallGrounded φ = if (φ g0 ==V T) && (φ g1 ==V T) && (φ g2 ==V T) then T else F

universal-holds : forallGrounded everything ≡ T
universal-holds = refl

king-is-marked : (Ebang theKing ≡ Z) × (everything theKing ≡ Z)
king-is-marked = refl , refl

-- Classical universal instantiation fails: ∀xφ → φ(t) is F for a non-denoting t.
classical-ui-fails : zimp (forallGrounded everything) (everything theKing) ≡ F
classical-ui-fails = refl

classical-ui-holds-grounded : zimp (forallGrounded everything) (everything g0) ≡ T
classical-ui-holds-grounded = refl

-- The free-logic repair: the premise is never designated for a non-denoting term.
free-ui-premise-undesignated : ¬ (zand (forallGrounded everything) (Ebang theKing) ≡ T)
free-ui-premise-undesignated ()

free-ui-valid : (t : Indiv) → zand (forallGrounded everything) (Ebang t) ≡ T → everything t ≡ T
free-ui-valid g0 _ = refl
free-ui-valid g1 _ = refl
free-ui-valid g2 _ = refl
free-ui-valid m1 ()
free-ui-valid m2 ()

free-ui-not-vacuous : zand (forallGrounded everything) (Ebang g0) ≡ T
free-ui-not-vacuous = refl
