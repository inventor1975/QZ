-- ZTL.Quot — how ZTL reads Quot.sound: identity granted ON CREDIT, and therefore revocable. (2026-11-25)
-- The twin of ZReplace for identity of objects (ZReplace: where ZTL keeps propext for formulas).
--
-- Quot.sound says: related ⇒ one object. With the relation "no probe in P tells them apart", its verdict is
--     quotV P f g = F if some probe differs, T otherwise   (Z read as T: the credit)
-- ZTL's verdict (Collections.Chiral.idv) keeps Z there.
--
--   quot-credit        where ZTL says Z, Quot.sound says T;
--   quot-revoked       enantiomers: T under distances, F once orientation is added — the credit is revoked;
--   ztl-not-revoked    ZTL's T never becomes F under more probes (it is earned by the construction);
--   quot-stable-iff    THE BOUNDARY: the Quot.sound verdict by P is never revoked by adding probes Q
--                      ⇔ Q is a congruence for P (every pair P cannot tell apart, Q cannot either);
--   achiral-not-congruent  orientation is not a congruence for the distances — witnessed by the enantiomers.
-- So collapsing by a relation is safe exactly when every probe that will ever be applied respects it — what VR's
-- witnessed layers carry as respects-lemmas instead of a quotient.
-- Neighbours (not new): setoids vs quotients (Bishop's sets; quotients as higher inductive types in HoTT).
-- New here only: the ZTL reading — Quot.sound is truth on credit for identity, and the boundary of its safety.
-- Agda-only for now (theory); public via Lean later, per the curator's rule.
module ZTL.Quot where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import Prelude.Int
open import ZTL.Values
open import ZTL.Collections.Chiral

-- Quot.sound's verdict: related (no probe differs) ⇒ T.
quotV : List Probe → Fig → Fig → V
quotV P f g = if differs P f g then F else T

quotT-iff : (P : List Probe) (f g : Fig) → (quotV P f g ≡ T) ↔ (differs P f g ≡ false)
quotT-iff P f g with differs P f g
... | true = mk↔ (λ ()) (λ ())
... | false = mk↔ (λ _ → refl) (λ _ → refl)

differs-++ : (P Q : List Probe) (f g : Fig) → differs (P ++ Q) f g ≡ (differs P f g || differs Q f g)
differs-++ [] Q f g = refl
differs-++ (p ∷ ps) Q f g with p f ≟ℤ p g
... | yes _ = differs-++ ps Q f g
... | no _ = refl

differs-self : (Q : List Probe) (f : Fig) → differs Q f f ≡ false
differs-self [] f = refl
differs-self (p ∷ ps) f with p f ≟ℤ p f
... | yes _ = differs-self ps f
... | no ne = ⊥-elim (ne refl)

or-false-r : (a b : Bool) → (a || b) ≡ false → b ≡ false
or-false-r false b h = h
or-false-r true b ()

-- Where ZTL says Z, Quot.sound says T: the credit.
quot-credit : (P : List Probe) (f g : Fig) → idv P f g ≡ Z → quotV P f g ≡ T
quot-credit P f g h with f ≟F g
... | yes _ = ⊥-elim (diff T Z refl h)
... | no _ with differs P f g
...   | true = ⊥-elim (diff F Z refl h)
...   | false = refl

-- A T earned by construction is a T of Quot.sound for every probe family.
quot-extends-identity : (P Q : List Probe) (f g : Fig) → idv P f g ≡ T → quotV Q f g ≡ T
quot-extends-identity P Q f g h with f ≟F g
... | yes refl = from (quotT-iff Q f f) (differs-self Q f)
... | no _ with differs P f g
...   | true = ⊥-elim (diff F T refl h)
...   | false = ⊥-elim (diff Z T refl h)

-- The enantiomers: Quot.sound grants T under distances, and the orientation probe revokes it.
quot-revoked : (quotV achiral t0 (mirror t0) ≡ T) × (quotV chiral t0 (mirror t0) ≡ F)
quot-revoked = refl , refl

-- ZTL on the same pair: Z, then F — sharpened, nothing revoked; and ZTL's T is never revoked.
ztl-not-revoked : (idv achiral t0 (mirror t0) ≡ Z) × (idv chiral t0 (mirror t0) ≡ F) ×
                  ((P Q : List Probe) (f g : Fig) → idv P f g ≡ T → idv Q f g ≡ T)
ztl-not-revoked = refl , refl , sharpen-T

-- Q is a congruence for P: every pair P cannot tell apart, Q cannot either.
Congruent : List Probe → List Probe → Set
Congruent P Q = (f g : Fig) → differs P f g ≡ false → differs Q f g ≡ false

-- THE BOUNDARY: Quot.sound's T by P survives every addition of Q ⇔ Q is a congruence for P.
quot-stable-iff : (P Q : List Probe) →
  ((f g : Fig) → quotV P f g ≡ T → quotV (P ++ Q) f g ≡ T) ↔ Congruent P Q
quot-stable-iff P Q = mk↔ fwd bwd
  where
  fwd : ((f g : Fig) → quotV P f g ≡ T → quotV (P ++ Q) f g ≡ T) → Congruent P Q
  fwd st f g hP = or-false-r (differs P f g) (differs Q f g)
    (trans (sym (differs-++ P Q f g)) (to (quotT-iff (P ++ Q) f g) (st f g (from (quotT-iff P f g) hP))))
  bwd : Congruent P Q → (f g : Fig) → quotV P f g ≡ T → quotV (P ++ Q) f g ≡ T
  bwd c f g h = from (quotT-iff (P ++ Q) f g)
    (trans (differs-++ P Q f g) (trans (cong (λ t → t || differs Q f g) hP) (c f g hP)))
    where
    hP : differs P f g ≡ false
    hP = to (quotT-iff P f g) h

-- Orientation is not a congruence for the distances: the enantiomers witness it.
achiral-not-congruent : ¬ Congruent achiral (orient ∷ [])
achiral-not-congruent c = true≢false (c t0 (mirror t0) refl)
