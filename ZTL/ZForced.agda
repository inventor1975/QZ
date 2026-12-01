-- ZTL.ZForced — the FORCED OUTCOME of a formula, as a phase (t / f / n), with its connective rules DERIVED from the
-- dirty reading: fo v φ = phOf (rd v φ); it is compositional (foC, strong-Kleene phase tables) and its decided
-- values are monotone under refinement. Twin of ../ZTL/lean/ZForced.lean. (leqb is ZTL.lean's information order.)
module ZTL.ZForced where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import ZTL.ZGround using (Ph; t; f; n; phEq; vbeq)

phOf : Pair → Ph
phOf (true , false) = t
phOf (false , true) = f
phOf (true , true) = n
phOf (false , false) = n

fo : (ℕ → V) → Fm → Ph
fo v φ = phOf (rd v φ)

NE : Pair → Set
NE p = (fst p || snd p) ≡ true

okOf : (p : Pair) → NE p → Σ Bool (λ a → ok a p ≡ true)
okOf (true , b) _ = true , refl
okOf (false , true) _ = false , refl
okOf (false , false) ()

ne-comb : (g : Bool → Bool → Bool) (p q : Pair) → NE p → NE q → NE (comb g p q)
ne-comb g p q hp hq with okOf p hp | okOf q hq
... | a , ha | c , hc with g a c in e
...   | true = or-l _ (pick g a c p q ha hc e)
...   | false = or-r (fst (comb g p q)) (pick (λ a' c' → not (g a' c')) a c p q ha hc (cong not e))

-- Every reading can be something.
rd-nonempty : (v : ℕ → V) (φ : Fm) → NE (rd v φ)
rd-nonempty v (atom k) with v k
... | T = refl
... | F = refl
... | Z = refl
rd-nonempty v top = refl
rd-nonempty v bot = refl
rd-nonempty v (neg φ) with rd v φ | rd-nonempty v φ
... | (true , b) | _ = or-r b refl
... | (false , true) | _ = refl
... | (false , false) | ()
rd-nonempty v (conj φ ψ) = ne-comb _&&_ (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
rd-nonempty v (disj φ ψ) = ne-comb _||_ (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
rd-nonempty v (imp φ ψ) = ne-comb (λ a b → not a || b) (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
rd-nonempty v (xor φ ψ) = ne-comb _!=B_ (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
rd-nonempty v (xnor φ ψ) = ne-comb _==B_ (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)

phNot : Ph → Ph
phNot t = f
phNot f = t
phNot n = n

phAnd phOr phImp phXor phXnor : Ph → Ph → Ph
phAnd t t = t
phAnd t f = f
phAnd t n = n
phAnd f _ = f
phAnd n t = n
phAnd n f = f
phAnd n n = n
phOr t _ = t
phOr f t = t
phOr f f = f
phOr f n = n
phOr n t = t
phOr n f = n
phOr n n = n
phImp t t = t
phImp t f = f
phImp t n = n
phImp f _ = t
phImp n t = t
phImp n f = n
phImp n n = n
phXor t t = f
phXor t f = t
phXor t n = n
phXor f t = t
phXor f f = f
phXor f n = n
phXor n _ = n
phXnor t t = t
phXnor t f = f
phXnor t n = n
phXnor f t = f
phXnor f f = t
phXnor f n = n
phXnor n _ = n

-- Binary rule, checked over the 16 cells (Bool checker with named predicates).
module Rule (g : Bool → Bool → Bool) (r : Ph → Ph → Ph) where
  R : Bool → Bool → Bool → Bool → Bool
  R a b c d = not ((a || b) && (c || d)) || phEq (phOf (comb g (a , b) (c , d))) (r (phOf (a , b)) (phOf (c , d)))
  R3 : Bool → Bool → Bool → Bool
  R3 a b c = allB (R a b c)
  R2 : Bool → Bool → Bool
  R2 a b = allB (R3 a b)
  R1 : Bool → Bool
  R1 a = allB (R2 a)
  check : Bool
  check = allB R1
  sound : check ≡ true → (p q : Pair) → NE p → NE q → phOf (comb g p q) ≡ r (phOf p) (phOf q)
  sound h (a , b) (c , d) hp hq =
    to (vbeq _ _) (impB _ _ (allB-sound (R a b c) (allB-sound (R3 a b) (allB-sound (R2 a) (allB-sound R1 h a) b) c) d) (and-intro hp hq))

fo-neg : (v : ℕ → V) (φ : Fm) → fo v (neg φ) ≡ phNot (fo v φ)
fo-neg v φ with rd v φ | rd-nonempty v φ
... | (true , true) | _ = refl
... | (true , false) | _ = refl
... | (false , true) | _ = refl
... | (false , false) | ()

fo-conj : (v : ℕ → V) (φ ψ : Fm) → fo v (conj φ ψ) ≡ phAnd (fo v φ) (fo v ψ)
fo-conj v φ ψ = Rule.sound _&&_ phAnd refl (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
fo-disj : (v : ℕ → V) (φ ψ : Fm) → fo v (disj φ ψ) ≡ phOr (fo v φ) (fo v ψ)
fo-disj v φ ψ = Rule.sound _||_ phOr refl (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
fo-imp : (v : ℕ → V) (φ ψ : Fm) → fo v (imp φ ψ) ≡ phImp (fo v φ) (fo v ψ)
fo-imp v φ ψ = Rule.sound (λ a b → not a || b) phImp refl (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
fo-xor : (v : ℕ → V) (φ ψ : Fm) → fo v (xor φ ψ) ≡ phXor (fo v φ) (fo v ψ)
fo-xor v φ ψ = Rule.sound _!=B_ phXor refl (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)
fo-xnor : (v : ℕ → V) (φ ψ : Fm) → fo v (xnor φ ψ) ≡ phXnor (fo v φ) (fo v ψ)
fo-xnor v φ ψ = Rule.sound _==B_ phXnor refl (rd v φ) (rd v ψ) (rd-nonempty v φ) (rd-nonempty v ψ)

phAtom : V → Ph
phAtom T = t
phAtom F = f
phAtom Z = n

fo-atom : (v : ℕ → V) (k : ℕ) → fo v (atom k) ≡ phAtom (v k)
fo-atom v k with v k
... | T = refl
... | F = refl
... | Z = refl

fo-top : (v : ℕ → V) → fo v top ≡ t
fo-top v = refl
fo-bot : (v : ℕ → V) → fo v bot ≡ f
fo-bot v = refl

iff-t : (p : Pair) → NE p → (snd p ≡ false) ↔ (phOf p ≡ t)
iff-t (true , false) _ = mk↔ (λ _ → refl) (λ _ → refl)
iff-t (true , true) _ = mk↔ (λ ()) (λ ())
iff-t (false , true) _ = mk↔ (λ ()) (λ ())
iff-t (false , false) ()

iff-f : (p : Pair) → NE p → (fst p ≡ false) ↔ (phOf p ≡ f)
iff-f (false , true) _ = mk↔ (λ _ → refl) (λ _ → refl)
iff-f (true , true) _ = mk↔ (λ ()) (λ ())
iff-f (true , false) _ = mk↔ (λ ()) (λ ())
iff-f (false , false) ()

-- EARNED ⇔ phase t; REFUTED ⇔ phase f.
earnedR-iff-t : (v : ℕ → V) (φ : Fm) → earnedR v φ ↔ (fo v φ ≡ t)
earnedR-iff-t v φ = iff-t (rd v φ) (rd-nonempty v φ)

refutedR-iff-f : (v : ℕ → V) (φ : Fm) → refutedR v φ ↔ (fo v φ ≡ f)
refutedR-iff-f v φ = iff-f (rd v φ) (rd-nonempty v φ)

-- The compositional forced outcome.
foC : (ℕ → V) → Fm → Ph
foC v (atom k) = phAtom (v k)
foC v top = t
foC v bot = f
foC v (neg φ) = phNot (foC v φ)
foC v (conj φ ψ) = phAnd (foC v φ) (foC v ψ)
foC v (disj φ ψ) = phOr (foC v φ) (foC v ψ)
foC v (imp φ ψ) = phImp (foC v φ) (foC v ψ)
foC v (xor φ ψ) = phXor (foC v φ) (foC v ψ)
foC v (xnor φ ψ) = phXnor (foC v φ) (foC v ψ)

-- THE CONNECTIVE RULES ARE DERIVED: the compositional outcome is the reading's.
foC-eq-fo : (v : ℕ → V) (φ : Fm) → foC v φ ≡ fo v φ
foC-eq-fo v (atom k) = sym (fo-atom v k)
foC-eq-fo v top = refl
foC-eq-fo v bot = refl
foC-eq-fo v (neg φ) = trans (cong phNot (foC-eq-fo v φ)) (sym (fo-neg v φ))
foC-eq-fo v (conj φ ψ) = trans (cong₂ phAnd (foC-eq-fo v φ) (foC-eq-fo v ψ)) (sym (fo-conj v φ ψ))
foC-eq-fo v (disj φ ψ) = trans (cong₂ phOr (foC-eq-fo v φ) (foC-eq-fo v ψ)) (sym (fo-disj v φ ψ))
foC-eq-fo v (imp φ ψ) = trans (cong₂ phImp (foC-eq-fo v φ) (foC-eq-fo v ψ)) (sym (fo-imp v φ ψ))
foC-eq-fo v (xor φ ψ) = trans (cong₂ phXor (foC-eq-fo v φ) (foC-eq-fo v ψ)) (sym (fo-xor v φ ψ))
foC-eq-fo v (xnor φ ψ) = trans (cong₂ phXnor (foC-eq-fo v φ) (foC-eq-fo v ψ)) (sym (fo-xnor v φ ψ))

phVal : Ph → V
phVal t = T
phVal f = F
phVal n = F

-- ZTL.lean's information order: a ≤ b iff equal or a is the mark.
leqb : V → V → Bool
leqb a b = (a ==V b) || (a ==V Z)

leqb-to-refinesR : (a b : V) → leqb a b ≡ true → ¬ (a ≡ Z) → b ≡ a
leqb-to-refinesR T T _ _ = refl
leqb-to-refinesR F F _ _ = refl
leqb-to-refinesR Z _ _ h = ⊥-elim (h refl)
leqb-to-refinesR T F ()
leqb-to-refinesR T Z ()
leqb-to-refinesR F T ()
leqb-to-refinesR F Z ()

-- DECIDED OUTCOMES ARE MONOTONE.
foC-t-mono : {v w : ℕ → V} → ((k : ℕ) → leqb (v k) (w k) ≡ true) → {φ : Fm} → foC v φ ≡ t → foC w φ ≡ t
foC-t-mono {v} {w} h {φ} hv = trans (foC-eq-fo w φ)
  (to (earnedR-iff-t w φ) (earnedR-open {v} {w} {φ} (λ k hk → leqb-to-refinesR (v k) (w k) (h k) hk) (from (earnedR-iff-t v φ) (trans (sym (foC-eq-fo v φ)) hv))))

foC-f-mono : {v w : ℕ → V} → ((k : ℕ) → leqb (v k) (w k) ≡ true) → {φ : Fm} → foC v φ ≡ f → foC w φ ≡ f
foC-f-mono {v} {w} h {φ} hv = trans (foC-eq-fo w φ)
  (to (refutedR-iff-f w φ) (refutedR-open {v} {w} {φ} (λ k hk → leqb-to-refinesR (v k) (w k) (h k) hk) (from (refutedR-iff-f v φ) (trans (sym (foC-eq-fo v φ)) hv))))

foC-def-mono : {v w : ℕ → V} → ((k : ℕ) → leqb (v k) (w k) ≡ true) → {φ : Fm} {x : Ph} → ¬ (x ≡ n) → foC v φ ≡ x → foC w φ ≡ x
foC-def-mono h {φ} {t} _ hv = foC-t-mono h {φ} hv
foC-def-mono h {φ} {f} _ hv = foC-f-mono h {φ} hv
foC-def-mono h {φ} {n} hx _ = ⊥-elim (hx refl)
