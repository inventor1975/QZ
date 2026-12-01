-- ZTL.Values — the values T/F/Z, the lifted connectives, the laws. Twin of ../ZTL/lean/ZTL.lean (Part I).
-- The generating principle, verbatim: a connective returns T only if T is forced under every classical reading.
-- Laws are proved by ENUMERATION: `allV` is a Boolean check over the three values, `allV-sound` turns its `true`
-- into a proof — the Agda twin of Lean's `by decide`, with no reflection and no postulate.
module ZTL.Values where

open import Prelude.Base

data V : Set where
  T F Z : V

-- Classical readings of a value: Z reads both as truth and as falsehood.
subs : V → List Bool
subs T = true ∷ []
subs F = false ∷ []
subs Z = true ∷ false ∷ []

lift1 : (Bool → Bool) → V → V
lift1 f x = if all f (subs x) then T else F

lift2 : (Bool → Bool → Bool) → V → V → V
lift2 f x y = if all (λ a → all (λ b → f a b) (subs y)) (subs x) then T else F

znot : V → V
znot = lift1 not

zand zor zimp zxor zxnor : V → V → V
zand = lift2 _&&_
zor = lift2 _||_
zimp = lift2 (λ a b → not a || b)
zxor = lift2 _!=B_
zxnor = lift2 _==B_

isZ : V → V
isZ x = znot (zxnor x x)

------------------------------------------------------------------------
-- Deciding by enumeration

_==V_ : V → V → Bool
T ==V T = true
T ==V F = false
T ==V Z = false
F ==V T = false
F ==V F = true
F ==V Z = false
Z ==V T = false
Z ==V F = false
Z ==V Z = true

==V-sound : (a b : V) → (a ==V b) ≡ true → a ≡ b
==V-sound T T _ = refl
==V-sound T F ()
==V-sound T Z ()
==V-sound F T ()
==V-sound F F _ = refl
==V-sound F Z ()
==V-sound Z T ()
==V-sound Z F ()
==V-sound Z Z _ = refl

==V-refl : (a : V) → (a ==V a) ≡ true
==V-refl T = refl
==V-refl F = refl
==V-refl Z = refl

-- A decided difference refutes equality.
diff : (a b : V) → (a ==V b) ≡ false → ¬ (a ≡ b)
diff a .a e refl = true≢false (trans (sym (==V-refl a)) e)

&&-l : (a b : Bool) → (a && b) ≡ true → a ≡ true
&&-l true b _ = refl
&&-l false b ()

&&-r : (a b : Bool) → (a && b) ≡ true → b ≡ true
&&-r true b h = h
&&-r false b ()

allV : (V → Bool) → Bool
allV P = P T && P F && P Z

allV-sound : (P : V → Bool) → allV P ≡ true → (x : V) → P x ≡ true
allV-sound P h T = &&-l (P T) _ h
allV-sound P h F = &&-l (P F) _ (&&-r (P T) _ h)
allV-sound P h Z = &&-r (P F) _ (&&-r (P T) _ h)

enum₁ : (f g : V → V) → allV (λ p → f p ==V g p) ≡ true → (p : V) → f p ≡ g p
enum₁ f g h p = ==V-sound (f p) (g p) (allV-sound (λ p → f p ==V g p) h p)

enum₂ : (f g : V → V → V) → allV (λ p → allV (λ q → f p q ==V g p q)) ≡ true →
        (p q : V) → f p q ≡ g p q
enum₂ f g h p q = ==V-sound (f p q) (g p q)
  (allV-sound (λ q → f p q ==V g p q) (allV-sound (λ p → allV (λ q → f p q ==V g p q)) h p) q)

enum₃ : (f g : V → V → V → V) → allV (λ p → allV (λ q → allV (λ r → f p q r ==V g p q r))) ≡ true →
        (p q r : V) → f p q r ≡ g p q r
enum₃ f g h p q r = ==V-sound (f p q r) (g p q r)
  (allV-sound (λ r → f p q r ==V g p q r)
    (allV-sound (λ q → allV (λ r → f p q r ==V g p q r))
      (allV-sound (λ p → allV (λ q → allV (λ r → f p q r ==V g p q r))) h p) q) r)

------------------------------------------------------------------------
-- The anchor cells

ax-not-Z : znot Z ≡ F
ax-not-Z = refl

ax-notnot-Z : znot (znot Z) ≡ T
ax-notnot-Z = refl

ax-xnor-ZZ : zxnor Z Z ≡ F
ax-xnor-ZZ = refl

ax-xor-ZZ : zxor Z Z ≡ F
ax-xor-ZZ = refl

------------------------------------------------------------------------
-- Greediness: a lifted connective is a verdict, never Z

lift1-classical : (f : Bool → Bool) (x : V) → (lift1 f x ≡ T) ⊎ (lift1 f x ≡ F)
lift1-classical f x with all f (subs x)
... | true = inl refl
... | false = inr refl

lift2-classical : (f : Bool → Bool → Bool) (x y : V) → (lift2 f x y ≡ T) ⊎ (lift2 f x y ≡ F)
lift2-classical f x y with all (λ a → all (λ b → f a b) (subs y)) (subs x)
... | true = inl refl
... | false = inr refl

------------------------------------------------------------------------
-- The 12 laws you MAY USE on a dirty atom (a sample of the Lean list; the rest follow the same line)

imp-def : (p q : V) → zimp p q ≡ zor (znot p) q
imp-def = enum₂ zimp (λ p q → zor (znot p) q) refl

and-comm : (p q : V) → zand p q ≡ zand q p
and-comm = enum₂ zand (λ p q → zand q p) refl

or-comm : (p q : V) → zor p q ≡ zor q p
or-comm = enum₂ zor (λ p q → zor q p) refl

and-assoc : (p q r : V) → zand (zand p q) r ≡ zand p (zand q r)
and-assoc = enum₃ (λ p q r → zand (zand p q) r) (λ p q r → zand p (zand q r)) refl

and-distrib : (p q r : V) → zand p (zor q r) ≡ zor (zand p q) (zand p r)
and-distrib = enum₃ (λ p q r → zand p (zor q r)) (λ p q r → zor (zand p q) (zand p r)) refl

no-contradiction : (p : V) → znot (zand p (znot p)) ≡ T
no-contradiction = enum₁ (λ p → znot (zand p (znot p))) (λ _ → T) refl

------------------------------------------------------------------------
-- Laws NOT available on a dirty atom — refuted by the counterexample Z

double-neg-needs-ground : ¬ ((p : V) → znot (znot p) ≡ p)
double-neg-needs-ground h = diff T Z refl (h Z)

lem-needs-ground : ¬ ((p : V) → zor p (znot p) ≡ T)
lem-needs-ground h = diff F T refl (h Z)

and-idem-needs-ground : ¬ ((p : V) → zand p p ≡ p)
and-idem-needs-ground h = diff F Z refl (h Z)

imp-refl-needs-ground : ¬ ((p : V) → zimp p p ≡ T)
imp-refl-needs-ground h = diff F T refl (h Z)

-- Negation has no fixed point: the liar is homeless in the tables.
liar-homeless : (v : V) → ¬ (znot v ≡ v)
liar-homeless T = diff F T refl
liar-homeless F = diff T F refl
liar-homeless Z = diff F Z refl
