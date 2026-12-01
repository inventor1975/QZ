-- VR.Sets.Naive.Syntax — Stage N1: the language of NAIVE comprehension. Twin of ../VR/VRCycle/VR/SetsNaive/Syntax.lean.
-- Terms: de Bruijn variables and set abstracts {x : φ} with NO restriction on φ; formulas: ⊤, ∈, ¬, ∧, ∀ (over the
-- CLOSED terms — an inductive type of finite records: potential infinity). Semantics: Ground.agda.
-- Agda names: the universal set V is VSet (V is the vertex field of VR.Sets.Op.OpSet).
module VR.Sets.Naive.Syntax where

open import Prelude.Base hiding (all)
open import Prelude.Nat

data Tm : Set
data Fm : Set

data Tm where
  var : ℕ → Tm
  abs : Fm → Tm

data Fm where
  top : Fm
  mem : Tm → Tm → Fm
  neg : Fm → Fm
  and : Fm → Fm → Fm
  all : Fm → Fm

-- Substitute the closed term c for index k.
tsubst : ℕ → Tm → Tm → Tm
fsubst : ℕ → Tm → Fm → Fm
tsubst k c (var n) with n ≟ℕ k
... | yes _ = c
... | no _ = var n
tsubst k c (abs φ) = abs (fsubst (suc k) c φ)
fsubst k c top = top
fsubst k c (mem a b) = mem (tsubst k c a) (tsubst k c b)
fsubst k c (neg φ) = neg (fsubst k c φ)
fsubst k c (and φ ψ) = and (fsubst k c φ) (fsubst k c ψ)
fsubst k c (all φ) = all (fsubst (suc k) c φ)

ble : ℕ → ℕ → Bool
ble zero _ = true
ble (suc m) zero = false
ble (suc m) (suc n) = ble m n

blt : ℕ → ℕ → Bool
blt n d = ble (suc n) d

-- No free index ≥ d.
tclosedAt : ℕ → Tm → Bool
fclosedAt : ℕ → Fm → Bool
tclosedAt d (var n) = blt n d
tclosedAt d (abs φ) = fclosedAt (suc d) φ
fclosedAt d top = true
fclosedAt d (mem a b) = tclosedAt d a && tclosedAt d b
fclosedAt d (neg φ) = fclosedAt d φ
fclosedAt d (and φ ψ) = fclosedAt d φ && fclosedAt d ψ
fclosedAt d (all φ) = fclosedAt (suc d) φ

-- A closed term: an object of the universe.
Cl : Tm → Set
Cl t = tclosedAt 0 t ≡ true

blt-ble-absurd : (k d : ℕ) → ble (suc k) d ≡ true → ble d k ≡ true → ⊥
blt-ble-absurd _ zero () _
blt-ble-absurd zero (suc _) _ ()
blt-ble-absurd (suc k) (suc d) h1 h2 = blt-ble-absurd k d h1 h2

band-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
band-l {true} _ = refl
band-l {false} ()

band-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
band-r {true} h = h
band-r {false} ()

ble-zero : (k : ℕ) → ble 0 k ≡ true
ble-zero _ = refl

-- A term with no free index ≥ d is untouched by substitution at any k ≥ d.
tsubst-closed : (c t : Tm) (d k : ℕ) → tclosedAt d t ≡ true → ble d k ≡ true → tsubst k c t ≡ t
fsubst-closed : (c : Tm) (φ : Fm) (d k : ℕ) → fclosedAt d φ ≡ true → ble d k ≡ true → fsubst k c φ ≡ φ
tsubst-closed c (var n) d k h hk with n ≟ℕ k
... | yes refl = ⊥-elim (blt-ble-absurd n d h hk)
... | no _ = refl
tsubst-closed c (abs φ) d k h hk = cong abs (fsubst-closed c φ (suc d) (suc k) h hk)
fsubst-closed c top d k h hk = refl
fsubst-closed c (mem a b) d k h hk = cong₂ mem (tsubst-closed c a d k (band-l h) hk) (tsubst-closed c b d k (band-r {tclosedAt d a} h) hk)
fsubst-closed c (neg φ) d k h hk = cong neg (fsubst-closed c φ d k h hk)
fsubst-closed c (and φ ψ) d k h hk = cong₂ and (fsubst-closed c φ d k (band-l h) hk) (fsubst-closed c ψ d k (band-r {fclosedAt d φ} h) hk)
fsubst-closed c (all φ) d k h hk = cong all (fsubst-closed c φ (suc d) (suc k) h hk)

-- A closed term is untouched by every substitution.
Cl-subst : {t : Tm} → Cl t → (k : ℕ) (c : Tm) → tsubst k c t ≡ t
Cl-subst {t} h k c = tsubst-closed c t 0 k h (ble-zero k)

-- Instantiate the outermost bound variable of a body with c.
inst : Fm → Tm → Fm
inst φ c = fsubst 0 c φ

or : Fm → Fm → Fm
or φ ψ = neg (and (neg φ) (neg ψ))

em : Fm → Fm
em φ = or φ (neg φ)

x0 : Tm
x0 = var 0

-- The universal set V = {x : ⊤}, Russell's R = {x : x ∉ x}, the truth-teller S = {x : x ∈ x}.
VSet R S : Tm
VSet = abs top
R = abs (neg (mem x0 x0))
S = abs (mem x0 x0)

R-inst : inst (neg (mem x0 x0)) R ≡ neg (mem R R)
R-inst = refl

S-inst : inst (mem x0 x0) S ≡ mem S S
S-inst = refl
