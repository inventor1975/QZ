-- ZTL.ZParamSyntax — the ground the δ rule stands on: the monadic syntax with parameters, satisfaction as a
-- RELATION (ZTL's greedy ∀ over an arbitrary domain is a condition the value must meet, not a computation), and the
-- two load-bearing lemmas: FRESHNESS (fixing a parameter that occurs nowhere disturbs nothing — what licenses the δ
-- rule to name a witness) and INSTANTIATION (putting a parameter in is putting its value on the stack; inst REPLACES
-- position k of the stack, it does not insert). Scope: monadic — one-place predicates, de Bruijn bound variables,
-- named parameters; it does not cover ∃x∀yR. Twin of ../ZTL/lean/ZParamSyntax.lean (Nat.beq → ContextClosure.eqb; QFm.all / QFm.ex are qall / qex — Base has `all`).
module ZTL.ZParamSyntax where

open import Prelude.Base
open import ZTL.Values
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

------------------------------------------------------------------------
-- Syntax

data Trm : Set where
  bvar : ℕ → Trm
  par : ℕ → Trm

data QFm : Set where
  atom : ℕ → List Trm → QFm
  neg : QFm → QFm
  conj disj imp : QFm → QFm → QFm
  qall qex : QFm → QFm

occursT : ℕ → Trm → Bool
occursT c (bvar _) = false
occursT c (par p) = eqb p c

occursL : ℕ → List Trm → Bool
occursL c [] = false
occursL c (t ∷ r) = occursT c t || occursL c r

occurs : ℕ → QFm → Bool
occurs c (atom _ ts) = occursL c ts
occurs c (neg φ) = occurs c φ
occurs c (conj φ ψ) = occurs c φ || occurs c ψ
occurs c (disj φ ψ) = occurs c φ || occurs c ψ
occurs c (imp φ ψ) = occurs c φ || occurs c ψ
occurs c (qall φ) = occurs c φ
occurs c (qex φ) = occurs c φ

------------------------------------------------------------------------
-- Semantics

-- The value of a bound variable through the de Bruijn stack; off its end, the default d.
stackVal : {α : Set} → α → List α → ℕ → α
stackVal d [] _ = d
stackVal d (a ∷ _) zero = a
stackVal d (_ ∷ r) (suc k) = stackVal d r k

trmVal : {α : Set} → (ℕ → α) → List α → α → Trm → α
trmVal ρ η d (par p) = ρ p
trmVal ρ η d (bvar k) = stackVal d η k

trmVals : {α : Set} → (ℕ → α) → List α → α → List Trm → List α
trmVals ρ η d [] = []
trmVals ρ η d (t ∷ r) = trmVal ρ η d t ∷ trmVals ρ η d r

-- Reassign one parameter.
upd : {α : Set} → (ℕ → α) → ℕ → α → ℕ → α
upd ρ c a n = if eqb n c then a else ρ n

-- Satisfaction, as a relation: the quantifier clauses are the greedy readings written as conditions.
Holds : {α : Set} → (ℕ → List α → V) → (ℕ → α) → α → List α → QFm → V → Set
Holds I ρ d η (atom P ts) v = I P (trmVals ρ η d ts) ≡ v
Holds I ρ d η (neg φ) v = Σ V (λ u → Holds I ρ d η φ u × (znot u ≡ v))
Holds I ρ d η (conj φ ψ) v = Σ V (λ u → Σ V (λ w → Holds I ρ d η φ u × Holds I ρ d η ψ w × (zand u w ≡ v)))
Holds I ρ d η (disj φ ψ) v = Σ V (λ u → Σ V (λ w → Holds I ρ d η φ u × Holds I ρ d η ψ w × (zor u w ≡ v)))
Holds I ρ d η (imp φ ψ) v = Σ V (λ u → Σ V (λ w → Holds I ρ d η φ u × Holds I ρ d η ψ w × (zimp u w ≡ v)))
Holds I ρ d η (qall φ) v = ((v ≡ T) ↔ ((a : _) → Holds I ρ d (a ∷ η) φ T)) × ((v ≡ T) ⊎ (v ≡ F))
Holds I ρ d η (qex φ) v = ((v ≡ T) ↔ Σ _ (λ a → Holds I ρ d (a ∷ η) φ T)) × ((v ≡ T) ⊎ (v ≡ F))

------------------------------------------------------------------------
-- Instantiation

instT : ℕ → ℕ → Trm → Trm
instT c k (bvar j) = if eqb j k then par c else bvar j
instT c k (par p) = par p

instL : ℕ → ℕ → List Trm → List Trm
instL c k [] = []
instL c k (t ∷ r) = instT c k t ∷ instL c k r

inst : ℕ → ℕ → QFm → QFm
inst c k (atom P ts) = atom P (instL c k ts)
inst c k (neg φ) = neg (inst c k φ)
inst c k (conj φ ψ) = conj (inst c k φ) (inst c k ψ)
inst c k (disj φ ψ) = disj (inst c k φ) (inst c k ψ)
inst c k (imp φ ψ) = imp (inst c k φ) (inst c k ψ)
inst c k (qall φ) = qall (inst c (suc k) φ)
inst c k (qex φ) = qex (inst c (suc k) φ)

-- Put x at position k of the stack, padding with the default. REPLACES rather than inserts.
setAt : {α : Set} → α → List α → ℕ → α → List α
setAt d [] zero x = x ∷ []
setAt d (_ ∷ r) zero x = x ∷ r
setAt d [] (suc k) x = d ∷ setAt d [] k x
setAt d (a ∷ r) (suc k) x = a ∷ setAt d r k x

stackVal-setAt-same : {α : Set} (d x : α) (η : List α) (k : ℕ) → stackVal d (setAt d η k x) k ≡ x
stackVal-setAt-same d x [] zero = refl
stackVal-setAt-same d x (_ ∷ _) zero = refl
stackVal-setAt-same d x [] (suc k) = stackVal-setAt-same d x [] k
stackVal-setAt-same d x (_ ∷ r) (suc k) = stackVal-setAt-same d x r k

stackVal-setAt-other : {α : Set} (d x : α) (η : List α) (k j : ℕ) → eqb j k ≡ false → stackVal d (setAt d η k x) j ≡ stackVal d η j
stackVal-setAt-other d x [] zero zero ()
stackVal-setAt-other d x [] zero (suc _) _ = refl
stackVal-setAt-other d x (_ ∷ _) zero zero ()
stackVal-setAt-other d x (_ ∷ _) zero (suc _) _ = refl
stackVal-setAt-other d x [] (suc _) zero _ = refl
stackVal-setAt-other d x (_ ∷ _) (suc _) zero _ = refl
stackVal-setAt-other d x [] (suc k) (suc j) h = stackVal-setAt-other d x [] k j h
stackVal-setAt-other d x (_ ∷ r) (suc k) (suc j) h = stackVal-setAt-other d x r k j h

trmVal-inst : {α : Set} (ρ : ℕ → α) (d : α) (c : ℕ) (t : Trm) (η : List α) (k : ℕ) →
  trmVal ρ η d (instT c k t) ≡ trmVal ρ (setAt d η k (ρ c)) d t
trmVal-inst ρ d c (par _) η k = refl
trmVal-inst ρ d c (bvar j) η k = go (eqb j k) refl
  where
  go : (b : Bool) → eqb j k ≡ b → trmVal ρ η d (if b then par c else bvar j) ≡ stackVal d (setAt d η k (ρ c)) j
  go true e = subst (λ m → ρ c ≡ stackVal d (setAt d η k (ρ c)) m) (sym (eqb-true j k e)) (sym (stackVal-setAt-same d (ρ c) η k))
    where
    subst : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
    subst P refl p = p
  go false e = sym (stackVal-setAt-other d (ρ c) η k j e)

trmVals-inst : {α : Set} (ρ : ℕ → α) (d : α) (c : ℕ) (η : List α) (k : ℕ) (ts : List Trm) →
  trmVals ρ η d (instL c k ts) ≡ trmVals ρ (setAt d η k (ρ c)) d ts
trmVals-inst ρ d c η k [] = refl
trmVals-inst ρ d c η k (t ∷ r) = cong₂ _∷_ (trmVal-inst ρ d c t η k) (trmVals-inst ρ d c η k r)

------------------------------------------------------------------------
-- The freshness lemma

natBeq-refl : (n : ℕ) → eqb n n ≡ true
natBeq-refl = eqb-refl

upd-at-other : {α : Set} (ρ : ℕ → α) (c : ℕ) (a : α) (p : ℕ) → eqb p c ≡ false → upd ρ c a p ≡ ρ p
upd-at-other ρ c a p h rewrite h = refl

or-false-left : {a b : Bool} → (a || b) ≡ false → a ≡ false
or-false-left {false} _ = refl
or-false-left {true} ()

or-false-right : {a b : Bool} → (a || b) ≡ false → b ≡ false
or-false-right {false} h = h
or-false-right {true} ()

trmVal-fresh : {α : Set} (ρ : ℕ → α) (c : ℕ) (a : α) (η : List α) (d : α) (t : Trm) → occursT c t ≡ false →
  trmVal (upd ρ c a) η d t ≡ trmVal ρ η d t
trmVal-fresh ρ c a η d (bvar _) _ = refl
trmVal-fresh ρ c a η d (par p) h = upd-at-other ρ c a p h

trmVals-fresh : {α : Set} (ρ : ℕ → α) (c : ℕ) (a : α) (η : List α) (d : α) (ts : List Trm) → occursL c ts ≡ false →
  trmVals (upd ρ c a) η d ts ≡ trmVals ρ η d ts
trmVals-fresh ρ c a η d [] _ = refl
trmVals-fresh ρ c a η d (t ∷ r) h =
  cong₂ _∷_ (trmVal-fresh ρ c a η d t (or-false-left {occursT c t} h)) (trmVals-fresh ρ c a η d r (or-false-right {occursT c t} h))

-- Congruence of the connective clauses (shared by both lemmas).
iffR : {A : Set} → A ↔ A
iffR = mk↔ (λ a → a) (λ a → a)

negC : {A B : V → Set} {v : V} → ((u : V) → A u ↔ B u) → Σ V (λ u → A u × (znot u ≡ v)) ↔ Σ V (λ u → B u × (znot u ≡ v))
negC h = mk↔ (λ p → fst p , to (h (fst p)) (fst (snd p)) , snd (snd p)) (λ p → fst p , from (h (fst p)) (fst (snd p)) , snd (snd p))

binC : {A A' B B' : V → Set} {f : V → V → V} {v : V} → ((u : V) → A u ↔ A' u) → ((w : V) → B w ↔ B' w) →
  Σ V (λ u → Σ V (λ w → A u × B w × (f u w ≡ v))) ↔ Σ V (λ u → Σ V (λ w → A' u × B' w × (f u w ≡ v)))
binC ha hb = mk↔ (λ p → fst p , fst (snd p) , to (ha _) (fst (snd (snd p))) , to (hb _) (fst (snd (snd (snd p)))) , snd (snd (snd (snd p))))
                 (λ p → fst p , fst (snd p) , from (ha _) (fst (snd (snd p))) , from (hb _) (fst (snd (snd (snd p)))) , snd (snd (snd (snd p))))

allC : {α : Set} {A B : α → Set} {v : V} → ((a : α) → A a ↔ B a) →
  (((v ≡ T) ↔ ((a : α) → A a)) × ((v ≡ T) ⊎ (v ≡ F))) ↔ (((v ≡ T) ↔ ((a : α) → B a)) × ((v ≡ T) ⊎ (v ≡ F)))
allC h = mk↔ (λ p → mk↔ (λ hv a → to (h a) (to (fst p) hv a)) (λ ha → from (fst p) (λ a → from (h a) (ha a))) , snd p)
             (λ p → mk↔ (λ hv a → from (h a) (to (fst p) hv a)) (λ ha → from (fst p) (λ a → to (h a) (ha a))) , snd p)

exC : {α : Set} {A B : α → Set} {v : V} → ((a : α) → A a ↔ B a) →
  (((v ≡ T) ↔ Σ α A) × ((v ≡ T) ⊎ (v ≡ F))) ↔ (((v ≡ T) ↔ Σ α B) × ((v ≡ T) ⊎ (v ≡ F)))
exC h = mk↔ (λ p → mk↔ (λ hv → fst (to (fst p) hv) , to (h _) (snd (to (fst p) hv))) (λ hb → from (fst p) (fst hb , from (h _) (snd hb))) , snd p)
            (λ p → mk↔ (λ hv → fst (to (fst p) hv) , from (h _) (snd (to (fst p) hv))) (λ hb → from (fst p) (fst hb , to (h _) (snd hb))) , snd p)

eqC : {A : Set} {x y : A} {v : A} → x ≡ y → (x ≡ v) ↔ (y ≡ v)
eqC refl = iffR

-- FIXING A FRESH PARAMETER DISTURBS NOTHING: if c occurs nowhere in φ, reassigning it — to any element of any
-- domain — leaves every verdict of φ exactly as it was. Proved for the whole language, quantifiers included.
holds-fresh : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (c : ℕ) (a : α) (d : α) (φ : QFm) (η : List α) (v : V) →
  occurs c φ ≡ false → Holds I (upd ρ c a) d η φ v ↔ Holds I ρ d η φ v
holds-fresh I ρ c a d (atom P ts) η v h = eqC (cong (I P) (trmVals-fresh ρ c a η d ts h))
holds-fresh I ρ c a d (neg φ) η v h = negC (λ u → holds-fresh I ρ c a d φ η u h)
holds-fresh I ρ c a d (conj φ ψ) η v h =
  binC (λ u → holds-fresh I ρ c a d φ η u (or-false-left {occurs c φ} h)) (λ w → holds-fresh I ρ c a d ψ η w (or-false-right {occurs c φ} h))
holds-fresh I ρ c a d (disj φ ψ) η v h =
  binC (λ u → holds-fresh I ρ c a d φ η u (or-false-left {occurs c φ} h)) (λ w → holds-fresh I ρ c a d ψ η w (or-false-right {occurs c φ} h))
holds-fresh I ρ c a d (imp φ ψ) η v h =
  binC (λ u → holds-fresh I ρ c a d φ η u (or-false-left {occurs c φ} h)) (λ w → holds-fresh I ρ c a d ψ η w (or-false-right {occurs c φ} h))
holds-fresh I ρ c a d (qall φ) η v h = allC (λ b → holds-fresh I ρ c a d φ (b ∷ η) T h)
holds-fresh I ρ c a d (qex φ) η v h = exC (λ b → holds-fresh I ρ c a d φ (b ∷ η) T h)

-- PUTTING A PARAMETER IN IS PUTTING ITS VALUE ON THE STACK.
holds-inst : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (c : ℕ) (φ : QFm) (η : List α) (v : V) (k : ℕ) →
  Holds I ρ d η (inst c k φ) v ↔ Holds I ρ d (setAt d η k (ρ c)) φ v
holds-inst I ρ d c (atom P ts) η v k = eqC (cong (I P) (trmVals-inst ρ d c η k ts))
holds-inst I ρ d c (neg φ) η v k = negC (λ u → holds-inst I ρ d c φ η u k)
holds-inst I ρ d c (conj φ ψ) η v k = binC (λ u → holds-inst I ρ d c φ η u k) (λ w → holds-inst I ρ d c ψ η w k)
holds-inst I ρ d c (disj φ ψ) η v k = binC (λ u → holds-inst I ρ d c φ η u k) (λ w → holds-inst I ρ d c ψ η w k)
holds-inst I ρ d c (imp φ ψ) η v k = binC (λ u → holds-inst I ρ d c φ η u k) (λ w → holds-inst I ρ d c ψ η w k)
holds-inst I ρ d c (qall φ) η v k = allC (λ b → holds-inst I ρ d c φ (b ∷ η) T (suc k))
holds-inst I ρ d c (qex φ) η v k = exC (λ b → holds-inst I ρ d c φ (b ∷ η) T (suc k))
