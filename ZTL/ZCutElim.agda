-- ZTL.ZCutElim — SYNTACTIC CUT ELIMINATION, AND THE BOUND AS A FUNCTION. ZSequent settled that cut is admissible
-- through completeness; this file is the PROCEDURE: a derivation that uses cut becomes one that does not, with its
-- size bound as a computable function, every step an induction on derivations (no model; SAT appears only in the
-- bridge back to the engine, `sound` / `closes-of-der`).
--   The calculus: a sequent is an environment (a sign per atom) and a list of signed formulas; the rules are those of
--   TableauCert.closes read as a table (Ax, d-atom, RuleC, Rule2), acting on ANY node (Pick) — so exchange is free and
--   weakening size-preserving; the engine is the special case that always picks the head (der-of-closes).
--   The measure is width: Der k = a derivation with at most k leaves (pad makes the index an upper bound).
--   The result: cutP / cut-TN / cut-FP with the bound B0 (an atom multiplies; ¬ flips T/N into F/P; ∧, ∨ cut the two
--   subformulas in turn — a chain of d disjunctions multiplies by k₁ at every level: bound-or-chain 2·2 → 32).
--   Where ZTL shows: the classical cut T against F is REFUSED on atoms (tf-cut-fails-on-atoms: {N:p, P:p} is open with
--   p = Z) and GRANTED on compounds (tf-cut-compound), because on a compound F and N are the same two bits (der-swap).
-- Twin of ../ZTL/lean/ZCutElim.lean (namespace ZCut). Lean's `pad : Der (k+1)` is `suc k`; `∃ k, Der k` is Σ.
module ZTL.ZCutElim where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List using (_++_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover
open import ZTL.TableauCert
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

------------------------------------------------------------------------
-- Bool and Nat facts

orT : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
orT true b _ = inl refl
orT false b h = inr h

andT : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
andT true b h = refl , h
andT false b ()

andI : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
andI true true _ _ = refl

notT : (a : Bool) → ¬ (a ≡ true) → a ≡ false
notT true h = ⊥-elim (h refl)
notT false _ = refl

bandComm : (a b : Bool) → (a && b) ≡ (b && a)
bandComm true true = refl
bandComm true false = refl
bandComm false true = refl
bandComm false false = refl

bandAssoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
bandAssoc true b c = refl
bandAssoc false b c = refl

-- Lean's le_dest, with the summand on the left (Agda's _+_ recurses on the left).
le-dest : {a b : ℕ} → a ≤ b → Σ ℕ (λ d → d + a ≡ b)
le-dest {zero} {b} z≤n = b , +-zero b
le-dest (s≤s {m} {n} p) with le-dest p
... | d , e = d , trans (+-suc d m) (cong suc e)

addMul : (a b c : ℕ) → (a + b) * c ≡ a * c + b * c
addMul zero b c = refl
addMul (suc a) b c = trans (cong (c +_) (addMul a b c)) (sym (+-assoc c (a * c) (b * c)))

one-mul : (k : ℕ) → 1 * k ≡ k
one-mul k = +-zero k

le-mul-pos-right : (k₁ : ℕ) {k₂ : ℕ} → 1 ≤ k₂ → k₁ ≤ k₁ * k₂
le-mul-pos-right k₁ {suc j} _ = subst (λ t → k₁ ≤ t) (sym (*-suc k₁ j)) (≤-+-r k₁ (k₁ * j))

le-mul-pos-left : {k₁ : ℕ} (k₂ : ℕ) → 1 ≤ k₁ → k₂ ≤ k₁ * k₂
le-mul-pos-left {suc j} k₂ _ = ≤-+-r k₂ (j * k₂)

le-add-right : (a b : ℕ) → a ≤ a + b
le-add-right = ≤-+-r

le-add-left : (a b : ℕ) → b ≤ a + b
le-add-left = ≤-+-l

------------------------------------------------------------------------
-- Lists: own append lemmas

appAssoc : (l₁ l₂ l₃ : List Node) → (l₁ ++ l₂) ++ l₃ ≡ l₁ ++ (l₂ ++ l₃)
appAssoc [] _ _ = refl
appAssoc (x ∷ l₁) l₂ l₃ = cong (x ∷_) (appAssoc l₁ l₂ l₃)

appNil : (l : List Node) → l ++ [] ≡ l
appNil [] = refl
appNil (x ∷ l) = cong (x ∷_) (appNil l)

------------------------------------------------------------------------
-- Pick a node, insert a node, permute

-- Pick S x S': x occurs in S and S' is S with that occurrence removed.
data Pick : List Node → Node → List Node → Set where
  pk-here : {x : Node} {l : List Node} → Pick (x ∷ l) x l
  pk-there : {x y : Node} {l l' : List Node} → Pick l x l' → Pick (y ∷ l) x (y ∷ l')

-- Ins x S Sw: Sw is S with x inserted somewhere.
data Ins : Node → List Node → List Node → Set where
  ins-here : {x : Node} {l : List Node} → Ins x l (x ∷ l)
  ins-there : {x y : Node} {l l' : List Node} → Ins x l l' → Ins x (y ∷ l) (y ∷ l')

data Perm : List Node → List Node → Set where
  p-nil : Perm [] []
  p-cons : {x : Node} {l l' : List Node} → Perm l l' → Perm (x ∷ l) (x ∷ l')
  p-swap : {x y : Node} {l : List Node} → Perm (y ∷ x ∷ l) (x ∷ y ∷ l)
  p-trans : {l₁ l₂ l₃ : List Node} → Perm l₁ l₂ → Perm l₂ l₃ → Perm l₁ l₃

-- Two picks from one list: the same occurrence, or each survives the other.
pick-pick : {S : List Node} {x y : Node} {S₁ S₂ : List Node} → Pick S x S₁ → Pick S y S₂ →
  ((x ≡ y) × (S₁ ≡ S₂)) ⊎ Σ (List Node) (λ S₃ → Pick S₁ y S₃ × Pick S₂ x S₃)
pick-pick pk-here pk-here = inl (refl , refl)
pick-pick pk-here (pk-there q) = inr (_ , q , pk-here)
pick-pick (pk-there p) pk-here = inr (_ , pk-here , p)
pick-pick (pk-there p) (pk-there q) with pick-pick p q
... | inl (refl , refl) = inl (refl , refl)
... | inr (S₃ , h1 , h2) = inr (_ , pk-there h1 , pk-there h2)

-- A pick survives an insertion elsewhere.
pick-ins : {S S' Sw : List Node} {x nd : Node} → Pick S x S' → Ins nd S Sw → Σ (List Node) (λ S'w → Pick Sw x S'w × Ins nd S' S'w)
pick-ins p ins-here = _ , pk-there p , ins-here
pick-ins pk-here (ins-there i) = _ , pk-here , i
pick-ins (pk-there p) (ins-there i) with pick-ins p i
... | _ , p' , i' = _ , pk-there p' , ins-there i'

ins-append : (nd : Node) (ns : List Node) {S Sw : List Node} → Ins nd S Sw → Ins nd (ns ++ S) (ns ++ Sw)
ins-append nd [] i = i
ins-append nd (_ ∷ ns) i = ins-there (ins-append nd ns i)

pick-append : (ns : List Node) {S S' : List Node} {x : Node} → Pick S x S' → Pick (ns ++ S) x (ns ++ S')
pick-append [] p = p
pick-append (_ ∷ ns) p = pk-there (pick-append ns p)

perm-refl : (l : List Node) → Perm l l
perm-refl [] = p-nil
perm-refl (_ ∷ l) = p-cons (perm-refl l)

perm-symm : {l l' : List Node} → Perm l l' → Perm l' l
perm-symm p-nil = p-nil
perm-symm (p-cons p) = p-cons (perm-symm p)
perm-symm p-swap = p-swap
perm-symm (p-trans p q) = p-trans (perm-symm q) (perm-symm p)

perm-append-left : (l : List Node) {a b : List Node} → Perm a b → Perm (l ++ a) (l ++ b)
perm-append-left [] p = p
perm-append-left (_ ∷ l) p = p-cons (perm-append-left l p)

perm-append-right : (r : List Node) {a b : List Node} → Perm a b → Perm (a ++ r) (b ++ r)
perm-append-right r p-nil = perm-refl r
perm-append-right r (p-cons p) = p-cons (perm-append-right r p)
perm-append-right r p-swap = p-swap
perm-append-right r (p-trans p q) = p-trans (perm-append-right r p) (perm-append-right r q)

-- A node in front moves to the middle.
perm-middle : (x : Node) (l₁ l₂ : List Node) → Perm (x ∷ (l₁ ++ l₂)) (l₁ ++ (x ∷ l₂))
perm-middle x [] l₂ = perm-refl _
perm-middle x (y ∷ l₁) l₂ = p-trans p-swap (p-cons (perm-middle x l₁ l₂))

perm-append-comm : (a b : List Node) → Perm (a ++ b) (b ++ a)
perm-append-comm [] b = subst (λ t → Perm b t) (sym (appNil b)) (perm-refl b)
perm-append-comm (x ∷ a) b = p-trans (p-cons (perm-append-comm a b)) (perm-middle x b a)

-- A pick transports along a permutation.
perm-pick : {S S' : List Node} → Perm S S' → {y : Node} {S-y : List Node} → Pick S y S-y →
  Σ (List Node) (λ S'-y → Pick S' y S'-y × Perm S-y S'-y)
perm-pick p-nil ()
perm-pick (p-cons q) pk-here = _ , pk-here , q
perm-pick (p-cons q) (pk-there p) with perm-pick q p
... | _ , p' , q' = _ , pk-there p' , p-cons q'
perm-pick p-swap pk-here = _ , pk-there pk-here , perm-refl _
perm-pick p-swap (pk-there pk-here) = _ , pk-here , perm-refl _
perm-pick p-swap (pk-there (pk-there p)) = _ , pk-there (pk-there p) , p-swap
perm-pick (p-trans q₁ q₂) p with perm-pick q₁ p
... | S₁ , p₁ , r₁ with perm-pick q₂ p₁
...   | S₂ , p₂ , r₂ = S₂ , p₂ , p-trans r₁ r₂

------------------------------------------------------------------------
-- Signs and environments, pointwise

EnvEq : Env → Env → Set
EnvEq e e' = (n : ℕ) (x : V) → e n x ≡ e' n x

-- e' refines e: every cell of e' sits inside the cell of e.
Sub : Env → Env → Set
Sub e' e = (n : ℕ) (x : V) → e' n x ≡ true → e n x ≡ true

envEq-refl : (e : Env) → EnvEq e e
envEq-refl e _ _ = refl
envEq-symm : {e e' : Env} → EnvEq e e' → EnvEq e' e
envEq-symm h n x = sym (h n x)
envEq-trans : {e e' e'' : Env} → EnvEq e e' → EnvEq e' e'' → EnvEq e e''
envEq-trans h h' n x = trans (h n x) (h' n x)
sub-refl : (e : Env) → Sub e e
sub-refl e _ _ h = h
sub-of-envEq : {e e' : Env} → EnvEq e' e → Sub e' e
sub-of-envEq h n x hx = trans (sym (h n x)) hx

sIsEmpty-congr : {s s' : Sign} → ((x : V) → s x ≡ s' x) → sIsEmpty s ≡ sIsEmpty s'
sIsEmpty-congr {s} {s'} h = cong₂ (λ a bc → not (a || bc)) (h T) (cong₂ _||_ (h F) (h Z))

notOr3 : (a b c : Bool) → not (a || b || c) ≡ true → (a ≡ false) × (b ≡ false) × (c ≡ false)
notOr3 false false false _ = refl , refl , refl
notOr3 true b c ()
notOr3 false true c ()
notOr3 false false true ()

notOr3F : (a b c : Bool) → not (a || b || c) ≡ false → (a ≡ true) ⊎ ((b ≡ true) ⊎ (c ≡ true))
notOr3F true b c _ = inl refl
notOr3F false true c _ = inr (inl refl)
notOr3F false false true _ = inr (inr refl)
notOr3F false false false ()

notOr3-intro : (a b c : Bool) → a ≡ false → b ≡ false → c ≡ false → not (a || b || c) ≡ true
notOr3-intro .false .false .false refl refl refl = refl

-- An empty sign holds nothing; a sign holding nothing is empty; a nonempty sign holds something.
empty-none : {s : Sign} → sIsEmpty s ≡ true → (x : V) → s x ≡ false
empty-none {s} h T = fst (notOr3 (s T) (s F) (s Z) h)
empty-none {s} h F = fst (snd (notOr3 (s T) (s F) (s Z) h))
empty-none {s} h Z = snd (snd (notOr3 (s T) (s F) (s Z) h))

none-empty : {s : Sign} → ((x : V) → s x ≡ false) → sIsEmpty s ≡ true
none-empty {s} h = notOr3-intro (s T) (s F) (s Z) (h T) (h F) (h Z)

nonempty-some : {s : Sign} → sIsEmpty s ≡ false → Σ V (λ x → s x ≡ true)
nonempty-some {s} h with notOr3F (s T) (s F) (s Z) h
... | inl hT = T , hT
... | inr (inl hF) = F , hF
... | inr (inr hZ) = Z , hZ

ft : ¬ (false ≡ true)
ft ()

-- Case on a Boolean without with-abstraction.
boolCase : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
boolCase true t f = t refl
boolCase false t f = f refl

-- A subsign of an empty sign is empty.
empty-sub : {s s' : Sign} → sIsEmpty s ≡ true → ((x : V) → s' x ≡ true → s x ≡ true) → sIsEmpty s' ≡ true
empty-sub {s} {s'} h hs = none-empty {s'} (λ x → notT (s' x) (λ hx → ft (trans (sym (empty-none {s} h x)) (hs x hx))))

inter-mem : {a b : Sign} {x : V} → (inter a b x ≡ true) ↔ ((a x ≡ true) × (b x ≡ true))
inter-mem {a} {b} {x} = mk↔ (andT (a x) (b x)) (λ h → andI (a x) (b x) (fst h) (snd h))

eqb-false : {m n : ℕ} → ¬ (m ≡ n) → eqb m n ≡ false
eqb-false {m} {n} h = notT (eqb m n) (λ e → h (eqb-true m n e))

-- Pointwise forms of upd-hit / upd-miss.
upd-same : (e : Env) (n : ℕ) (s : Sign) (x : V) → upd e n s n x ≡ s x
upd-same e n s x = cong (λ f → f x) (upd-hit e n s)

upd-other : (e : Env) {n m : ℕ} (s : Sign) → ¬ (m ≡ n) → (x : V) → upd e n s m x ≡ e m x
upd-other e {n} {m} s h x = cong (λ f → f x) (upd-miss e n s m (eqb-false h))

-- Narrowing two different cells commutes.
upd-comm : (e : Env) {n m : ℕ} → ¬ (n ≡ m) → (a b : Sign) → EnvEq (upd (upd e n a) m b) (upd (upd e m b) n a)
upd-comm e {n} {m} hnm a b k x with k ≟ℕ m
... | yes refl = trans (upd-same (upd e n a) k b x) (sym (trans (upd-other (upd e k b) a (λ h → hnm (sym h)) x) (upd-same e k b x)))
... | no hk with k ≟ℕ n
...   | yes refl = trans (upd-other (upd e k a) b hk x) (trans (upd-same e k a x) (sym (upd-same (upd e m b) k a x)))
...   | no hk' = trans (upd-other (upd e n a) b hk x) (trans (upd-other e a hk' x) (sym (trans (upd-other (upd e m b) a hk' x) (upd-other e b hk x))))

-- Narrowing one cell twice narrows it once, by the second sign.
upd-twice : (e : Env) (n : ℕ) (a b : Sign) → EnvEq (upd (upd e n a) n b) (upd e n b)
upd-twice e n a b k x with k ≟ℕ n
... | yes refl = trans (upd-same (upd e k a) k b x) (sym (upd-same e k b x))
... | no hk = trans (upd-other (upd e n a) b hk x) (trans (upd-other e a hk x) (sym (upd-other e b hk x)))

-- Narrowing a cell to a sign it already sits inside changes nothing.
upd-absorb : (e : Env) (n : ℕ) (s : Sign) → ((x : V) → e n x ≡ true → s x ≡ true) → EnvEq (upd e n (inter (e n) s)) e
upd-absorb e n s h k x with k ≟ℕ n
... | yes refl = trans (upd-same e k (inter (e k) s) x) (abs (e k x) refl)
  where
  abs : (b : Bool) → e k x ≡ b → (e k x && s x) ≡ e k x
  abs true eb = trans (cong (_&& s x) eb) (trans (h x eb) (sym eb))
  abs false eb = trans (cong (_&& s x) eb) (sym eb)
... | no hk = upd-other e (inter (e n) s) hk x

upd-congr : {e e' : Env} → EnvEq e e' → (n : ℕ) {s s' : Sign} → ((x : V) → s x ≡ s' x) → EnvEq (upd e n s) (upd e' n s')
upd-congr {e} {e'} h n {s} {s'} hs k x with k ≟ℕ n
... | yes refl = trans (upd-same e k s x) (trans (hs x) (sym (upd-same e' k s' x)))
... | no hk = trans (upd-other e s hk x) (trans (h k x) (sym (upd-other e' s' hk x)))

upd-sub : {e e' : Env} → Sub e' e → (n : ℕ) {s s' : Sign} → ((x : V) → s' x ≡ true → s x ≡ true) → Sub (upd e' n s') (upd e n s)
upd-sub {e} {e'} h n {s} {s'} hs k x hx with k ≟ℕ n
... | yes refl = trans (upd-same e k s x) (hs x (trans (sym (upd-same e' k s' x)) hx))
... | no hk = trans (upd-other e s hk x) (h k x (trans (sym (upd-other e' s' hk x)) hx))

------------------------------------------------------------------------
-- The rules, as a table read off `closes`

-- Axioms: an empty cell; a constant refused by its sign; a compound given a sign that admits neither verdict.
data Ax : Env → Node → Set where
  ax-atom : {e : Env} {s : Sign} {n : ℕ} → sIsEmpty (inter (e n) s) ≡ true → Ax e (s , atom n)
  ax-top : {e : Env} {s : Sign} → s T ≡ false → Ax e (s , top)
  ax-bot : {e : Env} {s : Sign} → s F ≡ false → Ax e (s , bot)
  ax-neg : {e : Env} {s : Sign} {φ : Fm} → s T ≡ false → s F ≡ false → Ax e (s , neg φ)
  ax-conj : {e : Env} {s : Sign} {φ ψ : Fm} → s T ≡ false → s F ≡ false → Ax e (s , conj φ ψ)
  ax-disj : {e : Env} {s : Sign} {φ ψ : Fm} → s T ≡ false → s F ≡ false → Ax e (s , disj φ ψ)

-- One-premise rules that do not touch the environment: the nodes they put in front.
data RuleC : Node → List Node → Set where
  r-top : {s : Sign} → s T ≡ true → RuleC (s , top) []
  r-bot : {s : Sign} → s F ≡ true → RuleC (s , bot) []
  negDrop : {s : Sign} {φ : Fm} → s T ≡ true → s F ≡ true → RuleC (s , neg φ) []
  negT : {s : Sign} {φ : Fm} → s T ≡ true → s F ≡ false → RuleC (s , neg φ) ((SignF , φ) ∷ [])
  negF : {s : Sign} {φ : Fm} → s T ≡ false → s F ≡ true → RuleC (s , neg φ) ((SignP , φ) ∷ [])
  conjDrop : {s : Sign} {φ ψ : Fm} → s T ≡ true → s F ≡ true → RuleC (s , conj φ ψ) []
  conjT : {s : Sign} {φ ψ : Fm} → s T ≡ true → s F ≡ false → RuleC (s , conj φ ψ) ((SignT , φ) ∷ (SignT , ψ) ∷ [])
  disjDrop : {s : Sign} {φ ψ : Fm} → s T ≡ true → s F ≡ true → RuleC (s , disj φ ψ) []
  disjF : {s : Sign} {φ ψ : Fm} → s T ≡ false → s F ≡ true → RuleC (s , disj φ ψ) ((SignN , φ) ∷ (SignN , ψ) ∷ [])
  r-imp : {s : Sign} {φ ψ : Fm} → RuleC (s , imp φ ψ) ((s , disj (neg φ) ψ) ∷ [])
  r-xor : {s : Sign} {φ ψ : Fm} → RuleC (s , xor φ ψ) ((s , disj (conj φ (neg ψ)) (conj (neg φ) ψ)) ∷ [])
  r-xnor : {s : Sign} {φ ψ : Fm} → RuleC (s , xnor φ ψ) ((s , disj (conj φ ψ) (conj (neg φ) (neg ψ))) ∷ [])

-- Two-premise rules: the two branches.
data Rule2 : Node → List Node → List Node → Set where
  conjF : {s : Sign} {φ ψ : Fm} → s T ≡ false → s F ≡ true → Rule2 (s , conj φ ψ) ((SignN , φ) ∷ []) ((SignN , ψ) ∷ [])
  disjT : {s : Sign} {φ ψ : Fm} → s T ≡ true → s F ≡ false → Rule2 (s , disj φ ψ) ((SignT , φ) ∷ []) ((SignT , ψ) ∷ [])

-- DERIVATIONS, indexed by an upper bound on their number of leaves.
data Der : ℕ → Env → List Node → Set where
  ax : {e : Env} {S S' : List Node} {x : Node} → Pick S x S' → Ax e x → Der 1 e S
  d-atom : {e : Env} {S S' : List Node} {s : Sign} {n : ℕ} {k : ℕ} →
    Pick S (s , atom n) S' → sIsEmpty (inter (e n) s) ≡ false → Der k (upd e n (inter (e n) s)) S' → Der k e S
  one : {e : Env} {S S' : List Node} {x : Node} {ns : List Node} {k : ℕ} →
    Pick S x S' → RuleC x ns → Der k e (ns ++ S') → Der k e S
  two : {e : Env} {S S' : List Node} {x : Node} {ns₁ ns₂ : List Node} {k₁ k₂ : ℕ} →
    Pick S x S' → Rule2 x ns₁ ns₂ → Der k₁ e (ns₁ ++ S') → Der k₂ e (ns₂ ++ S') → Der (k₁ + k₂) e S
  pad : {e : Env} {S : List Node} {k : ℕ} → Der k e S → Der (suc k) e S

------------------------------------------------------------------------
-- The table is a partition

tf≢ : {b : Bool} → b ≡ true → b ≡ false → {A : Set} → A
tf≢ h1 h2 = ⊥-elim (true≢false (trans (sym h1) h2))

ax-ruleC : {e : Env} {x : Node} {ns : List Node} → Ax e x → RuleC x ns → ⊥
ax-ruleC (ax-atom _) ()
ax-ruleC (ax-top h1) (r-top h2) = tf≢ h2 h1
ax-ruleC (ax-bot h1) (r-bot h2) = tf≢ h2 h1
ax-ruleC (ax-neg h1 h2) (negDrop h3 _) = tf≢ h3 h1
ax-ruleC (ax-neg h1 h2) (negT h3 _) = tf≢ h3 h1
ax-ruleC (ax-neg h1 h2) (negF _ h3) = tf≢ h3 h2
ax-ruleC (ax-conj h1 h2) (conjDrop h3 _) = tf≢ h3 h1
ax-ruleC (ax-conj h1 h2) (conjT h3 _) = tf≢ h3 h1
ax-ruleC (ax-disj h1 h2) (disjDrop h3 _) = tf≢ h3 h1
ax-ruleC (ax-disj h1 h2) (disjF _ h3) = tf≢ h3 h2

ax-rule2 : {e : Env} {x : Node} {n₁ n₂ : List Node} → Ax e x → Rule2 x n₁ n₂ → ⊥
ax-rule2 (ax-conj h1 h2) (conjF _ h3) = tf≢ h3 h2
ax-rule2 (ax-disj h1 h2) (disjT h3 _) = tf≢ h3 h1

ruleC-rule2 : {x : Node} {ns n₁ n₂ : List Node} → RuleC x ns → Rule2 x n₁ n₂ → ⊥
ruleC-rule2 (conjDrop h1 h2) (conjF h3 _) = tf≢ h1 h3
ruleC-rule2 (conjT h1 h2) (conjF h3 _) = tf≢ h1 h3
ruleC-rule2 (disjDrop h1 h2) (disjT _ h3) = tf≢ h2 h3
ruleC-rule2 (disjF h1 h2) (disjT h3 _) = tf≢ h3 h1

ruleC-not-atom : {s : Sign} {n : ℕ} {ns : List Node} → RuleC (s , atom n) ns → ⊥
ruleC-not-atom ()

ruleC-det : {x : Node} {ns ns' : List Node} → RuleC x ns → RuleC x ns' → ns ≡ ns'
ruleC-det (r-top _) (r-top _) = refl
ruleC-det (r-bot _) (r-bot _) = refl
ruleC-det (negDrop _ _) (negDrop _ _) = refl
ruleC-det (negDrop _ h2) (negT _ h3) = tf≢ h2 h3
ruleC-det (negDrop h1 _) (negF h3 _) = tf≢ h1 h3
ruleC-det (negT _ h2) (negDrop _ h3) = tf≢ h3 h2
ruleC-det (negT _ _) (negT _ _) = refl
ruleC-det (negT h1 _) (negF h3 _) = tf≢ h1 h3
ruleC-det (negF h1 _) (negDrop h3 _) = tf≢ h3 h1
ruleC-det (negF h1 _) (negT h3 _) = tf≢ h3 h1
ruleC-det (negF _ _) (negF _ _) = refl
ruleC-det (conjDrop _ _) (conjDrop _ _) = refl
ruleC-det (conjDrop _ h2) (conjT _ h3) = tf≢ h2 h3
ruleC-det (conjT _ h2) (conjDrop _ h3) = tf≢ h3 h2
ruleC-det (conjT _ _) (conjT _ _) = refl
ruleC-det (disjDrop _ _) (disjDrop _ _) = refl
ruleC-det (disjDrop h1 _) (disjF h3 _) = tf≢ h1 h3
ruleC-det (disjF h1 _) (disjDrop h3 _) = tf≢ h3 h1
ruleC-det (disjF _ _) (disjF _ _) = refl
ruleC-det r-imp r-imp = refl
ruleC-det r-xor r-xor = refl
ruleC-det r-xnor r-xnor = refl

rule2-det : {x : Node} {n₁ n₂ m₁ m₂ : List Node} → Rule2 x n₁ n₂ → Rule2 x m₁ m₂ → (n₁ ≡ m₁) × (n₂ ≡ m₂)
rule2-det (conjF _ _) (conjF _ _) = refl , refl
rule2-det (disjT _ _) (disjT _ _) = refl , refl

------------------------------------------------------------------------
-- Structural lemmas

der-add : (d : ℕ) {k : ℕ} {e : Env} {S : List Node} → Der k e S → Der (d + k) e S
der-add zero h = h
der-add (suc d) h = pad (der-add d h)

-- The index is an upper bound: it may always be raised.
der-mono : {k k' : ℕ} {e : Env} {S : List Node} → Der k e S → k ≤ k' → Der k' e S
der-mono {e = e} {S = S} h hk with le-dest hk
... | d , hd = subst (λ j → Der j e S) hd (der-add d h)

der-pos : {k : ℕ} {e : Env} {S : List Node} → Der k e S → 1 ≤ k
der-pos (ax _ _) = ≤-refl
der-pos (d-atom _ _ d) = der-pos d
der-pos (one _ _ d) = der-pos d
der-pos (two {k₁ = k₁} {k₂ = k₂} _ _ d₁ _) = ≤-trans (der-pos d₁) (le-add-right k₁ k₂)
der-pos (pad d) = ≤-trans (der-pos d) ≤-suc

-- An axiom survives a refinement of the environment.
ax-sub : {e e' : Env} → Sub e' e → {x : Node} → Ax e x → Ax e' x
ax-sub {e} {e'} h (ax-atom {s = s} {n = n} hemp) =
  ax-atom (empty-sub {inter (e n) s} {inter (e' n) s} hemp
    (λ v hv → andI (e n v) (s v) (h n v (fst (andT (e' n v) (s v) hv))) (snd (andT (e' n v) (s v) hv))))
ax-sub h (ax-top h1) = ax-top h1
ax-sub h (ax-bot h1) = ax-bot h1
ax-sub h (ax-neg h1 h2) = ax-neg h1 h2
ax-sub h (ax-conj h1 h2) = ax-conj h1 h2
ax-sub h (ax-disj h1 h2) = ax-disj h1 h2

ax-congr : {e e' : Env} → EnvEq e e' → {x : Node} → Ax e x → Ax e' x
ax-congr h a = ax-sub (sub-of-envEq (envEq-symm h)) a

-- The narrowed cell sits inside the old one.
upd-inter-sub : (e : Env) (n : ℕ) (s : Sign) → Sub (upd e n (inter (e n) s)) e
upd-inter-sub e n s k x hx with k ≟ℕ n
... | yes refl = fst (andT (e k x) (s x) (trans (sym (upd-same e k (inter (e k) s) x)) hx))
... | no hk = trans (sym (upd-other e (inter (e n) s) hk x)) hx

inter-congr-left : {e e' : Env} → EnvEq e e' → (n : ℕ) (s : Sign) → (x : V) → inter (e n) s x ≡ inter (e' n) s x
inter-congr-left h n s x = cong (_&& s x) (h n x)

-- Derivations respect pointwise-equal environments.
der-congr : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {e' : Env} → EnvEq e e' → Der k e' S
der-congr (ax p a) h = ax p (ax-congr h a)
der-congr {e = e} (d-atom {s = s} {n = n} p hne d) {e'} h =
  d-atom p (trans (sym (sIsEmpty-congr (inter-congr-left h n s))) hne) (der-congr d (upd-congr h n (inter-congr-left h n s)))
der-congr (one p r d) h = one p r (der-congr d h)
der-congr (two p r d₁ d₂) h = two p r (der-congr d₁ h) (der-congr d₂ h)
der-congr (pad d) h = pad (der-congr d h)

-- REFINING THE ENVIRONMENT CAN ONLY HELP.
der-refine : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {e' : Env} → Sub e' e → Der k e' S
der-refine (ax p a) h = ax p (ax-sub h a)
der-refine {e = e} (d-atom {s = s} {n = n} p hne d) {e'} h = boolCase (sIsEmpty (inter (e' n) s))
  (λ hne' → der-mono (ax p (ax-atom hne')) (der-pos d))
  (λ hne' → d-atom p hne' (der-refine d (upd-sub h n (λ x hx →
     andI (e n x) (s x) (h n x (fst (andT (e' n x) (s x) hx))) (snd (andT (e' n x) (s x) hx))))))
der-refine (one p r d) h = one p r (der-refine d h)
der-refine (two p r d₁ d₂) h = two p r (der-refine d₁ h) (der-refine d₂ h)
der-refine (pad d) h = pad (der-refine d h)

-- WEAKENING IS FREE: insert a node anywhere, same leaves.
der-weak : {k : ℕ} {e : Env} {S Sw : List Node} {nd : Node} → Der k e S → Ins nd S Sw → Der k e Sw
der-weak (ax p a) i with pick-ins p i
... | _ , p' , _ = ax p' a
der-weak (d-atom p hne d) i with pick-ins p i
... | _ , p' , i' = d-atom p' hne (der-weak d i')
der-weak {nd = nd} (one {ns = ns} p r d) i with pick-ins p i
... | _ , p' , i' = one p' r (der-weak d (ins-append nd ns i'))
der-weak {nd = nd} (two {ns₁ = n₁} {ns₂ = n₂} p r d₁ d₂) i with pick-ins p i
... | _ , p' , i' = two p' r (der-weak d₁ (ins-append nd n₁ i')) (der-weak d₂ (ins-append nd n₂ i'))
der-weak (pad d) i = pad (der-weak d i)

-- EXCHANGE IS FREE.
der-perm : {k : ℕ} {e : Env} {S S' : List Node} → Der k e S → Perm S S' → Der k e S'
der-perm (ax p a) q with perm-pick q p
... | _ , p' , _ = ax p' a
der-perm (d-atom p hne d) q with perm-pick q p
... | _ , p' , q' = d-atom p' hne (der-perm d q')
der-perm (one {ns = ns} p r d) q with perm-pick q p
... | _ , p' , q' = one p' r (der-perm d (perm-append-left ns q'))
der-perm (two {ns₁ = n₁} {ns₂ = n₂} p r d₁ d₂) q with perm-pick q p
... | _ , p' , q' = two p' r (der-perm d₁ (perm-append-left n₁ q')) (der-perm d₂ (perm-append-left n₂ q'))
der-perm (pad d) q = pad (der-perm d q)

-- Two blocks in front may be swapped.
der-swap-front : {k : ℕ} {e : Env} (a b R : List Node) → Der k e (a ++ (b ++ R)) → Der k e (b ++ (a ++ R))
der-swap-front a b R d = der-perm d
  (subst (λ t → Perm t (b ++ (a ++ R))) (appAssoc a b R)
    (subst (λ t → Perm ((a ++ b) ++ R) t) (appAssoc b a R) (perm-append-right R (perm-append-comm a b))))

------------------------------------------------------------------------
-- Inversion — height-preserving, at any position

-- A ONE-PREMISE RULE CAN BE APPLIED FIRST.
inv1 : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {x : Node} {S' ns : List Node} → Pick S x S' → RuleC x ns → Der k e (ns ++ S')
inv1 (ax p a) {ns = ns} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (ax-ruleC a r)
... | inr (S₃ , p1 , p2) = ax (pick-append ns p2) a
inv1 (d-atom p hne d) {ns = ns} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (ruleC-not-atom r)
... | inr (S₃ , p1 , p2) = d-atom (pick-append ns p2) hne (inv1 d p1 r)
inv1 {k} {e} (one {ns = ns₂} p r₂ d) {S' = S'} {ns = ns} px r with pick-pick p px
... | inl (refl , refl) = subst (λ t → Der k e (t ++ S')) (sym (ruleC-det r r₂)) d
... | inr (S₃ , p1 , p2) = one (pick-append ns p2) r₂ (der-swap-front ns ns₂ S₃ (inv1 d (pick-append ns₂ p1) r))
inv1 (two {ns₁ = n₁} {ns₂ = n₂} p r₂ d₁ d₂) {ns = ns} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (ruleC-rule2 r r₂)
... | inr (S₃ , p1 , p2) =
  two (pick-append ns p2) r₂ (der-swap-front ns n₁ S₃ (inv1 d₁ (pick-append n₁ p1) r)) (der-swap-front ns n₂ S₃ (inv1 d₂ (pick-append n₂ p1) r))
inv1 (pad d) px r = pad (inv1 d px r)

-- A TWO-PREMISE RULE CAN BE APPLIED FIRST, each branch with the whole bound.
inv2 : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {x : Node} {S' n₁ n₂ : List Node} → Pick S x S' → Rule2 x n₁ n₂ →
  Der k e (n₁ ++ S') × Der k e (n₂ ++ S')
inv2 (ax p a) {n₁ = n₁} {n₂ = n₂} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (ax-rule2 a r)
... | inr (S₃ , p1 , p2) = ax (pick-append n₁ p2) a , ax (pick-append n₂ p2) a
inv2 (d-atom p hne d) {n₁ = n₁} {n₂ = n₂} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (rule2-not-atom r)
  where
  rule2-not-atom : {s : Sign} {m : ℕ} {a b : List Node} → Rule2 (s , atom m) a b → ⊥
  rule2-not-atom ()
... | inr (S₃ , p1 , p2) with inv2 d p1 r
...   | d₁ , d₂ = d-atom (pick-append n₁ p2) hne d₁ , d-atom (pick-append n₂ p2) hne d₂
inv2 (one {ns = ns} p rc d) {n₁ = n₁} {n₂ = n₂} px r with pick-pick p px
... | inl (refl , _) = ⊥-elim (ruleC-rule2 rc r)
... | inr (S₃ , p1 , p2) with inv2 d (pick-append ns p1) r
...   | d₁ , d₂ = one (pick-append n₁ p2) rc (der-swap-front n₁ ns S₃ d₁) , one (pick-append n₂ p2) rc (der-swap-front n₂ ns S₃ d₂)
inv2 {e = e} (two {ns₁ = m₁} {ns₂ = m₂} {k₁ = k₁} {k₂ = k₂} p r₂ d₁ d₂) {S' = S'} {n₁ = n₁} {n₂ = n₂} px r with pick-pick p px
... | inl (refl , refl) with rule2-det r₂ r
...   | refl , refl = der-mono d₁ (le-add-right k₁ k₂) , der-mono d₂ (le-add-left k₁ k₂)
inv2 (two {ns₁ = m₁} {ns₂ = m₂} p r₂ d₁ d₂) {n₁ = n₁} {n₂ = n₂} px r | inr (S₃ , p1 , p2)
  with inv2 d₁ (pick-append m₁ p1) r | inv2 d₂ (pick-append m₂ p1) r
... | a₁ , a₂ | b₁ , b₂ =
  two (pick-append n₁ p2) r₂ (der-swap-front n₁ m₁ S₃ a₁) (der-swap-front n₁ m₂ S₃ b₁) ,
  two (pick-append n₂ p2) r₂ (der-swap-front n₂ m₁ S₃ a₂) (der-swap-front n₂ m₂ S₃ b₂)
inv2 (pad d) px r with inv2 d px r
... | d₁ , d₂ = pad d₁ , pad d₂

swap3 : (p q r : Bool) → ((p && q) && r) ≡ ((p && r) && q)
swap3 p q r = trans (bandAssoc p q r) (trans (cong (p &&_) (bandComm q r)) (sym (bandAssoc p r q)))

-- The cell after narrowing by a, then by b.
twoNarrow : (e : Env) (k : ℕ) (a b : Sign) (x : V) →
  upd (upd e k (inter (e k) a)) k (inter (upd e k (inter (e k) a) k) b) k x ≡ ((e k x && a x) && b x)
twoNarrow e k a b x = trans (upd-same (upd e k (inter (e k) a)) k (inter (upd e k (inter (e k) a) k) b) x) (cong (_&& b x) (upd-same e k (inter (e k) a) x))

-- Narrowing one cell by two signs, in either order, is one narrowing.
upd-twice-inter : (e : Env) (n : ℕ) (a b : Sign) →
  EnvEq (upd (upd e n (inter (e n) a)) n (inter (upd e n (inter (e n) a) n) b))
        (upd (upd e n (inter (e n) b)) n (inter (upd e n (inter (e n) b) n) a))
upd-twice-inter e n a b k x with k ≟ℕ n
... | yes refl = trans (twoNarrow e k a b x) (trans (swap3 (e k x) (a x) (b x)) (sym (twoNarrow e k b a x)))
... | no hk = trans (upd-other (upd e n (inter (e n) a)) _ hk x) (trans (upd-other e (inter (e n) a) hk x)
                 (sym (trans (upd-other (upd e n (inter (e n) b)) _ hk x) (upd-other e (inter (e n) b) hk x))))

-- The cell narrowed by s, then by s', has the cell narrowed by s', then by s.
cellSwap : (e : Env) (n : ℕ) (s s' : Sign) (x : V) →
  inter (upd e n (inter (e n) s) n) s' x ≡ inter (upd e n (inter (e n) s') n) s x
cellSwap e n s s' x = trans (cong (_&& s' x) (upd-same e n (inter (e n) s) x))
  (trans (swap3 (e n x) (s x) (s' x)) (sym (cong (_&& s x) (upd-same e n (inter (e n) s') x))))

axAtom : {e : Env} {s : Sign} {n : ℕ} → Ax e (s , atom n) → sIsEmpty (inter (e n) s) ≡ true
axAtom (ax-atom h) = h

AtomInv : ℕ → Env → Sign → ℕ → List Node → Set
AtomInv k e s n S' = (sIsEmpty (inter (e n) s) ≡ true) ⊎ ((sIsEmpty (inter (e n) s) ≡ false) × Der k (upd e n (inter (e n) s)) S')

-- AN ATOM CAN BE NARROWED FIRST: either its cell dies, or the derivation continues under the narrowed cell.
inv-atom : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {s : Sign} {n : ℕ} {S' : List Node} → Pick S (s , atom n) S' → AtomInv k e s n S'
inv-atom {e = e} (ax p a) {s} {n} px with pick-pick p px
... | inl (refl , refl) = inl (axAtom a)
... | inr (S₃ , p1 , p2) = boolCase (sIsEmpty (inter (e n) s)) inl (λ hne → inr (hne , ax p2 (ax-sub (upd-inter-sub e n s) a)))
inv-atom (d-atom p hne' d) px with pick-pick p px
... | inl (refl , refl) = inr (hne' , d)
inv-atom {k} {e} (d-atom {s = s'} {n = m} p hne' d) {s} {n} px | inr (S₃ , p1 , p2) =
  boolCase (sIsEmpty (inter (e n) s)) inl (λ hne → inr (hne , rest hne (m ≟ℕ n)))
  where
  rest : sIsEmpty (inter (e n) s) ≡ false → Dec (m ≡ n) → Der k (upd e n (inter (e n) s)) _
  rest hne (yes refl) with inv-atom d p1
  ... | inl hemp = der-mono (ax p2 (ax-atom (trans (sIsEmpty-congr (cellSwap e m s s')) hemp))) (der-pos d)
  ... | inr (hne2 , d2) = d-atom p2 (trans (sIsEmpty-congr (cellSwap e m s s')) hne2) (der-congr d2 (envEq-symm (upd-twice-inter e m s s')))
  rest hne (no hmn) with inv-atom d p1
  ... | inl hemp = ⊥-elim (true≢false (trans (sym hemp) (trans (sIsEmpty-congr hcell) hne)))
    where
    hcell : (x : V) → inter (upd e m (inter (e m) s') n) s x ≡ inter (e n) s x
    hcell x = cong (_&& s x) (upd-other e (inter (e m) s') (λ h → hmn (sym h)) x)
  ... | inr (_ , d2) = d-atom p2 (trans (sIsEmpty-congr (λ x → cong (_&& s' x) (upd-other e (inter (e n) s) hmn x))) hne')
         (der-congr d2 (envEq-trans (upd-congr (envEq-refl (upd e m (inter (e m) s'))) n hcell)
           (envEq-trans (upd-comm e hmn (inter (e m) s') (inter (e n) s))
             (upd-congr (envEq-refl (upd e n (inter (e n) s))) m (λ x → sym (cong (_&& s' x) (upd-other e (inter (e n) s) hmn x)))))))
    where
    hcell : (x : V) → inter (upd e m (inter (e m) s') n) s x ≡ inter (e n) s x
    hcell x = cong (_&& s x) (upd-other e (inter (e m) s') (λ h → hmn (sym h)) x)
inv-atom (one p rc d) px with pick-pick p px
... | inl (refl , _) = ⊥-elim (ruleC-not-atom rc)
inv-atom (one {ns = ns} p rc d) px | inr (S₃ , p1 , p2) with inv-atom d (pick-append ns p1)
... | inl hemp = inl hemp
... | inr (hne , d') = inr (hne , one p2 rc d')
inv-atom (two p r₂ d₁ d₂) px with pick-pick p px
... | inl (refl , _) = ⊥-elim (r2na r₂)
  where
  r2na : {s : Sign} {m : ℕ} {a b : List Node} → Rule2 (s , atom m) a b → ⊥
  r2na ()
inv-atom (two {ns₁ = n₁} {ns₂ = n₂} p r₂ d₁ d₂) px | inr (S₃ , p1 , p2) with inv-atom d₁ (pick-append n₁ p1)
... | inl hemp = inl hemp
... | inr (hne₁ , e₁) with inv-atom d₂ (pick-append n₂ p1)
...   | inl hemp = inl hemp
...   | inr (_ , e₂) = inr (hne₁ , two p2 r₂ e₁ e₂)
inv-atom (pad d) px with inv-atom d px
... | inl hemp = inl hemp
... | inr (hne , d') = inr (hne , pad d')

------------------------------------------------------------------------
-- The atomic cut: one cell, split two ways

-- Narrowing by a and then by s is narrowing by a ∩ s.
upd-upd-same-inter : (e : Env) (n : ℕ) (a s : Sign) →
  EnvEq (upd (upd e n (inter (e n) a)) n (inter (upd e n (inter (e n) a) n) s)) (upd e n (inter (inter (e n) a) s))
upd-upd-same-inter e n a s k x with k ≟ℕ n
... | yes refl = trans (twoNarrow e k a s x) (sym (upd-same e k (inter (inter (e k) a) s) x))
... | no hk = trans (upd-other (upd e n (inter (e n) a)) _ hk x) (trans (upd-other e (inter (e n) a) hk x) (sym (upd-other e _ hk x)))

absorbB : (u a s : Bool) → (u ≡ true → s ≡ true → a ≡ true) → ((u && a) && s) ≡ (u && s)
absorbB false a s _ = refl
absorbB true true true _ = refl
absorbB true false true h = ⊥-elim (true≢false (sym (h refl refl)))
absorbB true true false _ = refl
absorbB true false false _ = refl

-- A middle sign that the outer two already force is absorbed.
inter-absorb-mid : (u a s : Sign) → ((x : V) → u x ≡ true → s x ≡ true → a x ≡ true) → (x : V) → inter (inter u a) s x ≡ inter u s x
inter-absorb-mid u a s h x = absorbB (u x) (a x) (s x) (h x)

inter-swap : (u a s : Sign) → (x : V) → inter (inter u a) s x ≡ inter (inter u s) a x
inter-swap u a s x = swap3 (u x) (a x) (s x)

-- The narrowed-by-c cell of e₀, at its own index.
cellAt : (e₀ : Env) (n : ℕ) (c : Sign) (x : V) → upd e₀ n (inter (e₀ n) c) n x ≡ (e₀ n x && c x)
cellAt e₀ n c x = upd-same e₀ n (inter (e₀ n) c) x

-- An empty middle: if (u∩a)∩s and (u∩b)∩s are both empty and a ∪ b covers u, then u∩s is empty.
both-empty : (u a b s : Sign) → ((x : V) → u x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)) →
  sIsEmpty (inter (inter u a) s) ≡ true → sIsEmpty (inter (inter u b) s) ≡ true → sIsEmpty (inter u s) ≡ true
both-empty u a b s hcov ha hb = none-empty {inter u s} (λ x → notT (u x && s x) (λ hx → go x (andT (u x) (s x) hx)))
  where
  go : (x : V) → (u x ≡ true) × (s x ≡ true) → ⊥
  go x (h1 , h2) with hcov x h1
  ... | inl hA = ft (trans (sym (empty-none {inter (inter u a) s} ha x)) (andI (u x && a x) (s x) (andI (u x) (a x) h1 hA) h2))
  ... | inr hB = ft (trans (sym (empty-none {inter (inter u b) s} hb x)) (andI (u x && b x) (s x) (andI (u x) (b x) h1 hB) h2))

-- If (u∩a)∩s is empty and a ∪ b covers u, then on u∩s the sign b holds.
force-other : (u a b s : Sign) → ((x : V) → u x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)) →
  sIsEmpty (inter (inter u a) s) ≡ true → (x : V) → u x ≡ true → s x ≡ true → b x ≡ true
force-other u a b s hcov ha x h1 h2 with hcov x h1
... | inr hB = hB
... | inl hA = ⊥-elim (ft (trans (sym (empty-none {inter (inter u a) s} ha x)) (andI (u x && a x) (s x) (andI (u x) (a x) h1 hA) h2)))

swap-cov : {u a b : Sign} → ((x : V) → u x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)) → (x : V) → u x ≡ true → (b x ≡ true) ⊎ (a x ≡ true)
swap-cov hcov x h with hcov x h
... | inl ha = inr ha
... | inr hb = inl hb

-- THE ATOMIC CUT: a derivation under the cell narrowed by a and one under the cell narrowed by b, with a ∪ b covering
-- the cell, give a derivation under the cell itself — with at most the PRODUCT of the two leaf counts.
cut-env : {k₁ : ℕ} {e : Env} {S : List Node} → Der k₁ e S →
  {k₂ : ℕ} {n : ℕ} {a b : Sign} {e₀ : Env} →
  EnvEq e (upd e₀ n (inter (e₀ n) a)) → Der k₂ (upd e₀ n (inter (e₀ n) b)) S →
  ((x : V) → e₀ n x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)) → sIsEmpty (e₀ n) ≡ false → Der (k₁ * k₂) e₀ S
cut-env {e = e} (ax {x = y} p ax0) {k₂} {n} {a} {b} {e₀} he d₂ hcov hne0 = axCase ax0
  where
  hk : 1 ≤ 1 * k₂
  hk = subst (λ t → 1 ≤ t) (sym (one-mul k₂)) (der-pos d₂)
  axCase : Ax e y → Der (1 * k₂) e₀ _
  axCase (ax-atom {s = s'} {n = m} hemp) with m ≟ℕ n
  ... | no hmn = der-mono (ax p (ax-atom (trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (trans (he m x) (upd-other e₀ (inter (e₀ n) a) hmn x))))) hemp))) hk
  ... | yes refl with inv-atom d₂ p
  ...   | inl hemp2 = der-mono (ax p (ax-atom (both-empty (e₀ m) a b s' hcov hemp' hemp2'))) hk
    where
    hemp' : sIsEmpty (inter (inter (e₀ m) a) s') ≡ true
    hemp' = trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (trans (he m x) (cellAt e₀ m a x))))) hemp
    hemp2' : sIsEmpty (inter (inter (e₀ m) b) s') ≡ true
    hemp2' = trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (cellAt e₀ m b x)))) hemp2
  ...   | inr (hne2 , d2') = der-mono (d-atom p hne3 d3) (subst (λ t → k₂ ≤ t) (sym (one-mul k₂)) ≤-refl)
    where
    hemp' : sIsEmpty (inter (inter (e₀ m) a) s') ≡ true
    hemp' = trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (trans (he m x) (cellAt e₀ m a x))))) hemp
    MID : (x : V) → inter (upd e₀ m (inter (e₀ m) b) m) s' x ≡ inter (e₀ m) s' x
    MID x = trans (cong (_&& s' x) (cellAt e₀ m b x)) (inter-absorb-mid (e₀ m) b s' (force-other (e₀ m) a b s' hcov hemp') x)
    d3 : Der k₂ (upd e₀ m (inter (e₀ m) s')) _
    d3 = der-congr d2' (envEq-trans (upd-twice e₀ m (inter (e₀ m) b) _) (upd-congr (envEq-refl e₀) m MID))
    hne3 : sIsEmpty (inter (e₀ m) s') ≡ false
    hne3 = trans (sym (sIsEmpty-congr MID)) hne2
  axCase (ax-top h1) = der-mono (ax p (ax-top h1)) hk
  axCase (ax-bot h1) = der-mono (ax p (ax-bot h1)) hk
  axCase (ax-neg h1 h2) = der-mono (ax p (ax-neg h1 h2)) hk
  axCase (ax-conj h1 h2) = der-mono (ax p (ax-conj h1 h2)) hk
  axCase (ax-disj h1 h2) = der-mono (ax p (ax-disj h1 h2)) hk
cut-env {e = e} (d-atom {s = s'} {n = m} {k = k₁} p hne' d) {k₂} {n} {a} {b} {e₀} he d₂ hcov hne0 with m ≟ℕ n
... | no hmn = byInv (inv-atom d₂ p)
  where
  hnm : ¬ (n ≡ m)
  hnm h = hmn (sym h)
  A B C : Sign
  A = inter (e₀ n) a
  B = inter (e₀ n) b
  C = inter (e₀ m) s'
  E₁ : Env
  E₁ = upd e₀ m C
  h1k : 1 ≤ k₁ * k₂
  h1k = ≤-trans (der-pos d) (le-mul-pos-right k₁ (der-pos d₂))
  hcell : (x : V) → inter (e m) s' x ≡ inter (e₀ m) s' x
  hcell x = cong (_&& s' x) (trans (he m x) (upd-other e₀ A hmn x))
  byInv : AtomInv k₂ (upd e₀ n B) s' m _ → Der (k₁ * k₂) e₀ _
  byInv (inl hemp2) = der-mono (ax p (ax-atom (trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (upd-other e₀ B hmn x)))) hemp2))) h1k
  byInv (inr (hne2 , d2')) = d-atom p hne3 d4
    where
    he' : EnvEq (upd e m (inter (e m) s')) (upd E₁ n (inter (E₁ n) a))
    he' = envEq-trans (upd-congr he m hcell) (envEq-trans (upd-comm e₀ hnm A C)
            (upd-congr (envEq-refl E₁) n (λ x → sym (cong (_&& a x) (upd-other e₀ C hnm x)))))
    d3 : Der k₂ (upd E₁ n (inter (E₁ n) b)) _
    d3 = der-congr d2' (envEq-trans (upd-congr (envEq-refl (upd e₀ n B)) m (λ x → cong (_&& s' x) (upd-other e₀ B hmn x)))
           (envEq-trans (upd-comm e₀ hnm B C) (upd-congr (envEq-refl E₁) n (λ x → sym (cong (_&& b x) (upd-other e₀ C hnm x))))))
    hcov' : (x : V) → E₁ n x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)
    hcov' x hx = hcov x (trans (sym (upd-other e₀ C hnm x)) hx)
    hne0' : sIsEmpty (E₁ n) ≡ false
    hne0' = trans (sIsEmpty-congr (upd-other e₀ C hnm)) hne0
    d4 : Der (k₁ * k₂) E₁ _
    d4 = cut-env d he' d3 hcov' hne0'
    hne3 : sIsEmpty (inter (e₀ m) s') ≡ false
    hne3 = trans (sym (sIsEmpty-congr hcell)) hne'
... | yes refl = byInv (inv-atom d₂ p)
  where
  A B C : Sign
  A = inter (e₀ m) a
  B = inter (e₀ m) b
  C = inter (e₀ m) s'
  E₁ : Env
  E₁ = upd e₀ m C
  hcell : (x : V) → inter (e m) s' x ≡ inter (inter (e₀ m) a) s' x
  hcell x = cong (_&& s' x) (trans (he m x) (cellAt e₀ m a x))
  hneA : sIsEmpty (inter (inter (e₀ m) a) s') ≡ false
  hneA = trans (sym (sIsEmpty-congr hcell)) hne'
  hneS : sIsEmpty C ≡ false
  hneS with nonempty-some {inter (inter (e₀ m) a) s'} hneA
  ... | x , hx = sNonempty-of-mem {C} x (andI (e₀ m x) (s' x) (fst (andT (e₀ m x) (a x) (fst (andT (e₀ m x && a x) (s' x) hx)))) (snd (andT (e₀ m x && a x) (s' x) hx)))
  hd : EnvEq (upd e m (inter (e m) s')) (upd e₀ m (inter (inter (e₀ m) a) s'))
  hd = envEq-trans (upd-congr he m hcell) (upd-twice e₀ m A _)
  byInv : AtomInv k₂ (upd e₀ m B) s' m _ → Der (k₁ * k₂) e₀ _
  byInv (inl hemp2) = der-mono (d-atom p hneS d') (le-mul-pos-right k₁ (der-pos d₂))
    where
    hemp2' : sIsEmpty (inter (inter (e₀ m) b) s') ≡ true
    hemp2' = trans (sym (sIsEmpty-congr (λ x → cong (_&& s' x) (cellAt e₀ m b x)))) hemp2
    d' : Der k₁ E₁ _
    d' = der-congr d (envEq-trans hd (upd-congr (envEq-refl e₀) m
           (inter-absorb-mid (e₀ m) a s' (force-other (e₀ m) b a s' (swap-cov {e₀ m} {a} {b} hcov) hemp2'))))
  byInv (inr (hne2 , d2')) = d-atom p hneS (cut-env d he' d3 hcov' hne0')
    where
    he' : EnvEq (upd e m (inter (e m) s')) (upd E₁ m (inter (E₁ m) a))
    he' = envEq-trans hd (envEq-trans (upd-congr (envEq-refl e₀) m (inter-swap (e₀ m) a s')) (envEq-symm (upd-upd-same-inter e₀ m s' a)))
    d3 : Der k₂ (upd E₁ m (inter (E₁ m) b)) _
    d3 = der-congr d2' (envEq-trans (upd-twice e₀ m B _) (envEq-trans
           (upd-congr (envEq-refl e₀) m (λ x → trans (cong (_&& s' x) (cellAt e₀ m b x)) (inter-swap (e₀ m) b s' x)))
           (envEq-symm (upd-upd-same-inter e₀ m s' b))))
    hcov' : (x : V) → E₁ m x ≡ true → (a x ≡ true) ⊎ (b x ≡ true)
    hcov' x hx = hcov x (fst (andT (e₀ m x) (s' x) (trans (sym (cellAt e₀ m s' x)) hx)))
    hne0' : sIsEmpty (E₁ m) ≡ false
    hne0' = trans (sIsEmpty-congr (cellAt e₀ m s')) hneS
cut-env (one p rc d) he d₂ hcov hne0 = one p rc (cut-env d he (inv1 d₂ p rc) hcov hne0)
cut-env {e = e} (two {k₁ = k₁} {k₂ = k₂} p r₂ d₁ d₂) {k₂'} {e₀ = e₀} he d₃ hcov hne0 with inv2 d₃ p r₂
... | a₁ , a₂ = subst (λ t → Der t e₀ _) (sym (addMul k₁ k₂ k₂')) (two p r₂ (cut-env d₁ he a₁ hcov hne0) (cut-env d₂ he a₂ hcov hne0))
cut-env (pad {k = k} d) {k₂} he d₂ hcov hne0 = der-mono (cut-env d he d₂ hcov hne0) (le-add-left k₂ (k * k₂))

------------------------------------------------------------------------
-- The cut, by the rank of its formula — and its bound as a function

covTN : (x : V) → (SignT x ≡ true) ⊎ (SignN x ≡ true)
covTN T = inl refl
covTN F = inr refl
covTN Z = inr refl

covFP : (x : V) → (SignF x ≡ true) ⊎ (SignP x ≡ true)
covFP T = inr refl
covFP F = inl refl
covFP Z = inr refl

-- The two covering pairs: T against N ("not T") and F against P ("not F"). ¬ turns one into the other.
sig1 sig2 : Bool → Sign
sig1 true = SignT
sig1 false = SignF
sig2 true = SignN
sig2 false = SignP

-- The rewrites of → ⊕ ↔ into the basis {¬, ∧, ∨}, as the engine performs them.
basis : Fm → Fm
basis (atom n) = atom n
basis top = top
basis bot = bot
basis (neg φ) = neg (basis φ)
basis (conj φ ψ) = conj (basis φ) (basis ψ)
basis (disj φ ψ) = disj (basis φ) (basis ψ)
basis (imp φ ψ) = disj (neg (basis φ)) (basis ψ)
basis (xor φ ψ) = disj (conj (basis φ) (neg (basis ψ))) (conj (neg (basis φ)) (basis ψ))
basis (xnor φ ψ) = disj (conj (basis φ) (basis ψ)) (conj (neg (basis φ)) (neg (basis ψ)))

-- THE BOUND: the recursion of the procedure itself. An atom multiplies; ¬ flips the pair; ∧ and ∨ cut the two
-- subformulas in turn, the second cut fed by the first. The rows for → ⊕ ↔ are never reached (taken on basis φ).
B0 : Bool → ℕ → ℕ → Fm → ℕ
B0 _ k₁ k₂ (atom _) = k₁ * k₂
B0 _ k₁ k₂ top = k₁ * k₂
B0 _ k₁ k₂ bot = k₁ * k₂
B0 true k₁ k₂ (neg ψ) = B0 false k₁ k₂ ψ
B0 false k₁ k₂ (neg ψ) = B0 false k₂ k₁ ψ
B0 true k₁ k₂ (conj ψ χ) = B0 true (B0 true k₁ k₂ ψ) k₂ χ
B0 false k₁ k₂ (conj ψ χ) = B0 true (B0 true k₂ k₁ ψ) k₁ χ
B0 true k₁ k₂ (disj ψ χ) = B0 true k₁ (B0 true k₁ k₂ ψ) χ
B0 false k₁ k₂ (disj ψ χ) = B0 true k₂ (B0 true k₂ k₁ ψ) χ
B0 _ k₁ k₂ (imp _ _) = k₁ * k₂
B0 _ k₁ k₂ (xor _ _) = k₁ * k₂
B0 _ k₁ k₂ (xnor _ _) = k₁ * k₂

-- Cut on an atom, for any covering pair of signs.
cut-atom : {s₁ s₂ : Sign} → ((x : V) → (s₁ x ≡ true) ⊎ (s₂ x ≡ true)) → {k₁ k₂ : ℕ} {e : Env} {n : ℕ} {S : List Node} →
  Der k₁ e ((s₁ , atom n) ∷ S) → Der k₂ e ((s₂ , atom n) ∷ S) → ((m : ℕ) → sIsEmpty (e m) ≡ false) → Der (k₁ * k₂) e S
cut-atom {s₁} {s₂} hcov {k₁} {k₂} {e} {n} {S} d₁ d₂ he = go (inv-atom d₁ pk-here) (inv-atom d₂ pk-here)
  where
  killed : (s : Sign) → sIsEmpty (inter (e n) s) ≡ true → (x : V) → e n x ≡ true → s x ≡ true → ⊥
  killed s h x hx hs = ft (trans (sym (empty-none {inter (e n) s} h x)) (andI (e n x) (s x) hx hs))
  go : AtomInv k₁ e s₁ n S → AtomInv k₂ e s₂ n S → Der (k₁ * k₂) e S
  go (inl h1) (inl h2) with nonempty-some {e n} (he n)
  ... | x , hx with hcov x
  ...   | inl hs = ⊥-elim (killed s₁ h1 x hx hs)
  ...   | inr hs = ⊥-elim (killed s₂ h2 x hx hs)
  go (inl h1) (inr (_ , d2')) = der-mono (der-congr d2' (upd-absorb e n s₂ habs)) (le-mul-pos-left k₂ (der-pos d₁))
    where
    habs : (x : V) → e n x ≡ true → s₂ x ≡ true
    habs x hx with hcov x
    ... | inl hs = ⊥-elim (killed s₁ h1 x hx hs)
    ... | inr hs = hs
  go (inr (_ , d1')) (inl h2) = der-mono (der-congr d1' (upd-absorb e n s₁ habs)) (le-mul-pos-right k₁ (der-pos d₂))
    where
    habs : (x : V) → e n x ≡ true → s₁ x ≡ true
    habs x hx with hcov x
    ... | inl hs = hs
    ... | inr hs = ⊥-elim (killed s₂ h2 x hx hs)
  go (inr (_ , d1')) (inr (_ , d2')) = cut-env d1' {k₂} {n} {s₁} {s₂} {e} (envEq-refl _) d2' (λ x _ → hcov x) (he n)

-- SYNTACTIC CUT ELIMINATION, WITH ITS BOUND. By recursion on the rank of φ; every step is an inversion, a weakening,
-- or a smaller cut — never a model.
cutP : (m : ℕ) (pol : Bool) (φ : Fm) → size φ ≤ m → {k₁ k₂ : ℕ} {e : Env} {S : List Node} →
  Der k₁ e ((sig1 pol , φ) ∷ S) → Der k₂ e ((sig2 pol , φ) ∷ S) → ((n : ℕ) → sIsEmpty (e n) ≡ false) → Der (B0 pol k₁ k₂ (basis φ)) e S
cutP m true (atom _) _ d₁ d₂ he = cut-atom covTN d₁ d₂ he
cutP m false (atom _) _ d₁ d₂ he = cut-atom covFP d₁ d₂ he
cutP m true top _ {k₁} d₁ d₂ he = der-mono (inv1 d₁ pk-here (r-top refl)) (le-mul-pos-right k₁ (der-pos d₂))
cutP m false top _ {k₁} {k₂} d₁ d₂ he = der-mono (inv1 d₂ pk-here (r-top refl)) (le-mul-pos-left k₂ (der-pos d₁))
cutP m true bot _ {k₁} {k₂} d₁ d₂ he = der-mono (inv1 d₂ pk-here (r-bot refl)) (le-mul-pos-left k₂ (der-pos d₁))
cutP m false bot _ {k₁} d₁ d₂ he = der-mono (inv1 d₁ pk-here (r-bot refl)) (le-mul-pos-right k₁ (der-pos d₂))
cutP zero _ (neg _) ()
cutP zero _ (conj _ _) ()
cutP zero _ (disj _ _) ()
cutP zero _ (imp _ _) ()
cutP zero _ (xor _ _) ()
cutP zero _ (xnor _ _) ()
cutP (suc m) true (neg ψ) (s≤s hs) d₁ d₂ he =
  cutP m false ψ hs (inv1 d₁ pk-here (negT refl refl)) (inv1 d₂ pk-here (negF refl refl)) he
cutP (suc m) false (neg ψ) (s≤s hs) d₁ d₂ he =
  cutP m false ψ hs (inv1 d₂ pk-here (negT refl refl)) (inv1 d₁ pk-here (negF refl refl)) he
cutP (suc m) true (conj ψ χ) (s≤s hs) d₁ d₂ he with inv2 d₂ pk-here (conjF refl refl)
... | b₁ , b₂ = cutP m true χ (≤-trans (le-add-left (size ψ) (size χ)) hs)
                  (cutP m true ψ (≤-trans (le-add-right (size ψ) (size χ)) hs) (inv1 d₁ pk-here (conjT refl refl)) (der-weak b₁ (ins-there ins-here)) he) b₂ he
cutP (suc m) false (conj ψ χ) (s≤s hs) d₁ d₂ he with inv2 d₁ pk-here (conjF refl refl)
... | a₁ , a₂ = cutP m true χ (≤-trans (le-add-left (size ψ) (size χ)) hs)
                  (cutP m true ψ (≤-trans (le-add-right (size ψ) (size χ)) hs) (inv1 d₂ pk-here (conjT refl refl)) (der-weak a₁ (ins-there ins-here)) he) a₂ he
cutP (suc m) true (disj ψ χ) (s≤s hs) d₁ d₂ he with inv2 d₁ pk-here (disjT refl refl)
... | a₁ , a₂ = cutP m true χ (≤-trans (le-add-left (size ψ) (size χ)) hs) a₂
                  (cutP m true ψ (≤-trans (le-add-right (size ψ) (size χ)) hs) (der-weak a₁ (ins-there ins-here)) (inv1 d₂ pk-here (disjF refl refl)) he) he
cutP (suc m) false (disj ψ χ) (s≤s hs) d₁ d₂ he with inv2 d₂ pk-here (disjT refl refl)
... | b₁ , b₂ = cutP m true χ (≤-trans (le-add-left (size ψ) (size χ)) hs) b₂
                  (cutP m true ψ (≤-trans (le-add-right (size ψ) (size χ)) hs) (der-weak b₁ (ins-there ins-here)) (inv1 d₁ pk-here (disjF refl refl)) he) he
cutP (suc m) true (imp ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m true (disj (neg ψ) χ) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-imp) (inv1 d₂ pk-here r-imp) he
cutP (suc m) false (imp ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m false (disj (neg ψ) χ) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-imp) (inv1 d₂ pk-here r-imp) he
cutP (suc m) true (xor ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m true (disj (conj ψ (neg χ)) (conj (neg ψ) χ)) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-xor) (inv1 d₂ pk-here r-xor) he
cutP (suc m) false (xor ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m false (disj (conj ψ (neg χ)) (conj (neg ψ) χ)) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-xor) (inv1 d₂ pk-here r-xor) he
cutP (suc m) true (xnor ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m true (disj (conj ψ χ) (conj (neg ψ) (neg χ))) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-xnor) (inv1 d₂ pk-here r-xnor) he
cutP (suc m) false (xnor ψ χ) (s≤s hs) d₁ d₂ he =
  cutP m false (disj (conj ψ χ) (conj (neg ψ) (neg χ))) (≤-trans ≤-suc hs) (inv1 d₁ pk-here r-xnor) (inv1 d₂ pk-here r-xnor) he

-- The headline form: cut on T / N, at the head, with the bound; and on the dual pair F / P.
cut-TN : {k₁ k₂ : ℕ} {e : Env} {S : List Node} (φ : Fm) → Der k₁ e ((SignT , φ) ∷ S) → Der k₂ e ((SignN , φ) ∷ S) →
  ((n : ℕ) → sIsEmpty (e n) ≡ false) → Der (B0 true k₁ k₂ (basis φ)) e S
cut-TN φ d₁ d₂ he = cutP (size φ) true φ ≤-refl d₁ d₂ he

cut-FP : {k₁ k₂ : ℕ} {e : Env} {S : List Node} (φ : Fm) → Der k₁ e ((SignF , φ) ∷ S) → Der k₂ e ((SignP , φ) ∷ S) →
  ((n : ℕ) → sIsEmpty (e n) ≡ false) → Der (B0 false k₁ k₂ (basis φ)) e S
cut-FP φ d₁ d₂ he = cutP (size φ) false φ ≤-refl d₁ d₂ he

------------------------------------------------------------------------
-- The engine is the special case that always picks the head

Ders : Env → List Node → Set
Ders e ws = Σ ℕ (λ k → Der k e ws)

-- EVERY CLOSED RUN OF THE ENGINE IS A DERIVATION, with pk-here at every step.
der-of-closes : (fuel : ℕ) (e : Env) (ws : List Node) → closes fuel e ws ≡ true → Ders e ws
der-of-closes zero e ws ()
der-of-closes (suc f) e [] ()
der-of-closes (suc f) e ((s , atom n) ∷ rest) h = aux (sIsEmpty (inter (e n) s)) refl h
  where
  aux : (b : Bool) → sIsEmpty (inter (e n) s) ≡ b → (if b then true else closes f (upd e n (inter (e n) s)) rest) ≡ true → Ders e ((s , atom n) ∷ rest)
  aux true hemp _ = 1 , ax pk-here (ax-atom hemp)
  aux false hemp h' with der-of-closes f _ rest h'
  ... | k , d = k , d-atom pk-here hemp d
der-of-closes (suc f) e ((s , top) ∷ rest) h = aux (s T) refl h
  where
  aux : (b : Bool) → s T ≡ b → (if b then closes f e rest else true) ≡ true → Ders e ((s , top) ∷ rest)
  aux true hT h' with der-of-closes f e rest h'
  ... | k , d = k , one pk-here (r-top hT) d
  aux false hT _ = 1 , ax pk-here (ax-top hT)
der-of-closes (suc f) e ((s , bot) ∷ rest) h = aux (s F) refl h
  where
  aux : (b : Bool) → s F ≡ b → (if b then closes f e rest else true) ≡ true → Ders e ((s , bot) ∷ rest)
  aux true hF h' with der-of-closes f e rest h'
  ... | k , d = k , one pk-here (r-bot hF) d
  aux false hF _ = 1 , ax pk-here (ax-bot hF)
der-of-closes (suc f) e ((s , neg φ) ∷ rest) h = aux (s T) (s F) refl refl h
  where
  aux : (bT bF : Bool) → s T ≡ bT → s F ≡ bF →
    (if bT then (if bF then closes f e rest else closes f e ((SignF , φ) ∷ rest)) else (if bF then closes f e ((SignP , φ) ∷ rest) else true)) ≡ true →
    Ders e ((s , neg φ) ∷ rest)
  aux true true hT hF h' with der-of-closes f e rest h'
  ... | k , d = k , one pk-here (negDrop hT hF) d
  aux true false hT hF h' with der-of-closes f e _ h'
  ... | k , d = k , one pk-here (negT hT hF) d
  aux false true hT hF h' with der-of-closes f e _ h'
  ... | k , d = k , one pk-here (negF hT hF) d
  aux false false hT hF _ = 1 , ax pk-here (ax-neg hT hF)
der-of-closes (suc f) e ((s , conj φ ψ) ∷ rest) h = aux (s T) (s F) refl refl h
  where
  aux : (bT bF : Bool) → s T ≡ bT → s F ≡ bF →
    (if bT then (if bF then closes f e rest else closes f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest))
     else (if bF then (closes f e ((SignN , φ) ∷ rest) && closes f e ((SignN , ψ) ∷ rest)) else true)) ≡ true →
    Ders e ((s , conj φ ψ) ∷ rest)
  aux true true hT hF h' with der-of-closes f e rest h'
  ... | k , d = k , one pk-here (conjDrop hT hF) d
  aux true false hT hF h' with der-of-closes f e _ h'
  ... | k , d = k , one pk-here (conjT hT hF) d
  aux false true hT hF h' with andT (closes f e ((SignN , φ) ∷ rest)) (closes f e ((SignN , ψ) ∷ rest)) h'
  ... | h1 , h2 with der-of-closes f e _ h1 | der-of-closes f e _ h2
  ...   | k₁ , d₁ | k₂ , d₂ = k₁ + k₂ , two pk-here (conjF hT hF) d₁ d₂
  aux false false hT hF _ = 1 , ax pk-here (ax-conj hT hF)
der-of-closes (suc f) e ((s , disj φ ψ) ∷ rest) h = aux (s T) (s F) refl refl h
  where
  aux : (bT bF : Bool) → s T ≡ bT → s F ≡ bF →
    (if bT then (if bF then closes f e rest else (closes f e ((SignT , φ) ∷ rest) && closes f e ((SignT , ψ) ∷ rest)))
     else (if bF then closes f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) else true)) ≡ true →
    Ders e ((s , disj φ ψ) ∷ rest)
  aux true true hT hF h' with der-of-closes f e rest h'
  ... | k , d = k , one pk-here (disjDrop hT hF) d
  aux true false hT hF h' with andT (closes f e ((SignT , φ) ∷ rest)) (closes f e ((SignT , ψ) ∷ rest)) h'
  ... | h1 , h2 with der-of-closes f e _ h1 | der-of-closes f e _ h2
  ...   | k₁ , d₁ | k₂ , d₂ = k₁ + k₂ , two pk-here (disjT hT hF) d₁ d₂
  aux false true hT hF h' with der-of-closes f e _ h'
  ... | k , d = k , one pk-here (disjF hT hF) d
  aux false false hT hF _ = 1 , ax pk-here (ax-disj hT hF)
der-of-closes (suc f) e ((s , imp φ ψ) ∷ rest) h with der-of-closes f e _ h
... | k , d = k , one pk-here r-imp d
der-of-closes (suc f) e ((s , xor φ ψ) ∷ rest) h with der-of-closes f e _ h
... | k , d = k , one pk-here r-xor d
der-of-closes (suc f) e ((s , xnor φ ψ) ∷ rest) h with der-of-closes f e _ h
... | k , d = k , one pk-here r-xnor d

------------------------------------------------------------------------
-- Soundness of the calculus — the one place a model appears, and only to connect back to the engine

satL-pick : (v : ℕ → V) {S : List Node} {x : Node} {S' : List Node} → Pick S x S' → satL v S ↔ (satN v x × satL v S')
satL-pick v pk-here = mk↔ (λ h → h) (λ h → h)
satL-pick v (pk-there p) = mk↔ (λ h → fst (to (satL-pick v p) (snd h)) , fst h , snd (to (satL-pick v p) (snd h)))
                               (λ h → fst (snd h) , from (satL-pick v p) (fst h , snd (snd h)))

SAT-pick : {e : Env} {S : List Node} {x : Node} {S' : List Node} → Pick S x S' → SAT e S ↔ SAT e (x ∷ S')
SAT-pick p = mk↔ (λ h → fst h , fst (snd h) , to (satL-pick (fst h) p) (snd (snd h)))
                 (λ h → fst h , fst (snd h) , from (satL-pick (fst h) p) (snd (snd h)))

-- A DERIVATION HAS NO MODEL.
sound : {k : ℕ} {e : Env} {S : List Node} → Der k e S → SAT e S → ⊥
sound {e = e} (ax p a) hS = axNo a (to (SAT-pick {e} p) hS)
  where
  axNo : {x : Node} {S' : List Node} → Ax e x → SAT e (x ∷ S') → ⊥
  axNo (ax-atom {s = s} {n = n} hemp) (v , ok , hx , _) =
    true≢false (trans (sym hemp) (sNonempty-of-mem {inter (e n) s} (v n) (andI (e n (v n)) (s (v n)) (ok n) hx)))
  axNo (ax-top hT) (v , ok , hx , _) = true≢false (trans (sym hx) hT)
  axNo (ax-bot hF) (v , ok , hx , _) = true≢false (trans (sym hx) hF)
  axNo (ax-neg {s = s} {φ = φ} hT hF) (v , ok , hx , _) = not-mem-cls {s = s} (lift1-classical not (evalF v φ)) hT hF hx
  axNo (ax-conj {s = s} {φ = φ} {ψ = ψ} hT hF) (v , ok , hx , _) = not-mem-cls {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF hx
  axNo (ax-disj {s = s} {φ = φ} {ψ = ψ} hT hF) (v , ok , hx , _) = not-mem-cls {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF hx
sound (d-atom {e = e} {S' = S'} {s = s} {n = n} p hne d) hS = sound d (to (SAT-atom {e} {s} {n} {S'}) (to (SAT-pick {e} p) hS))
sound {e = e} (one {S' = S'} p r d) hS = sound d (stepC r (to (SAT-pick {e} p) hS))
  where
  stepC : {x : Node} {ns : List Node} → RuleC x ns → SAT e (x ∷ S') → SAT e (ns ++ S')
  stepC (r-top _) (v , ok , _ , rs) = v , ok , rs
  stepC (r-bot _) (v , ok , _ , rs) = v , ok , rs
  stepC (negDrop _ _) (v , ok , _ , rs) = v , ok , rs
  stepC (negT {s = s} {φ = φ} hT hF) (v , ok , hx , rs) =
    v , ok , from (vF (evalF v φ)) (to (not-T (evalF v φ)) (to (mem-cls-T {s = s} (lift1-classical not (evalF v φ)) hT hF) hx)) , rs
  stepC (negF {s = s} {φ = φ} hT hF) (v , ok , hx , rs) =
    v , ok , from (vP (evalF v φ)) (to (not-F (evalF v φ)) (to (mem-cls-F {s = s} (lift1-classical not (evalF v φ)) hT hF) hx)) , rs
  stepC (conjDrop _ _) (v , ok , _ , rs) = v , ok , rs
  stepC (conjT {s = s} {φ = φ} {ψ = ψ} hT hF) (v , ok , hx , rs) with to (and-T (evalF v φ) (evalF v ψ)) (to (mem-cls-T {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF) hx)
  ... | a , b = v , ok , from (vT (evalF v φ)) a , from (vT (evalF v ψ)) b , rs
  stepC (disjDrop _ _) (v , ok , _ , rs) = v , ok , rs
  stepC (disjF {s = s} {φ = φ} {ψ = ψ} hT hF) (v , ok , hx , rs) with to (or-F (evalF v φ) (evalF v ψ)) (to (mem-cls-F {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF) hx)
  ... | a , b = v , ok , from (vN (evalF v φ)) a , from (vN (evalF v ψ)) b , rs
  stepC (r-imp {s = s} {φ = φ} {ψ = ψ}) (v , ok , hx , rs) = v , ok , subst (λ t → s t ≡ true) (imp-def (evalF v φ) (evalF v ψ)) hx , rs
  stepC (r-xor {s = s} {φ = φ} {ψ = ψ}) (v , ok , hx , rs) = v , ok , subst (λ t → s t ≡ true) (xor-def (evalF v φ) (evalF v ψ)) hx , rs
  stepC (r-xnor {s = s} {φ = φ} {ψ = ψ}) (v , ok , hx , rs) = v , ok , subst (λ t → s t ≡ true) (xnor-def (evalF v φ) (evalF v ψ)) hx , rs
sound {e = e} (two p (conjF {s = s} {φ = φ} {ψ = ψ} hT hF) d₁ d₂) hS with to (SAT-pick {e} p) hS
... | v , ok , hx , rs with to (and-F (evalF v φ) (evalF v ψ)) (to (mem-cls-F {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF) hx)
...   | inl fa = sound d₁ (v , ok , from (vN (evalF v φ)) fa , rs)
...   | inr fb = sound d₂ (v , ok , from (vN (evalF v ψ)) fb , rs)
sound {e = e} (two p (disjT {s = s} {φ = φ} {ψ = ψ} hT hF) d₁ d₂) hS with to (SAT-pick {e} p) hS
... | v , ok , hx , rs with to (or-T (evalF v φ) (evalF v ψ)) (to (mem-cls-T {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF) hx)
...   | inl ta = sound d₁ (v , ok , from (vT (evalF v φ)) ta , rs)
...   | inr tb = sound d₂ (v , ok , from (vT (evalF v ψ)) tb , rs)
sound (pad d) hS = sound d hS

-- Back to the engine, through completeness.
closes-of-der : {k : ℕ} {e : Env} {S : List Node} → Der k e S → ((n : ℕ) → sIsEmpty (e n) ≡ false) → closes (suc (wsize S)) e S ≡ true
closes-of-der {e = e} {S = S} d he = from (closes-iff _ e S ≤-refl he) (sound d)

-- THE PROCEDURE COVERS THE ENGINE: two closed runs with the cut formula in front give derivations k₁, k₂; the procedure
-- produces one of S with at most B0 true k₁ k₂ (basis φ) leaves; and it closes in the engine.
cut-closes-with-bound : (e : Env) (S : List Node) (φ : Fm) → ((n : ℕ) → sIsEmpty (e n) ≡ false) →
  closes (suc (wsize ((SignT , φ) ∷ S))) e ((SignT , φ) ∷ S) ≡ true → closes (suc (wsize ((SignN , φ) ∷ S))) e ((SignN , φ) ∷ S) ≡ true →
  Σ ℕ (λ k₁ → Σ ℕ (λ k₂ → Der k₁ e ((SignT , φ) ∷ S) × Der k₂ e ((SignN , φ) ∷ S) × Der (B0 true k₁ k₂ (basis φ)) e S × (closes (suc (wsize S)) e S ≡ true)))
cut-closes-with-bound e S φ he h1 h2 with der-of-closes (suc (wsize ((SignT , φ) ∷ S))) e _ h1 | der-of-closes (suc (wsize ((SignN , φ) ∷ S))) e _ h2
... | k₁ , d₁ | k₂ , d₂ = k₁ , k₂ , d₁ , d₂ , cut-TN φ d₁ d₂ he , closes-of-der (cut-TN φ d₁ d₂ he) he

------------------------------------------------------------------------
-- The classical cut, T against F: refused on atoms, granted on compounds

-- Replace one occurrence of a node.
data Swap : Node → Node → List Node → List Node → Set where
  sw-here : {x y : Node} {l : List Node} → Swap x y (x ∷ l) (y ∷ l)
  sw-there : {x y z : Node} {l l' : List Node} → Swap x y l l' → Swap x y (z ∷ l) (z ∷ l')

swap-pick : {x y : Node} {S S₂ : List Node} → Swap x y S S₂ → {z : Node} {Sz : List Node} → Pick S z Sz →
  ((z ≡ x) × Pick S₂ y Sz) ⊎ Σ (List Node) (λ S₂' → Pick S₂ z S₂' × Swap x y Sz S₂')
swap-pick sw-here pk-here = inl (refl , pk-here)
swap-pick sw-here (pk-there p) = inr (_ , pk-there p , sw-here)
swap-pick (sw-there sw) pk-here = inr (_ , pk-here , sw)
swap-pick (sw-there sw) (pk-there p) with swap-pick sw p
... | inl (e , q) = inl (e , pk-there q)
... | inr (_ , p' , sw') = inr (_ , pk-there p' , sw-there sw')

swap-append : (ns : List Node) {x y : Node} {l l' : List Node} → Swap x y l l' → Swap x y (ns ++ l) (ns ++ l')
swap-append [] sw = sw
swap-append (_ ∷ ns) sw = sw-there (swap-append ns sw)

-- The two bits a compound reads off its sign.
BitsEq : Sign → Sign → Set
BitsEq s s' = (s T ≡ s' T) × (s F ≡ s' F)

notAtom : Fm → Bool
notAtom (atom _) = false
notAtom top = true
notAtom bot = true
notAtom (neg _) = true
notAtom (conj _ _) = true
notAtom (disj _ _) = true
notAtom (imp _ _) = true
notAtom (xor _ _) = true
notAtom (xnor _ _) = true

ax-swap : {e : Env} {s s' : Sign} {φ : Fm} → notAtom φ ≡ true → BitsEq s s' → Ax e (s , φ) → Ax e (s' , φ)
ax-swap hφ hb (ax-atom _) = ⊥-elim (ft hφ)
ax-swap hφ hb (ax-top h) = ax-top (trans (sym (fst hb)) h)
ax-swap hφ hb (ax-bot h) = ax-bot (trans (sym (snd hb)) h)
ax-swap hφ hb (ax-neg h1 h2) = ax-neg (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2)
ax-swap hφ hb (ax-conj h1 h2) = ax-conj (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2)
ax-swap hφ hb (ax-disj h1 h2) = ax-disj (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2)

-- A one-premise rule survives the swap; the rewrites carry the sign into their premise.
ruleC-swap : {s s' : Sign} {φ : Fm} {ns : List Node} → BitsEq s s' → RuleC (s , φ) ns →
  RuleC (s' , φ) ns ⊎ Σ Fm (λ ρ → (ns ≡ ((s , ρ) ∷ [])) × RuleC (s' , φ) ((s' , ρ) ∷ []) × (notAtom ρ ≡ true))
ruleC-swap hb (r-top h) = inl (r-top (trans (sym (fst hb)) h))
ruleC-swap hb (r-bot h) = inl (r-bot (trans (sym (snd hb)) h))
ruleC-swap hb (negDrop h1 h2) = inl (negDrop (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (negT h1 h2) = inl (negT (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (negF h1 h2) = inl (negF (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (conjDrop h1 h2) = inl (conjDrop (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (conjT h1 h2) = inl (conjT (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (disjDrop h1 h2) = inl (disjDrop (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb (disjF h1 h2) = inl (disjF (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2))
ruleC-swap hb r-imp = inr (_ , refl , r-imp , refl)
ruleC-swap hb r-xor = inr (_ , refl , r-xor , refl)
ruleC-swap hb r-xnor = inr (_ , refl , r-xnor , refl)

rule2-swap : {s s' : Sign} {φ : Fm} {n₁ n₂ : List Node} → BitsEq s s' → Rule2 (s , φ) n₁ n₂ → Rule2 (s' , φ) n₁ n₂
rule2-swap hb (conjF h1 h2) = conjF (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2)
rule2-swap hb (disjT h1 h2) = disjT (trans (sym (fst hb)) h1) (trans (sym (snd hb)) h2)

-- ON A COMPOUND, A SIGN IS ITS TWO BITS: swapping a sign for one with the same bits, on any non-atom node anywhere,
-- keeps the derivation and its size — the greediness theorem seen from the calculus.
der-swap : {k : ℕ} {e : Env} {S : List Node} → Der k e S → {s s' : Sign} {φ : Fm} {S₂ : List Node} →
  notAtom φ ≡ true → BitsEq s s' → Swap (s , φ) (s' , φ) S S₂ → Der k e S₂
der-swap (ax p a) hφ hb sw with swap-pick sw p
... | inl (refl , q) = ax q (ax-swap hφ hb a)
... | inr (_ , p' , _) = ax p' a
der-swap (d-atom p hne d) hφ hb sw with swap-pick sw p
... | inl (refl , _) = ⊥-elim (ft hφ)
... | inr (_ , p' , sw') = d-atom p' hne (der-swap d hφ hb sw')
der-swap (one p r d) hφ hb sw with swap-pick sw p
... | inl (refl , q) with ruleC-swap hb r
...   | inl r' = one q r' d
...   | inr (ρ , refl , r' , hρ) = one q r' (der-swap d hρ hb sw-here)
der-swap (one {ns = ns} p r d) hφ hb sw | inr (_ , p' , sw') = one p' r (der-swap d hφ hb (swap-append ns sw'))
der-swap (two p r d₁ d₂) hφ hb sw with swap-pick sw p
... | inl (refl , q) = two q (rule2-swap hb r) d₁ d₂
der-swap (two {ns₁ = n₁} {ns₂ = n₂} p r d₁ d₂) hφ hb sw | inr (_ , p' , sw') =
  two p' r (der-swap d₁ hφ hb (swap-append n₁ sw')) (der-swap d₂ hφ hb (swap-append n₂ sw'))
der-swap (pad d) hφ hb sw = pad (der-swap d hφ hb sw)

bits-F-N : BitsEq SignF SignN
bits-F-N = refl , refl

-- THE CLASSICAL CUT IS GRANTED ON COMPOUNDS: T against F cuts any non-atom, with the same bound.
tf-cut-compound : {k₁ k₂ : ℕ} {e : Env} {S : List Node} (φ : Fm) → notAtom φ ≡ true →
  Der k₁ e ((SignT , φ) ∷ S) → Der k₂ e ((SignF , φ) ∷ S) → ((n : ℕ) → sIsEmpty (e n) ≡ false) → Der (B0 true k₁ k₂ (basis φ)) e S
tf-cut-compound φ hφ d₁ d₂ he = cut-TN φ d₁ (der-swap d₂ hφ bits-F-N sw-here) he

-- …AND REFUSED ON ATOMS: {N:p, P:p} is open (p = Z satisfies it), yet S, T:p and S, F:p both close.
tf-cut-fails-on-atoms :
  Der 1 e0 ((SignT , atom 0) ∷ (SignN , atom 0) ∷ (SignP , atom 0) ∷ []) ×
  Der 1 e0 ((SignF , atom 0) ∷ (SignN , atom 0) ∷ (SignP , atom 0) ∷ []) ×
  ¬ Ders e0 ((SignN , atom 0) ∷ (SignP , atom 0) ∷ [])
tf-cut-fails-on-atoms =
  d-atom pk-here refl (ax pk-here (ax-atom refl)) ,
  d-atom pk-here refl (ax (pk-there pk-here) (ax-atom refl)) ,
  (λ kd → sound (snd kd) ((λ _ → Z) , (λ _ → refl) , refl , refl , tt))

------------------------------------------------------------------------
-- The bound, computed: three shapes, k₁ = k₂ = 2

-- A chain of ∨: each level multiplies by k₁.
bound-or-chain : B0 true 2 2 (basis (disj (disj (disj (atom 0) (atom 1)) (atom 2)) (atom 3))) ≡ 32
bound-or-chain = refl
-- A chain of ∧: each level multiplies by k₂.
bound-and-chain : B0 true 2 2 (basis (conj (conj (conj (atom 0) (atom 1)) (atom 2)) (atom 3))) ≡ 32
bound-and-chain = refl
-- ¬ costs nothing: it flips the pair.
bound-neg : B0 true 2 3 (basis (neg (neg (atom 0)))) ≡ 6
bound-neg = refl
-- → is its rewrite.
bound-imp : B0 true 2 2 (basis (imp (atom 0) (atom 1))) ≡ 8
bound-imp = refl
