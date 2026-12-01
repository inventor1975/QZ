-- ZTL.ZParamEngine — the search, and the layer it needed. A sign is a function V → Bool, so closure over signed
-- branches is not decidable; here a node carries a TAG (tgT tgF tgP tgN), tagSign translates it, formulas get a
-- Boolean equality with its soundness, and closedB decides closure (closedB-sound: what it calls closed IS closed).
-- The four tags are not four values: P and N do not clash because both admit the mark Z (clash pairs T/F, T/N, F/P).
-- The search applies exactly the rules proved sound with no assumption — the eight propositional steps, γ on T:∀ and
-- F:∃, δ on T:∃, and the promotion of weak signs on compounds (every compound answers T or F); the classical δ₂ on F:∀
-- enters only behind the flag d2, its soundness a HYPOTHESIS (Delta2Step). search-sound: a closed run means no branch
-- of the initial list has a model; entails-of-closed: a closed run on Γ ⊢ φ is a proof of entailment for every total
-- model. Completeness is NOT proved here. Twin of ../ZTL/lean/ZParamEngine.lean (Lean's `deriving DecidableEq` →
-- own eqQ with eqQ-true / eqQ-refl; tags t f p n → tgT tgF tgP tgN, since `t`/`f`/`n` are common variable names).
module ZTL.ZParamEngine where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-+-r; ≤-+-l; suc≰; subst)
open import Prelude.List using (_∈_; here; there; _++_)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)
open import ZTL.TableauCert using (Sign; SignT; SignF; SignN; SignP; vT; vN)
open import ZTL.ZParamSyntax
open import ZTL.ZParamTableau
open import ZTL.ZParamProp
open import ZTL.ZParamClosure

------------------------------------------------------------------------
-- Bool splits

orT : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
orT true b _ = inl refl
orT false b h = inr h

andT : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
andT true b h = refl , h
andT false b ()

orF : (a b : Bool) → a ≡ false → b ≡ false → (a || b) ≡ false
orF false false _ _ = refl

notT : (a : Bool) → ¬ (a ≡ true) → a ≡ false
notT true h = ⊥-elim (h refl)
notT false _ = refl

------------------------------------------------------------------------
-- Tags

data Tag : Set where
  tgT tgF tgP tgN : Tag

tagSign : Tag → Sign
tagSign tgT = SignT
tagSign tgF = SignF
tagSign tgP = SignP
tagSign tgN = SignN

clashTag : Tag → Tag → Bool
clashTag tgT tgT = false
clashTag tgT tgF = true
clashTag tgT tgP = false
clashTag tgT tgN = true
clashTag tgF tgT = true
clashTag tgF tgF = false
clashTag tgF tgP = true
clashTag tgF tgN = false
clashTag tgP tgT = false
clashTag tgP tgF = true
clashTag tgP tgP = false
clashTag tgP tgN = false
clashTag tgN tgT = true
clashTag tgN tgF = false
clashTag tgN tgP = false
clashTag tgN tgN = false

-- A clashing pair of tags is a clashing pair of signs.
clashTag-sound : (a b : Tag) → clashTag a b ≡ true → (v : V) → ¬ ((tagSign a v ≡ true) × (tagSign b v ≡ true))
clashTag-sound tgT tgT () v
clashTag-sound tgT tgF _ T (_ , ())
clashTag-sound tgT tgF _ F (() , _)
clashTag-sound tgT tgF _ Z (() , _)
clashTag-sound tgT tgP () v
clashTag-sound tgT tgN _ T (_ , ())
clashTag-sound tgT tgN _ F (() , _)
clashTag-sound tgT tgN _ Z (() , _)
clashTag-sound tgF tgT _ T (() , _)
clashTag-sound tgF tgT _ F (_ , ())
clashTag-sound tgF tgT _ Z (() , _)
clashTag-sound tgF tgF () v
clashTag-sound tgF tgP _ T (() , _)
clashTag-sound tgF tgP _ F (_ , ())
clashTag-sound tgF tgP _ Z (() , _)
clashTag-sound tgF tgN () v
clashTag-sound tgP tgT () v
clashTag-sound tgP tgF _ T (_ , ())
clashTag-sound tgP tgF _ F (() , _)
clashTag-sound tgP tgF _ Z (_ , ())
clashTag-sound tgP tgP () v
clashTag-sound tgP tgN () v
clashTag-sound tgN tgT _ T (() , _)
clashTag-sound tgN tgT _ F (_ , ())
clashTag-sound tgN tgT _ Z (_ , ())
clashTag-sound tgN tgF () v
clashTag-sound tgN tgP () v
clashTag-sound tgN tgN () v

------------------------------------------------------------------------
-- Boolean equality on the syntax (for Lean's `deriving DecidableEq`)

eqTag : Tag → Tag → Bool
eqTag tgT tgT = true
eqTag tgF tgF = true
eqTag tgP tgP = true
eqTag tgN tgN = true
eqTag tgT tgF = false
eqTag tgT tgP = false
eqTag tgT tgN = false
eqTag tgF tgT = false
eqTag tgF tgP = false
eqTag tgF tgN = false
eqTag tgP tgT = false
eqTag tgP tgF = false
eqTag tgP tgN = false
eqTag tgN tgT = false
eqTag tgN tgF = false
eqTag tgN tgP = false

eqTrm : Trm → Trm → Bool
eqTrm (bvar i) (bvar j) = eqb i j
eqTrm (par i) (par j) = eqb i j
eqTrm (bvar _) (par _) = false
eqTrm (par _) (bvar _) = false

eqTrmL : List Trm → List Trm → Bool
eqTrmL [] [] = true
eqTrmL (x ∷ xs) (y ∷ ys) = eqTrm x y && eqTrmL xs ys
eqTrmL [] (_ ∷ _) = false
eqTrmL (_ ∷ _) [] = false

eqQ : QFm → QFm → Bool
eqQ (atom P ts) (atom Q us) = eqb P Q && eqTrmL ts us
eqQ (neg φ) (neg ψ) = eqQ φ ψ
eqQ (conj φ ψ) (conj φ' ψ') = eqQ φ φ' && eqQ ψ ψ'
eqQ (disj φ ψ) (disj φ' ψ') = eqQ φ φ' && eqQ ψ ψ'
eqQ (imp φ ψ) (imp φ' ψ') = eqQ φ φ' && eqQ ψ ψ'
eqQ (qall φ) (qall ψ) = eqQ φ ψ
eqQ (qex φ) (qex ψ) = eqQ φ ψ
eqQ (atom _ _) (neg _) = false
eqQ (atom _ _) (conj _ _) = false
eqQ (atom _ _) (disj _ _) = false
eqQ (atom _ _) (imp _ _) = false
eqQ (atom _ _) (qall _) = false
eqQ (atom _ _) (qex _) = false
eqQ (neg _) (atom _ _) = false
eqQ (neg _) (conj _ _) = false
eqQ (neg _) (disj _ _) = false
eqQ (neg _) (imp _ _) = false
eqQ (neg _) (qall _) = false
eqQ (neg _) (qex _) = false
eqQ (conj _ _) (atom _ _) = false
eqQ (conj _ _) (neg _) = false
eqQ (conj _ _) (disj _ _) = false
eqQ (conj _ _) (imp _ _) = false
eqQ (conj _ _) (qall _) = false
eqQ (conj _ _) (qex _) = false
eqQ (disj _ _) (atom _ _) = false
eqQ (disj _ _) (neg _) = false
eqQ (disj _ _) (conj _ _) = false
eqQ (disj _ _) (imp _ _) = false
eqQ (disj _ _) (qall _) = false
eqQ (disj _ _) (qex _) = false
eqQ (imp _ _) (atom _ _) = false
eqQ (imp _ _) (neg _) = false
eqQ (imp _ _) (conj _ _) = false
eqQ (imp _ _) (disj _ _) = false
eqQ (imp _ _) (qall _) = false
eqQ (imp _ _) (qex _) = false
eqQ (qall _) (atom _ _) = false
eqQ (qall _) (neg _) = false
eqQ (qall _) (conj _ _) = false
eqQ (qall _) (disj _ _) = false
eqQ (qall _) (imp _ _) = false
eqQ (qall _) (qex _) = false
eqQ (qex _) (atom _ _) = false
eqQ (qex _) (neg _) = false
eqQ (qex _) (conj _ _) = false
eqQ (qex _) (disj _ _) = false
eqQ (qex _) (imp _ _) = false
eqQ (qex _) (qall _) = false

eqTag-true : (a b : Tag) → eqTag a b ≡ true → a ≡ b
eqTag-true tgT tgT _ = refl
eqTag-true tgF tgF _ = refl
eqTag-true tgP tgP _ = refl
eqTag-true tgN tgN _ = refl
eqTag-true tgT tgF ()
eqTag-true tgT tgP ()
eqTag-true tgT tgN ()
eqTag-true tgF tgT ()
eqTag-true tgF tgP ()
eqTag-true tgF tgN ()
eqTag-true tgP tgT ()
eqTag-true tgP tgF ()
eqTag-true tgP tgN ()
eqTag-true tgN tgT ()
eqTag-true tgN tgF ()
eqTag-true tgN tgP ()

eqTag-refl : (a : Tag) → eqTag a a ≡ true
eqTag-refl tgT = refl
eqTag-refl tgF = refl
eqTag-refl tgP = refl
eqTag-refl tgN = refl

eqTrm-true : (x y : Trm) → eqTrm x y ≡ true → x ≡ y
eqTrm-true (bvar i) (bvar j) h = cong bvar (eqb-true i j h)
eqTrm-true (par i) (par j) h = cong par (eqb-true i j h)
eqTrm-true (bvar _) (par _) ()
eqTrm-true (par _) (bvar _) ()

eqTrmL-true : (xs ys : List Trm) → eqTrmL xs ys ≡ true → xs ≡ ys
eqTrmL-true [] [] _ = refl
eqTrmL-true (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (eqTrm-true x y (fst (andT _ _ h))) (eqTrmL-true xs ys (snd (andT (eqTrm x y) _ h)))
eqTrmL-true [] (_ ∷ _) ()
eqTrmL-true (_ ∷ _) [] ()

eqQ-true : (φ ψ : QFm) → eqQ φ ψ ≡ true → φ ≡ ψ
eqQ-true (atom P ts) (atom Q us) h = cong₂ atom (eqb-true P Q (fst (andT _ _ h))) (eqTrmL-true ts us (snd (andT (eqb P Q) _ h)))
eqQ-true (neg φ) (neg ψ) h = cong neg (eqQ-true φ ψ h)
eqQ-true (conj φ ψ) (conj φ' ψ') h = cong₂ conj (eqQ-true φ φ' (fst (andT _ _ h))) (eqQ-true ψ ψ' (snd (andT (eqQ φ φ') _ h)))
eqQ-true (disj φ ψ) (disj φ' ψ') h = cong₂ disj (eqQ-true φ φ' (fst (andT _ _ h))) (eqQ-true ψ ψ' (snd (andT (eqQ φ φ') _ h)))
eqQ-true (imp φ ψ) (imp φ' ψ') h = cong₂ imp (eqQ-true φ φ' (fst (andT _ _ h))) (eqQ-true ψ ψ' (snd (andT (eqQ φ φ') _ h)))
eqQ-true (qall φ) (qall ψ) h = cong qall (eqQ-true φ ψ h)
eqQ-true (qex φ) (qex ψ) h = cong qex (eqQ-true φ ψ h)
eqQ-true (atom _ _) (neg _) ()
eqQ-true (atom _ _) (conj _ _) ()
eqQ-true (atom _ _) (disj _ _) ()
eqQ-true (atom _ _) (imp _ _) ()
eqQ-true (atom _ _) (qall _) ()
eqQ-true (atom _ _) (qex _) ()
eqQ-true (neg _) (atom _ _) ()
eqQ-true (neg _) (conj _ _) ()
eqQ-true (neg _) (disj _ _) ()
eqQ-true (neg _) (imp _ _) ()
eqQ-true (neg _) (qall _) ()
eqQ-true (neg _) (qex _) ()
eqQ-true (conj _ _) (atom _ _) ()
eqQ-true (conj _ _) (neg _) ()
eqQ-true (conj _ _) (disj _ _) ()
eqQ-true (conj _ _) (imp _ _) ()
eqQ-true (conj _ _) (qall _) ()
eqQ-true (conj _ _) (qex _) ()
eqQ-true (disj _ _) (atom _ _) ()
eqQ-true (disj _ _) (neg _) ()
eqQ-true (disj _ _) (conj _ _) ()
eqQ-true (disj _ _) (imp _ _) ()
eqQ-true (disj _ _) (qall _) ()
eqQ-true (disj _ _) (qex _) ()
eqQ-true (imp _ _) (atom _ _) ()
eqQ-true (imp _ _) (neg _) ()
eqQ-true (imp _ _) (conj _ _) ()
eqQ-true (imp _ _) (disj _ _) ()
eqQ-true (imp _ _) (qall _) ()
eqQ-true (imp _ _) (qex _) ()
eqQ-true (qall _) (atom _ _) ()
eqQ-true (qall _) (neg _) ()
eqQ-true (qall _) (conj _ _) ()
eqQ-true (qall _) (disj _ _) ()
eqQ-true (qall _) (imp _ _) ()
eqQ-true (qall _) (qex _) ()
eqQ-true (qex _) (atom _ _) ()
eqQ-true (qex _) (neg _) ()
eqQ-true (qex _) (conj _ _) ()
eqQ-true (qex _) (disj _ _) ()
eqQ-true (qex _) (imp _ _) ()
eqQ-true (qex _) (qall _) ()

and-refl : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
and-refl refl refl = refl

eqTrm-refl : (x : Trm) → eqTrm x x ≡ true
eqTrm-refl (bvar i) = eqb-refl i
eqTrm-refl (par i) = eqb-refl i

eqTrmL-refl : (xs : List Trm) → eqTrmL xs xs ≡ true
eqTrmL-refl [] = refl
eqTrmL-refl (x ∷ xs) = and-refl (eqTrm-refl x) (eqTrmL-refl xs)

eqQ-refl : (φ : QFm) → eqQ φ φ ≡ true
eqQ-refl (atom P ts) = and-refl (eqb-refl P) (eqTrmL-refl ts)
eqQ-refl (neg φ) = eqQ-refl φ
eqQ-refl (conj φ ψ) = and-refl (eqQ-refl φ) (eqQ-refl ψ)
eqQ-refl (disj φ ψ) = and-refl (eqQ-refl φ) (eqQ-refl ψ)
eqQ-refl (imp φ ψ) = and-refl (eqQ-refl φ) (eqQ-refl ψ)
eqQ-refl (qall φ) = eqQ-refl φ
eqQ-refl (qex φ) = eqQ-refl φ

TNode : Set
TNode = Tag × QFm

TBranch : Set
TBranch = List TNode

eqN : TNode → TNode → Bool
eqN (a , φ) (b , ψ) = eqTag a b && eqQ φ ψ

eqN-true : (x y : TNode) → eqN x y ≡ true → x ≡ y
eqN-true (a , φ) (b , ψ) h = cong₂ _,_ (eqTag-true a b (fst (andT _ _ h))) (eqQ-true φ ψ (snd (andT (eqTag a b) _ h)))

eqN-refl : (x : TNode) → eqN x x ≡ true
eqN-refl (a , φ) = and-refl (eqTag-refl a) (eqQ-refl φ)

toNode : TNode → QNode
toNode nd = tagSign (fst nd) , snd nd

toBranch : TBranch → Branch
toBranch [] = []
toBranch (nd ∷ r) = toNode nd ∷ toBranch r

mem-toBranch : {nd : TNode} {b : TBranch} → nd ∈ b → toNode nd ∈ toBranch b
mem-toBranch here = here
mem-toBranch (there h) = there (mem-toBranch h)

mem-toBranch-inv : {b : TBranch} {x : QNode} → x ∈ toBranch b → Σ TNode (λ nd → (nd ∈ b) × (x ≡ toNode nd))
mem-toBranch-inv {[]} ()
mem-toBranch-inv {nd ∷ r} here = nd , here , refl
mem-toBranch-inv {nd ∷ r} (there h) with mem-toBranch-inv {r} h
... | y , hy , he = y , there hy , he

memB : TNode → TBranch → Bool
memB nd [] = false
memB nd (x ∷ r) = eqN nd x || memB nd r

------------------------------------------------------------------------
-- Decidable closure

clashesWith : TNode → TBranch → Bool
clashesWith nd [] = false
clashesWith nd (x ∷ r) = (clashTag (fst nd) (fst x) && eqQ (snd nd) (snd x)) || clashesWith nd r

closedB : TBranch → Bool
closedB [] = false
closedB (nd ∷ r) = clashesWith nd r || closedB r

clashesWith-sound : (nd : TNode) (r : TBranch) → clashesWith nd r ≡ true →
  Σ TNode (λ x → (x ∈ r) × (clashTag (fst nd) (fst x) ≡ true) × (snd nd ≡ snd x))
clashesWith-sound nd [] ()
clashesWith-sound nd (x ∷ r) h with orT (clashTag (fst nd) (fst x) && eqQ (snd nd) (snd x)) (clashesWith nd r) h
... | inl h1 = x , here , fst (andT _ _ h1) , eqQ-true (snd nd) (snd x) (snd (andT (clashTag (fst nd) (fst x)) _ h1))
... | inr h2 with clashesWith-sound nd r h2
...   | y , hy , hc , he = y , there hy , hc , he

-- WHAT closedB CALLS CLOSED IS CLOSED — and so, by closed-unsat, has no model.
closedB-sound : (b : TBranch) → closedB b ≡ true → Closed (toBranch b)
closedB-sound [] ()
closedB-sound (nd ∷ r) h with orT (clashesWith nd r) (closedB r) h
... | inl h1 with clashesWith-sound nd r h1
...   | x , hx , hc , he = tagSign (fst nd) , tagSign (fst x) , snd nd , here ,
          subst (λ ψ → (tagSign (fst x) , ψ) ∈ toBranch (nd ∷ r)) (sym he) (there (mem-toBranch hx)) , clashTag-sound _ _ hc
closedB-sound (nd ∷ r) h | inr h2 with closedB-sound r h2
... | s , t , φ , hs , ht , hc = s , t , φ , there hs , there ht , hc

------------------------------------------------------------------------
-- The fresh parameter — a sum, so that it is provably fresh

parBoundT : Trm → ℕ
parBoundT (bvar _) = 0
parBoundT (par p) = suc p

parBoundL : List Trm → ℕ
parBoundL [] = 0
parBoundL (t ∷ r) = parBoundT t + parBoundL r

parBound : QFm → ℕ
parBound (atom _ ts) = parBoundL ts
parBound (neg φ) = parBound φ
parBound (conj φ ψ) = parBound φ + parBound ψ
parBound (disj φ ψ) = parBound φ + parBound ψ
parBound (imp φ ψ) = parBound φ + parBound ψ
parBound (qall φ) = parBound φ
parBound (qex φ) = parBound φ

parBoundB : TBranch → ℕ
parBoundB [] = 0
parBoundB (nd ∷ r) = parBound (snd nd) + parBoundB r

le-of-add-le-left : {a b c : ℕ} → a + b ≤ c → a ≤ c
le-of-add-le-left {a} {b} h = ≤-trans (≤-+-r a b) h
le-of-add-le-right : {a b c : ℕ} → a + b ≤ c → b ≤ c
le-of-add-le-right {a} {b} h = ≤-trans (≤-+-l a b) h

occursT-bound : (c : ℕ) (t : Trm) → parBoundT t ≤ c → occursT c t ≡ false
occursT-bound c (bvar _) _ = refl
occursT-bound c (par p) h = notT (eqb p c) (λ hb → suc≰ (subst (λ m → suc m ≤ c) (eqb-true p c hb) h))

occursL-bound : (c : ℕ) (ts : List Trm) → parBoundL ts ≤ c → occursL c ts ≡ false
occursL-bound c [] _ = refl
occursL-bound c (t ∷ r) h = orF _ _ (occursT-bound c t (le-of-add-le-left h)) (occursL-bound c r (le-of-add-le-right {parBoundT t} h))

occurs-bound : (c : ℕ) (φ : QFm) → parBound φ ≤ c → occurs c φ ≡ false
occurs-bound c (atom _ ts) h = occursL-bound c ts h
occurs-bound c (neg φ) h = occurs-bound c φ h
occurs-bound c (conj φ ψ) h = orF _ _ (occurs-bound c φ (le-of-add-le-left h)) (occurs-bound c ψ (le-of-add-le-right {parBound φ} h))
occurs-bound c (disj φ ψ) h = orF _ _ (occurs-bound c φ (le-of-add-le-left h)) (occurs-bound c ψ (le-of-add-le-right {parBound φ} h))
occurs-bound c (imp φ ψ) h = orF _ _ (occurs-bound c φ (le-of-add-le-left h)) (occurs-bound c ψ (le-of-add-le-right {parBound φ} h))
occurs-bound c (qall φ) h = occurs-bound c φ h
occurs-bound c (qex φ) h = occurs-bound c φ h

parBound-mem : {b : TBranch} {nd : TNode} → nd ∈ b → parBound (snd nd) ≤ parBoundB b
parBound-mem {x ∷ r} here = ≤-+-r (parBound (snd x)) (parBoundB r)
parBound-mem {x ∷ r} (there h) = ≤-trans (parBound-mem h) (≤-+-l (parBound (snd x)) (parBoundB r))

-- The fresh parameter of a branch: one past every index that occurs on it.
fresh : TBranch → ℕ
fresh b = parBoundB b

fresh-not-occurs : {b : TBranch} {nd : TNode} → nd ∈ b → occurs (fresh b) (snd nd) ≡ false
fresh-not-occurs {b} {nd} h = occurs-bound (fresh b) (snd nd) (parBound-mem h)

-- THE FRESH PARAMETER IS FRESH — a theorem about the branch, not a side condition.
freshFor-fresh : (b : TBranch) → freshFor (fresh b) (toBranch b)
freshFor-fresh b x hx with mem-toBranch-inv {b} hx
... | nd , hnd , refl = fresh-not-occurs hnd

freshFor-cons : {c : ℕ} {x : QNode} {b : Branch} → x ∈ b → freshFor c b → freshFor c (x ∷ b)
freshFor-cons hx h _ here = h _ hx
freshFor-cons hx h y (there hy) = h y hy

------------------------------------------------------------------------
-- Expansion: one node, the successors its rule produces

-- The parameters on the branch — γ's candidates (with them γ SATURATES).
parsT : Trm → List ℕ
parsT (bvar _) = []
parsT (par p) = p ∷ []

parsL : List Trm → List ℕ
parsL [] = []
parsL (t ∷ r) = parsT t ++ parsL r

pars : QFm → List ℕ
pars (atom _ ts) = parsL ts
pars (neg φ) = pars φ
pars (conj φ ψ) = pars φ ++ pars ψ
pars (disj φ ψ) = pars φ ++ pars ψ
pars (imp φ ψ) = pars φ ++ pars ψ
pars (qall φ) = pars φ
pars (qex φ) = pars φ

parsB : TBranch → List ℕ
parsB [] = []
parsB (nd ∷ r) = pars (snd nd) ++ parsB r

-- Parameter 0 when the branch mentions none.
cand : List ℕ → List ℕ
cand [] = 0 ∷ []
cand (c ∷ cs) = c ∷ cs

candidates : TBranch → List ℕ
candidates b = cand (parsB b)

anyNew : List TNode → TBranch → Bool
anyNew [] _ = false
anyNew (x ∷ r) b = not (memB x b) || anyNew r b

mapM : {A B : Set} → (A → B) → Maybe A → Maybe B
mapM f nothing = nothing
mapM f (just x) = just (f x)

-- A non-branching step: the new nodes on top, provided at least one is not there already.
one : List TNode → TBranch → Maybe (List TBranch)
one ns b = if anyNew ns b then just ((ns ++ b) ∷ []) else nothing

-- A branching step: two successors, provided NEITHER node is on the branch.
two : TNode → TNode → TBranch → Maybe (List TBranch)
two n1 n2 b = if (not (memB n1 b) && not (memB n2 b)) then just ((n1 ∷ b) ∷ (n2 ∷ b) ∷ []) else nothing

-- The first candidate whose instance is not yet on the branch.
firstNew : Tag → QFm → List ℕ → TBranch → Maybe ℕ
firstNew tg φ [] _ = nothing
firstNew tg φ (c ∷ cs) b = if memB (tg , inst c 0 φ) b then firstNew tg φ cs b else just c

anyInstance : Tag → QFm → List ℕ → TBranch → Bool
anyInstance tg φ [] _ = false
anyInstance tg φ (c ∷ cs) b = memB (tg , inst c 0 φ) b || anyInstance tg φ cs b

-- δ on T:∃ — a FRESH parameter, ONCE.
deltaT : QFm → TBranch → Maybe (List TBranch)
deltaT φ b = if anyInstance tgT φ (candidates b) b then nothing else one ((tgT , inst (fresh b) 0 φ) ∷ []) b

-- γ on T:∀ — the first parameter in play whose instance is new.
gammaT : QFm → TBranch → Maybe (List TBranch)
gammaT φ b = mapM (λ c → ((tgT , inst c 0 φ) ∷ b) ∷ []) (firstNew tgT φ (candidates b) b)

-- γ on F:∃ — the weak sign N on the instance.
gammaF : QFm → TBranch → Maybe (List TBranch)
gammaF φ b = mapM (λ c → ((tgN , inst c 0 φ) ∷ b) ∷ []) (firstNew tgN φ (candidates b) b)

-- δ₂ on F:∀ — the classical rule, behind the flag.
delta2 : QFm → TBranch → Maybe (List TBranch)
delta2 φ b = if anyInstance tgN φ (candidates b) b then nothing else one ((tgN , inst (fresh b) 0 φ) ∷ []) b

expandT : QFm → TBranch → Maybe (List TBranch)
expandT (atom _ _) _ = nothing
expandT (neg φ) b = one ((tgF , φ) ∷ []) b
expandT (conj φ ψ) b = one ((tgT , φ) ∷ (tgT , ψ) ∷ []) b
expandT (disj φ ψ) b = two (tgT , φ) (tgT , ψ) b
expandT (imp φ ψ) b = two (tgF , φ) (tgT , ψ) b
expandT (qall φ) b = gammaT φ b
expandT (qex φ) b = deltaT φ b

expandF : Bool → QFm → TBranch → Maybe (List TBranch)
expandF d2 (atom _ _) _ = nothing
expandF d2 (neg φ) b = one ((tgP , φ) ∷ []) b
expandF d2 (conj φ ψ) b = two (tgN , φ) (tgN , ψ) b
expandF d2 (disj φ ψ) b = one ((tgN , φ) ∷ (tgN , ψ) ∷ []) b
expandF d2 (imp φ ψ) b = one ((tgP , φ) ∷ (tgN , ψ) ∷ []) b
expandF d2 (qall φ) b = if d2 then delta2 φ b else nothing
expandF d2 (qex φ) b = gammaF φ b

-- Weak signs on a COMPOUND are promoted (every compound answers T or F); on an ATOM the weak sign stays.
expandN : QFm → TBranch → Maybe (List TBranch)
expandN (atom _ _) _ = nothing
expandN φ@(neg _) b = one ((tgF , φ) ∷ []) b
expandN φ@(conj _ _) b = one ((tgF , φ) ∷ []) b
expandN φ@(disj _ _) b = one ((tgF , φ) ∷ []) b
expandN φ@(imp _ _) b = one ((tgF , φ) ∷ []) b
expandN φ@(qall _) b = one ((tgF , φ) ∷ []) b
expandN φ@(qex _) b = one ((tgF , φ) ∷ []) b

expandP : QFm → TBranch → Maybe (List TBranch)
expandP (atom _ _) _ = nothing
expandP φ@(neg _) b = one ((tgT , φ) ∷ []) b
expandP φ@(conj _ _) b = one ((tgT , φ) ∷ []) b
expandP φ@(disj _ _) b = one ((tgT , φ) ∷ []) b
expandP φ@(imp _ _) b = one ((tgT , φ) ∷ []) b
expandP φ@(qall _) b = one ((tgT , φ) ∷ []) b
expandP φ@(qex _) b = one ((tgT , φ) ∷ []) b

expand : Bool → TNode → TBranch → Maybe (List TBranch)
expand d2 (tgT , φ) b = expandT φ b
expand d2 (tgF , φ) b = expandF d2 φ b
expand d2 (tgP , φ) b = expandP φ b
expand d2 (tgN , φ) b = expandN φ b

------------------------------------------------------------------------
-- The greedy register answers on every compound

isAtom : QFm → Bool
isAtom (atom _ _) = true
isAtom (neg _) = false
isAtom (conj _ _) = false
isAtom (disj _ _) = false
isAtom (imp _ _) = false
isAtom (qall _) = false
isAtom (qex _) = false

classical-of : {x v : V} → x ≡ v → (x ≡ T) ⊎ (x ≡ F) → (v ≡ T) ⊎ (v ≡ F)
classical-of refl h = h

-- THE MARK LIVES ONLY ON ATOMS: every compound formula takes T or F.
compound-two-valued : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (η : List α) (φ : QFm) (v : V) →
  isAtom φ ≡ false → Holds I ρ d η φ v → (v ≡ T) ⊎ (v ≡ F)
compound-two-valued I ρ d η (atom _ _) v () _
compound-two-valued I ρ d η (neg _) v _ (u , _ , he) = classical-of he (lift1-classical not u)
compound-two-valued I ρ d η (conj _ _) v _ (u , w , _ , _ , he) = classical-of he (lift2-classical _&&_ u w)
compound-two-valued I ρ d η (disj _ _) v _ (u , w , _ , _ , he) = classical-of he (lift2-classical _||_ u w)
compound-two-valued I ρ d η (imp _ _) v _ (u , w , _ , _ , he) = classical-of he (lift2-classical (λ a b → not a || b) u w)
compound-two-valued I ρ d η (qall _) v _ hv = snd hv
compound-two-valued I ρ d η (qex _) v _ hv = snd hv

atS : (s : Sign) {x y : V} → x ≡ y → s y ≡ true → s x ≡ true
atS s refl h = h

-- N on a compound is F on it; P on a compound is T on it.
promote-N : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) → isAtom φ ≡ false →
  satBranch I ρ d b → (SignN , φ) ∈ b → satBranch I ρ d ((SignF , φ) ∷ b)
promote-N I ρ d b φ hat hb hmem with hb _ hmem
... | v , hv , hs with compound-two-valued I ρ d [] φ v hat hv
...   | inl hT = ⊥-elim (true≢false (trans (sym hs) (cong SignN hT)))
...   | inr hF = ext1 (v , hv , atS SignF hF refl) hb

promote-P : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) → isAtom φ ≡ false →
  satBranch I ρ d b → (SignP , φ) ∈ b → satBranch I ρ d ((SignT , φ) ∷ b)
promote-P I ρ d b φ hat hb hmem with hb _ hmem
... | v , hv , hs with compound-two-valued I ρ d [] φ v hat hv
...   | inl hT = ext1 (v , hv , atS SignT hT refl) hb
...   | inr hF = ⊥-elim (true≢false (trans (sym hs) (cong SignP hF)))

------------------------------------------------------------------------
-- What each builder returns when it fires

ifJust : {A : Set} (c : Bool) {x y : A} → (if c then just x else nothing) ≡ just y → y ≡ x
ifJust true refl = refl
ifJust false ()

ifNothing : {A : Set} (c : Bool) {m : Maybe A} {y : A} → (if c then nothing else m) ≡ just y → m ≡ just y
ifNothing true ()
ifNothing false h = h

mapM-just : {A B : Set} (f : A → B) (m : Maybe A) {y : B} → mapM f m ≡ just y → Σ A (λ x → y ≡ f x)
mapM-just f nothing ()
mapM-just f (just x) refl = x , refl

one-sound : {ns : List TNode} {b : TBranch} {succs : List TBranch} → one ns b ≡ just succs → succs ≡ ((ns ++ b) ∷ [])
one-sound {ns} {b} h = ifJust (anyNew ns b) h

two-sound : {n1 n2 : TNode} {b : TBranch} {succs : List TBranch} → two n1 n2 b ≡ just succs → succs ≡ ((n1 ∷ b) ∷ (n2 ∷ b) ∷ [])
two-sound {n1} {n2} {b} h = ifJust (not (memB n1 b) && not (memB n2 b)) h

deltaT-sound : {φ : QFm} {b : TBranch} {succs : List TBranch} → deltaT φ b ≡ just succs → succs ≡ (((tgT , inst (fresh b) 0 φ) ∷ b) ∷ [])
deltaT-sound {φ} {b} h = one-sound {(tgT , inst (fresh b) 0 φ) ∷ []} {b} (ifNothing (anyInstance tgT φ (candidates b) b) h)

gammaT-sound : {φ : QFm} {b : TBranch} {succs : List TBranch} → gammaT φ b ≡ just succs → Σ ℕ (λ c → succs ≡ (((tgT , inst c 0 φ) ∷ b) ∷ []))
gammaT-sound {φ} {b} h = mapM-just _ (firstNew tgT φ (candidates b) b) h

gammaF-sound : {φ : QFm} {b : TBranch} {succs : List TBranch} → gammaF φ b ≡ just succs → Σ ℕ (λ c → succs ≡ (((tgN , inst c 0 φ) ∷ b) ∷ []))
gammaF-sound {φ} {b} h = mapM-just _ (firstNew tgN φ (candidates b) b) h

delta2-sound : {φ : QFm} {b : TBranch} {succs : List TBranch} → delta2 φ b ≡ just succs → succs ≡ (((tgN , inst (fresh b) 0 φ) ∷ b) ∷ [])
delta2-sound {φ} {b} h = one-sound {(tgN , inst (fresh b) 0 φ) ∷ []} {b} (ifNothing (anyInstance tgN φ (candidates b) b) h)

-- THE ONE CLASSICAL STEP, AS A HYPOTHESIS: δ₂ preserves satisfiability.
Delta2Step : {α : Set} → (ℕ → List α → V) → α → Set
Delta2Step {α} I d = ((ρ : ℕ → α) → Total I ρ d) → (ρ : ℕ → α) (b : Branch) (φ : QFm) (c : ℕ) →
  satBranch I ρ d b → (SignF , qall φ) ∈ b → freshFor c ((SignF , qall φ) ∷ b) →
  Σ α (λ a → satBranch I (upd ρ c a) d ((SignN , inst c 0 φ) ∷ b))

-- Some successor has a model.
Res : {α : Set} → (ℕ → List α → V) → α → List TBranch → Set
Res {α} I d succs = Σ TBranch (λ s → (s ∈ succs) × Σ (ℕ → α) (λ ρ' → satBranch I ρ' d (toBranch s)))

-- EVERY EXPANSION IS A SOUND STEP.
expand-sound : {α : Set} (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) →
  (d2 : Bool) → (d2 ≡ true → Delta2Step I d) → (ρ : ℕ → α) (nd : TNode) (b : TBranch) (succs : List TBranch) →
  nd ∈ b → expand d2 nd b ≡ just succs → satBranch I ρ d (toBranch b) → Res I d succs
expand-sound I d htot d2 hδ₂ ρ (tgT , atom _ _) b succs hm () hb
expand-sound I d htot d2 hδ₂ ρ (tgT , neg φ) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , step-not-T I ρ d (toBranch b) φ hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgT , conj φ ψ) b succs hm h hb with one-sound {(tgT , φ) ∷ (tgT , ψ) ∷ []} {b} h
... | refl = _ , here , ρ , step-and-T I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgT , disj φ ψ) b succs hm h hb with two-sound {tgT , φ} {tgT , ψ} {b} h
... | refl with step-or-T I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
...   | inl h1 = _ , here , ρ , h1
...   | inr h2 = _ , there here , ρ , h2
expand-sound I d htot d2 hδ₂ ρ (tgT , imp φ ψ) b succs hm h hb with two-sound {tgF , φ} {tgT , ψ} {b} h
... | refl with step-imp-T I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
...   | inl h1 = _ , here , ρ , h1
...   | inr h2 = _ , there here , ρ , h2
expand-sound I d htot d2 hδ₂ ρ (tgT , qall φ) b succs hm h hb with gammaT-sound {φ} {b} h
... | c , refl = _ , here , ρ , gamma-all-step I ρ d (toBranch b) φ c hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgT , qex φ) b succs hm h hb with deltaT-sound {φ} {b} h
... | refl with delta-ex-step I ρ d (toBranch b) φ (fresh b) hb (mem-toBranch hm) (freshFor-cons (mem-toBranch hm) (freshFor-fresh b))
...   | a , ha = _ , here , upd ρ (fresh b) a , ha
expand-sound I d htot d2 hδ₂ ρ (tgF , atom _ _) b succs hm () hb
expand-sound I d htot d2 hδ₂ ρ (tgF , neg φ) b succs hm h hb with one-sound {(tgP , φ) ∷ []} {b} h
... | refl = _ , here , ρ , step-not-F I ρ d (toBranch b) φ hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgF , conj φ ψ) b succs hm h hb with two-sound {tgN , φ} {tgN , ψ} {b} h
... | refl with step-and-F I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
...   | inl h1 = _ , here , ρ , h1
...   | inr h2 = _ , there here , ρ , h2
expand-sound I d htot d2 hδ₂ ρ (tgF , disj φ ψ) b succs hm h hb with one-sound {(tgN , φ) ∷ (tgN , ψ) ∷ []} {b} h
... | refl = _ , here , ρ , step-or-F I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgF , imp φ ψ) b succs hm h hb with one-sound {(tgP , φ) ∷ (tgN , ψ) ∷ []} {b} h
... | refl = _ , here , ρ , step-imp-F I ρ d (toBranch b) φ ψ hb (mem-toBranch hm)
expand-sound {α} I d htot d2 hδ₂ ρ (tgF , qall φ) b succs hm h hb = allF d2 hδ₂ h
  where
  allF : (d2' : Bool) → (d2' ≡ true → Delta2Step I d) → (if d2' then delta2 φ b else nothing) ≡ just succs → Res I d succs
  allF false _ ()
  allF true hδ h' with delta2-sound {φ} {b} h'
  ... | refl with hδ refl htot ρ (toBranch b) φ (fresh b) hb (mem-toBranch hm) (freshFor-cons (mem-toBranch hm) (freshFor-fresh b))
  ...   | a , ha = _ , here , upd ρ (fresh b) a , ha
expand-sound I d htot d2 hδ₂ ρ (tgF , qex φ) b succs hm h hb with gammaF-sound {φ} {b} h
... | c , refl = _ , here , ρ , gamma-ex-step I ρ d (htot ρ) (toBranch b) φ c hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , atom _ _) b succs hm () hb
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(neg _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(conj _ _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(disj _ _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(imp _ _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(qall _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgP , φ@(qex _)) b succs hm h hb with one-sound {(tgT , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-P I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , atom _ _) b succs hm () hb
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(neg _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(conj _ _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(disj _ _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(imp _ _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(qall _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)
expand-sound I d htot d2 hδ₂ ρ (tgN , φ@(qex _)) b succs hm h hb with one-sound {(tgF , φ) ∷ []} {b} h
... | refl = _ , here , ρ , promote-N I ρ d (toBranch b) φ refl hb (mem-toBranch hm)

------------------------------------------------------------------------
-- Picking a node, and the search

orElse : {A : Set} → Maybe A → Maybe A → Maybe A
orElse (just x) _ = just x
orElse nothing m = m

-- The first node of scan whose rule fires on the branch b.
pick : Bool → TBranch → TBranch → Maybe (List TBranch)
pick d2 [] _ = nothing
pick d2 (nd ∷ r) b = orElse (expand d2 nd b) (pick d2 r b)

pick-sound : {α : Set} (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) → (d2 : Bool) → (d2 ≡ true → Delta2Step I d) →
  (ρ : ℕ → α) (scan b : TBranch) (succs : List TBranch) → ((nd : TNode) → nd ∈ scan → nd ∈ b) → pick d2 scan b ≡ just succs →
  satBranch I ρ d (toBranch b) → Res I d succs
pick-sound I d htot d2 hδ₂ ρ [] b succs hsub () hb
pick-sound I d htot d2 hδ₂ ρ (nd ∷ r) b succs hsub h hb with expand d2 nd b in hexp
... | just s with h
...   | refl = expand-sound I d htot d2 hδ₂ ρ nd b s (hsub nd here) hexp hb
pick-sound I d htot d2 hδ₂ ρ (nd ∷ r) b succs hsub h hb | nothing = pick-sound I d htot d2 hδ₂ ρ r b succs (λ x hx → hsub x (there hx)) h hb

data Verdict : Set where
  closed stuck noFuel : Verdict

-- The branch reversed.
revAcc : TBranch → TBranch → TBranch
revAcc [] acc = acc
revAcc (x ∷ r) acc = revAcc r (x ∷ acc)

revB : TBranch → TBranch
revB b = revAcc b []

mem-revAcc : (b acc : TBranch) (nd : TNode) → nd ∈ revAcc b acc → (nd ∈ b) ⊎ (nd ∈ acc)
mem-revAcc [] acc nd h = inr h
mem-revAcc (x ∷ r) acc nd h with mem-revAcc r (x ∷ acc) nd h
... | inl hr = inl (there hr)
... | inr here = inl here
... | inr (there ha) = inr ha

mem-revB : {b : TBranch} {nd : TNode} → nd ∈ revB b → nd ∈ b
mem-revB {b} {nd} h with mem-revAcc b [] nd h
... | inl hb = hb
... | inr ()

mem-revAcc-of-acc : (b acc : TBranch) (nd : TNode) → nd ∈ acc → nd ∈ revAcc b acc
mem-revAcc-of-acc [] acc nd h = h
mem-revAcc-of-acc (x ∷ r) acc nd h = mem-revAcc-of-acc r (x ∷ acc) nd (there h)

mem-revAcc-of-mem : (b acc : TBranch) (nd : TNode) → nd ∈ b → nd ∈ revAcc b acc
mem-revAcc-of-mem (x ∷ r) acc .x here = mem-revAcc-of-acc r (x ∷ acc) x here
mem-revAcc-of-mem (x ∷ r) acc nd (there h) = mem-revAcc-of-mem r (x ∷ acc) nd h

mem-revB-of-mem : {b : TBranch} {nd : TNode} → nd ∈ b → nd ∈ revB b
mem-revB-of-mem {b} {nd} h = mem-revAcc-of-mem b [] nd h

-- The search over a worklist of branches; the branch is scanned from its TAIL (oldest first).
search : Bool → ℕ → List TBranch → Verdict
search d2 zero [] = closed
search d2 (suc _) [] = closed
search d2 zero (_ ∷ _) = noFuel
search d2 (suc f) (b ∷ rest) with closedB b
... | true = search d2 f rest
... | false with pick d2 (revB b) b
...   | just succs = search d2 f (succs ++ rest)
...   | nothing = stuck

mem-append-left : {x : TBranch} {l r : List TBranch} → x ∈ l → x ∈ (l ++ r)
mem-append-left here = here
mem-append-left (there h) = there (mem-append-left h)

mem-append-right : {x : TBranch} (l : List TBranch) {r : List TBranch} → x ∈ r → x ∈ (l ++ r)
mem-append-right [] h = h
mem-append-right (y ∷ l) h = there (mem-append-right l h)

-- SOUNDNESS OF THE SEARCH: a run that closes every branch shows that no branch on the initial list has a model.
search-sound : {α : Set} (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) → (d2 : Bool) → (d2 ≡ true → Delta2Step I d) →
  (fuel : ℕ) (bs : List TBranch) → search d2 fuel bs ≡ closed → (b : TBranch) → b ∈ bs → (ρ : ℕ → α) → ¬ satBranch I ρ d (toBranch b)
search-sound I d htot d2 hδ₂ zero [] h b () ρ hsat
search-sound I d htot d2 hδ₂ (suc _) [] h b () ρ hsat
search-sound I d htot d2 hδ₂ zero (_ ∷ _) () b hb ρ hsat
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) h b hb ρ hsat with closedB b0 in hc
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) h .b0 here ρ hsat | true = closed-unsat I ρ d (toBranch b0) (closedB-sound b0 hc) hsat
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) h b (there hb') ρ hsat | true = search-sound I d htot d2 hδ₂ f rest h b hb' ρ hsat
... | false with pick d2 (revB b0) b0 in hp
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) h .b0 here ρ hsat | false | just succs
  with pick-sound I d htot d2 hδ₂ ρ (revB b0) b0 succs (λ _ hx → mem-revB hx) hp hsat
... | s , hs , ρ' , hs' = search-sound I d htot d2 hδ₂ f (succs ++ rest) h s (mem-append-left hs) ρ' hs'
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) h b (there hb') ρ hsat | false | just succs =
  search-sound I d htot d2 hδ₂ f (succs ++ rest) h b (mem-append-right succs hb') ρ hsat
search-sound I d htot d2 hδ₂ (suc f) (b0 ∷ rest) () b hb ρ hsat | false | nothing

------------------------------------------------------------------------
-- End to end: a closed run is a proof of entailment

tagAll : List QFm → TBranch
tagAll [] = []
tagAll (γ ∷ r) = (tgT , γ) ∷ tagAll r

-- Premises tagged t, the conclusion tagged n: the branch a countermodel to Γ ⊢ φ would have to satisfy.
initBranch : List QFm → QFm → TBranch
initBranch Γ φ = (tgN , φ) ∷ tagAll Γ

mem-tagAll-inv : {Γ : List QFm} {x : QNode} → x ∈ toBranch (tagAll Γ) → Σ QFm (λ γ → (γ ∈ Γ) × (x ≡ (SignT , γ)))
mem-tagAll-inv {[]} ()
mem-tagAll-inv {γ ∷ r} here = γ , here , refl
mem-tagAll-inv {γ ∷ r} (there h) with mem-tagAll-inv {r} h
... | δ , hδ , he = δ , there hδ , he

signN-false : (v : V) → SignN v ≡ false → v ≡ T
signN-false T _ = refl
signN-false F ()
signN-false Z ()

-- A CLOSED RUN ON Γ ⊢ φ IS A PROOF OF ENTAILMENT: every total model making each premise T makes φ T. The value of
-- φ is produced by totality and shown to be T.
entails-of-closed : {α : Set} (Γ : List QFm) (φ : QFm) (d2 : Bool) (fuel : ℕ) → search d2 fuel (initBranch Γ φ ∷ []) ≡ closed →
  (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) → (d2 ≡ true → Delta2Step I d) → (ρ : ℕ → α) →
  ((γ : QFm) → γ ∈ Γ → Holds I ρ d [] γ T) → Holds I ρ d [] φ T
entails-of-closed Γ φ d2 fuel h I d htot hδ₂ ρ hΓ with htot ρ φ []
... | v , hv = subst (Holds I ρ d [] φ) (signN-false v (notT (SignN v) (λ hN → hunsat (sat hN)))) hv
  where
  hunsat : ¬ satBranch I ρ d (toBranch (initBranch Γ φ))
  hunsat = search-sound I d htot d2 hδ₂ fuel (initBranch Γ φ ∷ []) h (initBranch Γ φ) here ρ
  sat : SignN v ≡ true → satBranch I ρ d (toBranch (initBranch Γ φ))
  sat hN _ here = v , hv , hN
  sat hN x (there hx) with mem-tagAll-inv {Γ} hx
  ... | γ , hγ , refl = T , hΓ γ hγ , refl

-- The same, for the engine WITHOUT δ₂: no hypothesis about the classical step.
entails-of-closed-core : {α : Set} (Γ : List QFm) (φ : QFm) (fuel : ℕ) → search false fuel (initBranch Γ φ ∷ []) ≡ closed →
  (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) → (ρ : ℕ → α) →
  ((γ : QFm) → γ ∈ Γ → Holds I ρ d [] γ T) → Holds I ρ d [] φ T
entails-of-closed-core Γ φ fuel h I d htot ρ hΓ = entails-of-closed Γ φ false fuel h I d htot (λ ()) ρ hΓ

------------------------------------------------------------------------
-- Runs, evaluated by the type checker. P is predicate 0; par 3 is a parameter.

-- ∀x P(x) ⊢ P(c): γ instantiates at c and the branch closes.
run-all-inst : search false 8 (initBranch (qall (atom 0 (bvar 0 ∷ [])) ∷ []) (atom 0 (par 3 ∷ [])) ∷ []) ≡ closed
run-all-inst = refl

-- P(c) ∧ Q(c) ⊢ Q(c).
run-and-elim : search false 8 (initBranch (conj (atom 0 (par 1 ∷ [])) (atom 1 (par 1 ∷ [])) ∷ []) (atom 1 (par 1 ∷ [])) ∷ []) ≡ closed
run-and-elim = refl

-- THE FALLEN BRIDGE STAYS FALLEN: ¬∀x P(x) ⊢ ∃x ¬P(x) is stuck, not closed.
run-fallen-bridge : search false 8 (initBranch (neg (qall (atom 0 (bvar 0 ∷ []))) ∷ []) (qex (neg (atom 0 (bvar 0 ∷ [])))) ∷ []) ≡ stuck
run-fallen-bridge = refl

-- P(c) ⊢ P(c) ∨ Q(c): the compound conclusion's N is promoted to F.
run-or-intro : search false 8 (initBranch (atom 0 (par 1 ∷ []) ∷ []) (disj (atom 0 (par 1 ∷ [])) (atom 1 (par 1 ∷ []))) ∷ []) ≡ closed
run-or-intro = refl

-- ∀x∀y R(x,y) ⊢ R(a,b): two γ steps on a two-place atom.
run-two-place : search false 12 (initBranch (qall (qall (atom 0 (bvar 1 ∷ bvar 0 ∷ []))) ∷ []) (atom 0 (par 1 ∷ par 2 ∷ [])) ∷ []) ≡ closed
run-two-place = refl

-- ∃x R(x,x) ⊢ ∃x∃y R(x,y).
run-diag-to-pair : search false 16 (initBranch (qex (atom 0 (bvar 0 ∷ bvar 0 ∷ [])) ∷ []) (qex (qex (atom 0 (bvar 1 ∷ bvar 0 ∷ [])))) ∷ []) ≡ closed
run-diag-to-pair = refl

-- THE VALID QUANTIFIER SWAP IS OUT OF REACH, HONESTLY: its conclusion needs F:∀, the classical rule.
run-swap-needs-classical : search false 16 (initBranch (qex (qall (atom 0 (bvar 1 ∷ bvar 0 ∷ []))) ∷ []) (qall (qex (atom 0 (bvar 0 ∷ bvar 1 ∷ [])))) ∷ []) ≡ stuck
run-swap-needs-classical = refl

-- AN OPEN BRANCH IS REPORTED OPEN: P(c) ∨ Q(c) ⊢ P(c).
run-or-elim-open : search false 8 (initBranch (disj (atom 0 (par 1 ∷ [])) (atom 1 (par 1 ∷ [])) ∷ []) (atom 0 (par 1 ∷ [])) ∷ []) ≡ stuck
run-or-elim-open = refl

-- A GENERATOR CANNOT STARVE THE REST (generator first, and last).
run-generator-first : search false 12 (initBranch (qall (qex (atom 2 (bvar 1 ∷ bvar 0 ∷ []))) ∷ conj (atom 0 (par 1 ∷ [])) (atom 1 (par 1 ∷ [])) ∷ [])
  (atom 1 (par 1 ∷ [])) ∷ []) ≡ closed
run-generator-first = refl

run-generator-last : search false 12 (initBranch (conj (atom 0 (par 1 ∷ [])) (atom 1 (par 1 ∷ [])) ∷ qall (qex (atom 2 (bvar 1 ∷ bvar 0 ∷ []))) ∷ [])
  (atom 1 (par 1 ∷ [])) ∷ []) ≡ closed
run-generator-last = refl

-- WITH δ₂ THE SWAP CLOSES.
run-swap-with-delta2 : search true 16 (initBranch (qex (qall (atom 0 (bvar 1 ∷ bvar 0 ∷ []))) ∷ []) (qall (qex (atom 0 (bvar 0 ∷ bvar 1 ∷ [])))) ∷ []) ≡ closed
run-swap-with-delta2 = refl

-- ∀x(P(x)∧Q(x)) ⊢ ∀xP(x): stuck without δ₂, closed with it.
run-all-conj-without-delta2 : search false 16 (initBranch (qall (conj (atom 0 (bvar 0 ∷ [])) (atom 1 (bvar 0 ∷ []))) ∷ []) (qall (atom 0 (bvar 0 ∷ []))) ∷ []) ≡ stuck
run-all-conj-without-delta2 = refl

run-all-conj-with-delta2 : search true 16 (initBranch (qall (conj (atom 0 (bvar 0 ∷ [])) (atom 1 (bvar 0 ∷ []))) ∷ []) (qall (atom 0 (bvar 0 ∷ []))) ∷ []) ≡ closed
run-all-conj-with-delta2 = refl

-- THE FALLEN BRIDGE STAYS FALLEN EVEN WITH δ₂: P against N is not a clash — both admit the mark.
run-fallen-bridge-with-delta2 : search true 12 (initBranch (neg (qall (atom 0 (bvar 0 ∷ []))) ∷ []) (qex (neg (atom 0 (bvar 0 ∷ [])))) ∷ []) ≡ stuck
run-fallen-bridge-with-delta2 = refl
