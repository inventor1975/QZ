-- ZTL.ZParamHintikka — the finite half of completeness, with no assumption. Completeness splits into (H) a run that
-- STOPS OPEN has a countermodel read off its branch, and (K) a run that never stops has an infinite open branch.
-- (H) is here: the branch is finite, so the model is FINITE and its universal is a fold — totality is computed, not
-- assumed. (K) is not here (fairness, König, a total model over an infinite domain — the survey ZTL declines).
-- THE MODEL IS NOT CLASSICAL: its atoms read the branch — t gives T, f gives F, a weak sign only or none gives the
-- MARK Z; the fallen bridge ¬∀xP ⊢ ∃x¬P is refuted with P(c*) = Z. Each rule is read BACKWARDS through a cell of the
-- tables; the cell F:(φ∨ψ) ⟹ N:φ, N:ψ needs Z ∨ Z = F (under a Kleene lift it would be Z). δ₂ backwards is free (one
-- non-T instance refutes the universal by holds-det): classical in one direction, free in the other.
-- Twin of ../ZTL/lean/ZParamHintikka.lean. Recursion on SIZE (an instance is not a subterm); inputs CLOSED (closedAt 0).
module ZTL.ZParamHintikka where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-+-r; ≤-+-l; subst)
open import Prelude.List using (_∈_; here; there; _++_)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)
open import ZTL.TableauCert using (Sign; SignT; SignF; SignN; SignP; vT; vF; vN; vP; vN-neq)
open import ZTL.ZParamSyntax
open import ZTL.ZParamTableau
open import ZTL.ZParamClosure using (holds-det)
open import ZTL.ZParamEngine

------------------------------------------------------------------------
-- Bool facts

andI : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
andI true true _ _ = refl

orFF : (a b : Bool) → (a || b) ≡ false → (a ≡ false) × (b ≡ false)
orFF false false _ = refl , refl
orFF true b ()
orFF false true ()

notF : (a : Bool) → not a ≡ false → a ≡ true
notF true _ = refl
notF false ()

andFF : (a b : Bool) → (not a && not b) ≡ false → (a ≡ true) ⊎ (b ≡ true)
andFF true b _ = inl refl
andFF false true _ = inr refl
andFF false false ()

andTrueF : (a : Bool) → (a && true) ≡ false → a ≡ false
andTrueF false _ = refl
andTrueF true ()

if-true : {A : Set} {x y : A} (c : Bool) → c ≡ true → (if c then x else y) ≡ x
if-true .true refl = refl

if-false : {A : Set} {x y : A} (c : Bool) → c ≡ false → (if c then x else y) ≡ y
if-false .false refl = refl

boolCase : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
boolCase true t f = t refl
boolCase false t f = f refl

------------------------------------------------------------------------
-- Size, and instantiation keeps it

size : QFm → ℕ
size (atom _ _) = 0
size (neg φ) = suc (size φ)
size (conj φ ψ) = suc (size φ + size ψ)
size (disj φ ψ) = suc (size φ + size ψ)
size (imp φ ψ) = suc (size φ + size ψ)
size (qall φ) = suc (size φ)
size (qex φ) = suc (size φ)

size-inst : (c : ℕ) (φ : QFm) (k : ℕ) → size (inst c k φ) ≡ size φ
size-inst c (atom _ _) k = refl
size-inst c (neg φ) k = cong suc (size-inst c φ k)
size-inst c (conj φ ψ) k = cong suc (cong₂ _+_ (size-inst c φ k) (size-inst c ψ k))
size-inst c (disj φ ψ) k = cong suc (cong₂ _+_ (size-inst c φ k) (size-inst c ψ k))
size-inst c (imp φ ψ) k = cong suc (cong₂ _+_ (size-inst c φ k) (size-inst c ψ k))
size-inst c (qall φ) k = cong suc (size-inst c φ (suc k))
size-inst c (qex φ) k = cong suc (size-inst c φ (suc k))

------------------------------------------------------------------------
-- Closed formulas, and instantiation keeps them closed

ltB : ℕ → ℕ → Bool
ltB zero zero = false
ltB (suc _) zero = false
ltB zero (suc _) = true
ltB (suc j) (suc k) = ltB j k

ltB-succ-of-ne : (j k : ℕ) → ltB j (suc k) ≡ true → eqb j k ≡ false → ltB j k ≡ true
ltB-succ-of-ne zero zero _ ()
ltB-succ-of-ne zero (suc _) _ _ = refl
ltB-succ-of-ne (suc j) zero h _ = ⊥-elim (ltB-zero j h)
  where
  ltB-zero : (i : ℕ) → ¬ (ltB i zero ≡ true)
  ltB-zero zero ()
  ltB-zero (suc _) ()
ltB-succ-of-ne (suc j) (suc k) h hne = ltB-succ-of-ne j k h hne

closedT : ℕ → Trm → Bool
closedT k (bvar j) = ltB j k
closedT k (par _) = true

closedL : ℕ → List Trm → Bool
closedL k [] = true
closedL k (t ∷ r) = closedT k t && closedL k r

closedAt : ℕ → QFm → Bool
closedAt k (atom _ ts) = closedL k ts
closedAt k (neg φ) = closedAt k φ
closedAt k (conj φ ψ) = closedAt k φ && closedAt k ψ
closedAt k (disj φ ψ) = closedAt k φ && closedAt k ψ
closedAt k (imp φ ψ) = closedAt k φ && closedAt k ψ
closedAt k (qall φ) = closedAt (suc k) φ
closedAt k (qex φ) = closedAt (suc k) φ

closedT-inst : (c : ℕ) (t : Trm) (k : ℕ) → closedT (suc k) t ≡ true → closedT k (instT c k t) ≡ true
closedT-inst c (par _) k _ = refl
closedT-inst c (bvar j) k h = boolCase (eqb j k)
  (λ e → subst (λ t → closedT k t ≡ true) (sym (if-true {x = par c} {y = bvar j} (eqb j k) e)) refl)
  (λ e → subst (λ t → closedT k t ≡ true) (sym (if-false {x = par c} {y = bvar j} (eqb j k) e)) (ltB-succ-of-ne j k h e))

closedL-inst : (c : ℕ) (ts : List Trm) (k : ℕ) → closedL (suc k) ts ≡ true → closedL k (instL c k ts) ≡ true
closedL-inst c [] k _ = refl
closedL-inst c (t ∷ r) k h = andI _ _ (closedT-inst c t k (fst (andT _ _ h))) (closedL-inst c r k (snd (andT (closedT (suc k) t) _ h)))

closed-inst : (c : ℕ) (φ : QFm) (k : ℕ) → closedAt (suc k) φ ≡ true → closedAt k (inst c k φ) ≡ true
closed-inst c (atom _ ts) k h = closedL-inst c ts k h
closed-inst c (neg φ) k h = closed-inst c φ k h
closed-inst c (conj φ ψ) k h = andI _ _ (closed-inst c φ k (fst (andT _ _ h))) (closed-inst c ψ k (snd (andT (closedAt (suc k) φ) _ h)))
closed-inst c (disj φ ψ) k h = andI _ _ (closed-inst c φ k (fst (andT _ _ h))) (closed-inst c ψ k (snd (andT (closedAt (suc k) φ) _ h)))
closed-inst c (imp φ ψ) k h = andI _ _ (closed-inst c φ k (fst (andT _ _ h))) (closed-inst c ψ k (snd (andT (closedAt (suc k) φ) _ h)))
closed-inst c (qall φ) k h = closed-inst c φ (suc k) h
closed-inst c (qex φ) k h = closed-inst c φ (suc k) h

------------------------------------------------------------------------
-- Membership, both ways

memN : ℕ → List ℕ → Bool
memN n [] = false
memN n (c ∷ r) = eqb n c || memN n r

mem-of-memB : (nd : TNode) (b : TBranch) → memB nd b ≡ true → nd ∈ b
mem-of-memB nd [] ()
mem-of-memB nd (x ∷ r) h with orT (eqN nd x) (memB nd r) h
... | inl h1 = subst (λ y → nd ∈ (y ∷ r)) (eqN-true nd x h1) here
... | inr h2 = there (mem-of-memB nd r h2)

or-r : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
or-r true _ = refl
or-r false h = h

memB-of-mem : (nd : TNode) (b : TBranch) → nd ∈ b → memB nd b ≡ true
memB-of-mem nd (.nd ∷ r) here = subst (λ t → (t || memB nd r) ≡ true) (sym (eqN-refl nd)) refl
memB-of-mem nd (x ∷ r) (there h) = or-r (eqN nd x) (memB-of-mem nd r h)

memN-head : (c : ℕ) (r : List ℕ) → memN c (c ∷ r) ≡ true
memN-head c r = subst (λ t → (t || memN c r) ≡ true) (sym (eqb-refl c)) refl

memN-append-left : (c : ℕ) (l r : List ℕ) → memN c l ≡ true → memN c (l ++ r) ≡ true
memN-append-left c [] r ()
memN-append-left c (c' ∷ l) r h with orT (eqb c c') (memN c l) h
... | inl h1 = subst (λ t → (t || memN c (l ++ r)) ≡ true) (sym h1) refl
... | inr h2 = or-r (eqb c c') (memN-append-left c l r h2)

memN-append-right : (c : ℕ) (l r : List ℕ) → memN c r ≡ true → memN c (l ++ r) ≡ true
memN-append-right c [] r h = h
memN-append-right c (c' ∷ l) r h = or-r (eqb c c') (memN-append-right c l r h)

memN-cons : (c c' : ℕ) (r : List ℕ) → memN c r ≡ true → memN c (c' ∷ r) ≡ true
memN-cons c c' r h = or-r (eqb c c') h

-- The parameters of an atom on the branch are candidates.
memN-parsL : (c : ℕ) (ts : List Trm) → par c ∈ ts → memN c (parsL ts) ≡ true
memN-parsL c (.(par c) ∷ r) here = memN-head c (parsL r)
memN-parsL c (t ∷ r) (there h) = memN-append-right c (parsT t) (parsL r) (memN-parsL c r h)

memN-parsB : (c : ℕ) (b : TBranch) (nd : TNode) → nd ∈ b → memN c (pars (snd nd)) ≡ true → memN c (parsB b) ≡ true
memN-parsB c (x ∷ r) .x here hc = memN-append-left c (pars (snd x)) (parsB r) hc
memN-parsB c (x ∷ r) nd (there h) hc = memN-append-right c (pars (snd x)) (parsB r) (memN-parsB c r nd h hc)

memN-cand : (c : ℕ) (l : List ℕ) → memN c l ≡ true → memN c (cand l) ≡ true
memN-cand c [] ()
memN-cand c (c' ∷ cs) h = h

atom-par-cand : (b : TBranch) (tg : Tag) (P : ℕ) (ts : List Trm) (c : ℕ) → (tg , atom P ts) ∈ b → par c ∈ ts →
  memN c (candidates b) ≡ true
atom-par-cand b tg P ts c hmem ht = memN-cand c (parsB b) (memN-parsB c b (tg , atom P ts) hmem (memN-parsL c ts ht))

------------------------------------------------------------------------
-- The term model of a branch

baseOf : List ℕ → ℕ
baseOf [] = 0
baseOf (c ∷ _) = c

-- The first candidate — parameter 0 when the branch mentions none.
base : TBranch → ℕ
base b = baseOf (parsB b)

baseOf-mem : (l : List ℕ) → memN (baseOf l) (cand l) ≡ true
baseOf-mem [] = refl
baseOf-mem (c ∷ cs) = memN-head c cs

base-mem : (b : TBranch) → memN (base b) (candidates b) ≡ true
base-mem b = baseOf-mem (parsB b)

-- Every natural number, folded onto the candidates: itself if it is one, base otherwise.
norm : TBranch → ℕ → ℕ
norm b a = if memN a (candidates b) then a else base b

norm-mem : (b : TBranch) (a : ℕ) → memN (norm b a) (candidates b) ≡ true
norm-mem b a = boolCase (memN a (candidates b))
  (λ e → subst (λ x → memN x (candidates b) ≡ true) (sym (if-true {x = a} {y = base b} _ e)) e)
  (λ e → subst (λ x → memN x (candidates b) ≡ true) (sym (if-false {x = a} {y = base b} _ e)) (base-mem b))

norm-id : (b : TBranch) (a : ℕ) → memN a (candidates b) ≡ true → norm b a ≡ a
norm-id b a h = if-true {x = a} {y = base b} _ h

norm-norm : (b : TBranch) (a : ℕ) → norm b (norm b a) ≡ norm b a
norm-norm b a = norm-id b (norm b a) (norm-mem b a)

norm-base : (b : TBranch) → norm b (base b) ≡ base b
norm-base b = norm-id b (base b) (base-mem b)

mapNorm : TBranch → List ℕ → List ℕ
mapNorm b [] = []
mapNorm b (v ∷ r) = norm b v ∷ mapNorm b r

mapNorm-norm : (b : TBranch) (l : List ℕ) → mapNorm b (mapNorm b l) ≡ mapNorm b l
mapNorm-norm b [] = refl
mapNorm-norm b (v ∷ r) = cong₂ _∷_ (norm-norm b v) (mapNorm-norm b r)

parsOf : List ℕ → List Trm
parsOf [] = []
parsOf (v ∷ r) = par v ∷ parsOf r

-- What the branch says about an atom: t gives T, f gives F, anything else gives the MARK.
atomVal : TBranch → ℕ → List Trm → V
atomVal b P ts = if memB (tgT , atom P ts) b then T else (if memB (tgF , atom P ts) b then F else Z)

termI : TBranch → ℕ → List ℕ → V
termI b P vs = atomVal b P (parsOf (mapNorm b vs))

termρ : TBranch → ℕ → ℕ
termρ b = norm b

termd : TBranch → ℕ
termd b = base b

termρ-norm : (b : TBranch) (p : ℕ) → termρ b p ≡ norm b (termρ b p)
termρ-norm b p = sym (norm-norm b p)

termd-norm : (b : TBranch) → termd b ≡ norm b (termd b)
termd-norm b = sym (norm-base b)

------------------------------------------------------------------------
-- The model sees values only through norm

stackVal-mapNorm : (b : TBranch) (d : ℕ) (η : List ℕ) (k : ℕ) → stackVal (norm b d) (mapNorm b η) k ≡ norm b (stackVal d η k)
stackVal-mapNorm b d [] _ = refl
stackVal-mapNorm b d (_ ∷ _) zero = refl
stackVal-mapNorm b d (_ ∷ r) (suc k) = stackVal-mapNorm b d r k

trmVal-norm : (b : TBranch) (ρ ρ' : ℕ → ℕ) → ((p : ℕ) → ρ' p ≡ norm b (ρ p)) → (d d' : ℕ) → d' ≡ norm b d → (η : List ℕ) (t : Trm) →
  trmVal ρ' (mapNorm b η) d' t ≡ norm b (trmVal ρ η d t)
trmVal-norm b ρ ρ' hρ d d' hd η (par p) = hρ p
trmVal-norm b ρ ρ' hρ d .(norm b d) refl η (bvar k) = stackVal-mapNorm b d η k

trmVals-norm : (b : TBranch) (ρ ρ' : ℕ → ℕ) → ((p : ℕ) → ρ' p ≡ norm b (ρ p)) → (d d' : ℕ) → d' ≡ norm b d → (η : List ℕ) (ts : List Trm) →
  trmVals ρ' (mapNorm b η) d' ts ≡ mapNorm b (trmVals ρ η d ts)
trmVals-norm b ρ ρ' hρ d d' hd η [] = refl
trmVals-norm b ρ ρ' hρ d d' hd η (t ∷ r) = cong₂ _∷_ (trmVal-norm b ρ ρ' hρ d d' hd η t) (trmVals-norm b ρ ρ' hρ d d' hd η r)

termI-mapNorm : (b : TBranch) (P : ℕ) (vs : List ℕ) → termI b P (mapNorm b vs) ≡ termI b P vs
termI-mapNorm b P vs = cong (λ l → atomVal b P (parsOf l)) (mapNorm-norm b vs)

specC : {A B C : Set} {v : V} → A ↔ B → (((v ≡ T) ↔ A) × C) ↔ (((v ≡ T) ↔ B) × C)
specC k = mk↔ (λ p → mk↔ (λ hv → to k (to (fst p) hv)) (λ hb → from (fst p) (from k hb)) , snd p)
               (λ p → mk↔ (λ hv → from k (to (fst p) hv)) (λ ha → from (fst p) (to k ha)) , snd p)

-- NORMALISING THE ASSIGNMENT AND THE STACK CHANGES NO VERDICT (pointwise agreement, no function extensionality).
holds-norm : (b : TBranch) (φ : QFm) (ρ ρ' : ℕ → ℕ) → ((p : ℕ) → ρ' p ≡ norm b (ρ p)) → (d d' : ℕ) → d' ≡ norm b d →
  (η η' : List ℕ) → η' ≡ mapNorm b η → (v : V) → Holds (termI b) ρ d η φ v ↔ Holds (termI b) ρ' d' η' φ v
holds-norm b (atom P ts) ρ ρ' hρ d d' hd η .(mapNorm b η) refl v =
  eqC (sym (trans (cong (termI b P) (trmVals-norm b ρ ρ' hρ d d' hd η ts)) (termI-mapNorm b P (trmVals ρ η d ts))))
holds-norm b (neg φ) ρ ρ' hρ d d' hd η η' hη v = negC (λ u → holds-norm b φ ρ ρ' hρ d d' hd η η' hη u)
holds-norm b (conj φ ψ) ρ ρ' hρ d d' hd η η' hη v = binC (λ u → holds-norm b φ ρ ρ' hρ d d' hd η η' hη u) (λ w → holds-norm b ψ ρ ρ' hρ d d' hd η η' hη w)
holds-norm b (disj φ ψ) ρ ρ' hρ d d' hd η η' hη v = binC (λ u → holds-norm b φ ρ ρ' hρ d d' hd η η' hη u) (λ w → holds-norm b ψ ρ ρ' hρ d d' hd η η' hη w)
holds-norm b (imp φ ψ) ρ ρ' hρ d d' hd η η' hη v = binC (λ u → holds-norm b φ ρ ρ' hρ d d' hd η η' hη u) (λ w → holds-norm b ψ ρ ρ' hρ d d' hd η η' hη w)
holds-norm b (qall φ) ρ ρ' hρ d d' hd η η' hη v = specC (mk↔ fwd bwd)
  where
  hρ' : (p : ℕ) → ρ' p ≡ norm b (ρ' p)
  hρ' p = trans (hρ p) (sym (trans (cong (norm b) (hρ p)) (norm-norm b (ρ p))))
  hd' : d' ≡ norm b d'
  hd' = trans hd (sym (trans (cong (norm b) hd) (norm-norm b d)))
  hη' : η' ≡ mapNorm b η'
  hη' = trans hη (sym (trans (cong (mapNorm b) hη) (mapNorm-norm b η)))
  fwd : ((a : ℕ) → Holds (termI b) ρ d (a ∷ η) φ T) → (a : ℕ) → Holds (termI b) ρ' d' (a ∷ η') φ T
  fwd hall a = from (holds-norm b φ ρ' ρ' hρ' d' d' hd' (a ∷ η') (norm b a ∷ η') (cong (norm b a ∷_) hη') T)
                 (to (holds-norm b φ ρ ρ' hρ d d' hd (a ∷ η) (norm b a ∷ η') (cong (norm b a ∷_) hη) T) (hall a))
  bwd : ((a : ℕ) → Holds (termI b) ρ' d' (a ∷ η') φ T) → (a : ℕ) → Holds (termI b) ρ d (a ∷ η) φ T
  bwd hall a = from (holds-norm b φ ρ ρ' hρ d d' hd (a ∷ η) (norm b a ∷ η') (cong (norm b a ∷_) hη) T)
                 (to (holds-norm b φ ρ' ρ' hρ' d' d' hd' (a ∷ η') (norm b a ∷ η') (cong (norm b a ∷_) hη') T) (hall a))
holds-norm b (qex φ) ρ ρ' hρ d d' hd η η' hη v = specC (mk↔ fwd bwd)
  where
  hρ' : (p : ℕ) → ρ' p ≡ norm b (ρ' p)
  hρ' p = trans (hρ p) (sym (trans (cong (norm b) (hρ p)) (norm-norm b (ρ p))))
  hd' : d' ≡ norm b d'
  hd' = trans hd (sym (trans (cong (norm b) hd) (norm-norm b d)))
  hη' : η' ≡ mapNorm b η'
  hη' = trans hη (sym (trans (cong (mapNorm b) hη) (mapNorm-norm b η)))
  fwd : Σ ℕ (λ a → Holds (termI b) ρ d (a ∷ η) φ T) → Σ ℕ (λ a → Holds (termI b) ρ' d' (a ∷ η') φ T)
  fwd (a , ha) = norm b a , to (holds-norm b φ ρ ρ' hρ d d' hd (a ∷ η) (norm b a ∷ η') (cong (norm b a ∷_) hη) T) ha
  bwd : Σ ℕ (λ a → Holds (termI b) ρ' d' (a ∷ η') φ T) → Σ ℕ (λ a → Holds (termI b) ρ d (a ∷ η) φ T)
  bwd (a , ha) = a , from (holds-norm b φ ρ ρ' hρ d d' hd (a ∷ η) (norm b a ∷ η') (cong (norm b a ∷_) hη) T)
                   (to (holds-norm b φ ρ' ρ' hρ' d' d' hd' (a ∷ η') (norm b a ∷ η') (cong (norm b a ∷_) hη') T) ha)

------------------------------------------------------------------------
-- The model is total — computed, over the finite candidates

allG anyG : (ℕ → Bool) → List ℕ → Bool
allG p [] = true
allG p (c ∷ r) = p c && allG p r
anyG p [] = false
anyG p (c ∷ r) = p c || anyG p r

allG-mem : (p : ℕ → Bool) (l : List ℕ) → allG p l ≡ true → (c : ℕ) → memN c l ≡ true → p c ≡ true
allG-mem p [] _ c ()
allG-mem p (c' ∷ r) h c hc with orT (eqb c c') (memN c r) hc
... | inl e = subst (λ x → p x ≡ true) (sym (eqb-true c c' e)) (fst (andT _ _ h))
... | inr hr = allG-mem p r (snd (andT (p c') _ h)) c hr

allG-of-all : (p : ℕ → Bool) (l : List ℕ) → ((c : ℕ) → memN c l ≡ true → p c ≡ true) → allG p l ≡ true
allG-of-all p [] _ = refl
allG-of-all p (c' ∷ r) h = andI _ _ (h c' (memN-head c' r)) (allG-of-all p r (λ c hc → h c (memN-cons c c' r hc)))

anyG-mem : (p : ℕ → Bool) (l : List ℕ) → anyG p l ≡ true → Σ ℕ (λ c → (memN c l ≡ true) × (p c ≡ true))
anyG-mem p [] ()
anyG-mem p (c' ∷ r) h with orT (p c') (anyG p r) h
... | inl h1 = c' , memN-head c' r , h1
... | inr h2 with anyG-mem p r h2
...   | c , hc , hp = c , memN-cons c c' r hc , hp

anyG-of-mem : (p : ℕ → Bool) (l : List ℕ) (c : ℕ) → memN c l ≡ true → p c ≡ true → anyG p l ≡ true
anyG-of-mem p [] c () _
anyG-of-mem p (c' ∷ r) c hc hp with orT (eqb c c') (memN c r) hc
... | inl e = subst (λ x → (p x || anyG p r) ≡ true) (eqb-true c c' e) (subst (λ t → (t || anyG p r) ≡ true) (sym hp) refl)
... | inr hr = or-r (p c') (anyG-of-mem p r c hr hp)

-- The evaluator: the greedy tables on the connectives, folds over the candidates on the quantifiers.
evalQ : TBranch → (ℕ → ℕ) → ℕ → List ℕ → QFm → V
evalQ b ρ d η (atom P ts) = termI b P (trmVals ρ η d ts)
evalQ b ρ d η (neg φ) = znot (evalQ b ρ d η φ)
evalQ b ρ d η (conj φ ψ) = zand (evalQ b ρ d η φ) (evalQ b ρ d η ψ)
evalQ b ρ d η (disj φ ψ) = zor (evalQ b ρ d η φ) (evalQ b ρ d η ψ)
evalQ b ρ d η (imp φ ψ) = zimp (evalQ b ρ d η φ) (evalQ b ρ d η ψ)
evalQ b ρ d η (qall φ) = if allG (λ c → evalQ b ρ d (c ∷ η) φ ==V T) (candidates b) then T else F
evalQ b ρ d η (qex φ) = if anyG (λ c → evalQ b ρ d (c ∷ η) φ ==V T) (candidates b) then T else F

-- A Boolean verdict that decides A yields the two-valued specification of a quantifier.
ifSpec : {A : Set} (g : Bool) → (g ≡ true) ↔ A → (((if g then T else F) ≡ T) ↔ A) × (((if g then T else F) ≡ T) ⊎ ((if g then T else F) ≡ F))
ifSpec true k = mk↔ (λ _ → to k refl) (λ _ → refl) , inl refl
ifSpec false k = mk↔ (λ ()) (λ a → ⊥-elim (true≢false (sym (from k a)))) , inr refl

eqVT : {x : V} → x ≡ T → (x ==V T) ≡ true
eqVT refl = refl

-- THE EVALUATOR REALISES THE RELATION on a normalised assignment and stack.
holds-evalQ : (b : TBranch) (φ : QFm) (ρ : ℕ → ℕ) → ((p : ℕ) → ρ p ≡ norm b (ρ p)) → (d : ℕ) → d ≡ norm b d →
  (η : List ℕ) → η ≡ mapNorm b η → Holds (termI b) ρ d η φ (evalQ b ρ d η φ)
holds-evalQ b (atom P ts) ρ hρ d hd η hη = refl
holds-evalQ b (neg φ) ρ hρ d hd η hη = evalQ b ρ d η φ , holds-evalQ b φ ρ hρ d hd η hη , refl
holds-evalQ b (conj φ ψ) ρ hρ d hd η hη = evalQ b ρ d η φ , evalQ b ρ d η ψ , holds-evalQ b φ ρ hρ d hd η hη , holds-evalQ b ψ ρ hρ d hd η hη , refl
holds-evalQ b (disj φ ψ) ρ hρ d hd η hη = evalQ b ρ d η φ , evalQ b ρ d η ψ , holds-evalQ b φ ρ hρ d hd η hη , holds-evalQ b ψ ρ hρ d hd η hη , refl
holds-evalQ b (imp φ ψ) ρ hρ d hd η hη = evalQ b ρ d η φ , evalQ b ρ d η ψ , holds-evalQ b φ ρ hρ d hd η hη , holds-evalQ b ψ ρ hρ d hd η hη , refl
holds-evalQ b (qall φ) ρ hρ d hd η hη = ifSpec (allG p (candidates b)) (mk↔ fwd bwd)
  where
  p : ℕ → Bool
  p c = evalQ b ρ d (c ∷ η) φ ==V T
  hcand : (c : ℕ) → memN c (candidates b) ≡ true → (c ∷ η) ≡ mapNorm b (c ∷ η)
  hcand c hc = cong₂ _∷_ (sym (norm-id b c hc)) hη
  fwd : allG p (candidates b) ≡ true → (a : ℕ) → Holds (termI b) ρ d (a ∷ η) φ T
  fwd hall a = from (holds-norm b φ ρ ρ hρ d d hd (a ∷ η) (norm b a ∷ η) (cong (norm b a ∷_) hη) T)
    (subst (Holds (termI b) ρ d (norm b a ∷ η) φ) (==V-sound _ _ (allG-mem p (candidates b) hall (norm b a) (norm-mem b a)))
      (holds-evalQ b φ ρ hρ d hd (norm b a ∷ η) (hcand (norm b a) (norm-mem b a))))
  bwd : ((a : ℕ) → Holds (termI b) ρ d (a ∷ η) φ T) → allG p (candidates b) ≡ true
  bwd hall = allG-of-all p (candidates b) (λ c hc → eqVT (holds-det (termI b) ρ d φ (c ∷ η) _ T (holds-evalQ b φ ρ hρ d hd (c ∷ η) (hcand c hc)) (hall c)))
holds-evalQ b (qex φ) ρ hρ d hd η hη = ifSpec (anyG p (candidates b)) (mk↔ fwd bwd)
  where
  p : ℕ → Bool
  p c = evalQ b ρ d (c ∷ η) φ ==V T
  hcand : (c : ℕ) → memN c (candidates b) ≡ true → (c ∷ η) ≡ mapNorm b (c ∷ η)
  hcand c hc = cong₂ _∷_ (sym (norm-id b c hc)) hη
  fwd : anyG p (candidates b) ≡ true → Σ ℕ (λ a → Holds (termI b) ρ d (a ∷ η) φ T)
  fwd hany with anyG-mem p (candidates b) hany
  ... | c , hc , hp = c , subst (Holds (termI b) ρ d (c ∷ η) φ) (==V-sound _ _ hp) (holds-evalQ b φ ρ hρ d hd (c ∷ η) (hcand c hc))
  bwd : Σ ℕ (λ a → Holds (termI b) ρ d (a ∷ η) φ T) → anyG p (candidates b) ≡ true
  bwd (a , ha) = anyG-of-mem p (candidates b) (norm b a) (norm-mem b a)
    (eqVT (holds-det (termI b) ρ d φ (norm b a ∷ η) _ T (holds-evalQ b φ ρ hρ d hd (norm b a ∷ η) (hcand (norm b a) (norm-mem b a)))
      (to (holds-norm b φ ρ ρ hρ d d hd (a ∷ η) (norm b a ∷ η) (cong (norm b a ∷_) hη) T) ha)))

-- THE TERM MODEL IS TOTAL, for every assignment — an arbitrary assignment is first normalised.
total-term : (b : TBranch) (ρ : ℕ → ℕ) → Total (termI b) ρ (termd b)
total-term b ρ φ η = evalQ b ρn (termd b) (mapNorm b η) φ ,
  from (holds-norm b φ ρ ρn (λ p → refl) (termd b) (termd b) (termd-norm b) η (mapNorm b η) refl _)
    (holds-evalQ b φ ρn (λ p → sym (norm-norm b (ρ p))) (termd b) (termd-norm b) (mapNorm b η) (sym (mapNorm-norm b η)))
  where
  ρn : ℕ → ℕ
  ρn q = norm b (ρ q)

------------------------------------------------------------------------
-- What an open branch says about clashes

clashTag-symm : (a c : Tag) → clashTag a c ≡ clashTag c a
clashTag-symm tgT tgT = refl
clashTag-symm tgT tgF = refl
clashTag-symm tgT tgP = refl
clashTag-symm tgT tgN = refl
clashTag-symm tgF tgT = refl
clashTag-symm tgF tgF = refl
clashTag-symm tgF tgP = refl
clashTag-symm tgF tgN = refl
clashTag-symm tgP tgT = refl
clashTag-symm tgP tgF = refl
clashTag-symm tgP tgP = refl
clashTag-symm tgP tgN = refl
clashTag-symm tgN tgT = refl
clashTag-symm tgN tgF = refl
clashTag-symm tgN tgP = refl
clashTag-symm tgN tgN = refl

clashTag-refl : (a : Tag) → clashTag a a ≡ false
clashTag-refl tgT = refl
clashTag-refl tgF = refl
clashTag-refl tgP = refl
clashTag-refl tgN = refl

clashesWith-false : (nd : TNode) (r : TBranch) → clashesWith nd r ≡ false → (x : TNode) → x ∈ r → snd nd ≡ snd x → clashTag (fst nd) (fst x) ≡ false
clashesWith-false nd [] _ x () _
clashesWith-false nd (x' ∷ r) h .x' here he =
  andTrueF _ (subst (λ t → (clashTag (fst nd) (fst x') && t) ≡ false) (subst (λ ψ → eqQ (snd nd) ψ ≡ true) he (eqQ-refl (snd nd)))
    (fst (orFF (clashTag (fst nd) (fst x') && eqQ (snd nd) (snd x')) _ h)))
clashesWith-false nd (x' ∷ r) h x (there hx) he = clashesWith-false nd r (snd (orFF (clashTag (fst nd) (fst x') && eqQ (snd nd) (snd x')) _ h)) x hx he

-- NO TWO CLASHING SIGNS ON ONE FORMULA — what closedB b ≡ false says, node by node.
open-no-clash : (b : TBranch) → closedB b ≡ false → (x y : TNode) → x ∈ b → y ∈ b → snd x ≡ snd y → clashTag (fst x) (fst y) ≡ false
open-no-clash [] _ x y () _ _
open-no-clash (z ∷ r) h .z .z here here he = clashTag-refl (fst z)
open-no-clash (z ∷ r) h .z y here (there hy) he = clashesWith-false z r (fst (orFF (clashesWith z r) _ h)) y hy he
open-no-clash (z ∷ r) h x .z (there hx) here he =
  trans (clashTag-symm (fst x) (fst z)) (clashesWith-false z r (fst (orFF (clashesWith z r) _ h)) x hx (sym he))
open-no-clash (z ∷ r) h x y (there hx) (there hy) he = open-no-clash r (snd (orFF (clashesWith z r) _ h)) x y hx hy he

------------------------------------------------------------------------
-- What saturation says, rule by rule

anyNew-false : (ns : List TNode) (b : TBranch) → anyNew ns b ≡ false → (x : TNode) → x ∈ ns → memB x b ≡ true
anyNew-false [] b _ x ()
anyNew-false (x' ∷ r) b h .x' here = notF _ (fst (orFF (not (memB x' b)) _ h))
anyNew-false (x' ∷ r) b h x (there hx) = anyNew-false r b (snd (orFF (not (memB x' b)) _ h)) x hx

ifNone : {A : Set} (c : Bool) {x : A} → (if c then just x else nothing) ≡ nothing → c ≡ false
ifNone true ()
ifNone false _ = refl

one-none : {ns : List TNode} {b : TBranch} → one ns b ≡ nothing → (x : TNode) → x ∈ ns → memB x b ≡ true
one-none {ns} {b} h = anyNew-false ns b (ifNone (anyNew ns b) h)

two-none : {n1 n2 : TNode} {b : TBranch} → two n1 n2 b ≡ nothing → (memB n1 b ≡ true) ⊎ (memB n2 b ≡ true)
two-none {n1} {n2} {b} h = andFF (memB n1 b) (memB n2 b) (ifNone (not (memB n1 b) && not (memB n2 b)) h)

firstNew-none : (tg : Tag) (φ : QFm) (b : TBranch) (cs : List ℕ) → firstNew tg φ cs b ≡ nothing → (c : ℕ) → memN c cs ≡ true →
  memB (tg , inst c 0 φ) b ≡ true
firstNew-none tg φ b [] _ c ()
firstNew-none tg φ b (c' ∷ cs) h c hc = boolCase (memB (tg , inst c' 0 φ) b)
  (λ hm → go hm (trans (sym (if-true {x = firstNew tg φ cs b} {y = just c'} _ hm)) h))
  (λ hm → ⊥-elim (nj (trans (sym (if-false {x = firstNew tg φ cs b} {y = just c'} _ hm)) h)))
  where
  nj : ¬ (just c' ≡ nothing)
  nj ()
  go : memB (tg , inst c' 0 φ) b ≡ true → firstNew tg φ cs b ≡ nothing → memB (tg , inst c 0 φ) b ≡ true
  go hm h' with orT (eqb c c') (memN c cs) hc
  ... | inl e = subst (λ x → memB (tg , inst x 0 φ) b ≡ true) (sym (eqb-true c c' e)) hm
  ... | inr hr = firstNew-none tg φ b cs h' c hr

anyInstance-true : (tg : Tag) (φ : QFm) (b : TBranch) (cs : List ℕ) → anyInstance tg φ cs b ≡ true →
  Σ ℕ (λ c → (memN c cs ≡ true) × (memB (tg , inst c 0 φ) b ≡ true))
anyInstance-true tg φ b [] ()
anyInstance-true tg φ b (c' ∷ cs) h with orT (memB (tg , inst c' 0 φ) b) (anyInstance tg φ cs b) h
... | inl h1 = c' , memN-head c' cs , h1
... | inr h2 with anyInstance-true tg φ b cs h2
...   | c , hc , hm = c , memN-cons c c' cs hc , hm

mapM-nothing : {A B : Set} (f : A → B) (m : Maybe A) → mapM f m ≡ nothing → m ≡ nothing
mapM-nothing f nothing _ = refl
mapM-nothing f (just x) ()

gammaT-none : {φ : QFm} {b : TBranch} → gammaT φ b ≡ nothing → firstNew tgT φ (candidates b) b ≡ nothing
gammaT-none {φ} {b} h = mapM-nothing _ (firstNew tgT φ (candidates b) b) h

gammaF-none : {φ : QFm} {b : TBranch} → gammaF φ b ≡ nothing → firstNew tgN φ (candidates b) b ≡ nothing
gammaF-none {φ} {b} h = mapM-nothing _ (firstNew tgN φ (candidates b) b) h

-- deltaT / delta2 spent: some instance is already on the branch.
spent : (tg : Tag) (φ : QFm) (b : TBranch) →
  (if anyInstance tg φ (candidates b) b then nothing else one ((tg , inst (fresh b) 0 φ) ∷ []) b) ≡ nothing →
  Σ ℕ (λ c → memB (tg , inst c 0 φ) b ≡ true)
spent tg φ b h = boolCase (anyInstance tg φ (candidates b) b)
  (λ ha → let r = anyInstance-true tg φ b (candidates b) ha in fst r , snd (snd r))
  (λ ha → fresh b , one-none {(tg , inst (fresh b) 0 φ) ∷ []} {b}
     (trans (sym (if-false {x = nothing} {y = one ((tg , inst (fresh b) 0 φ) ∷ []) b} _ ha)) h) _ here)

deltaT-none : {φ : QFm} {b : TBranch} → deltaT φ b ≡ nothing → Σ ℕ (λ c → memB (tgT , inst c 0 φ) b ≡ true)
deltaT-none {φ} {b} h = spent tgT φ b h

delta2-none : {φ : QFm} {b : TBranch} → delta2 φ b ≡ nothing → Σ ℕ (λ c → memB (tgN , inst c 0 φ) b ≡ true)
delta2-none {φ} {b} h = spent tgN φ b h

-- The saturation clause of δ₂: every F:∀xφ on the branch has an instance under N.
Delta2Sat : TBranch → Set
Delta2Sat b = (φ : QFm) → (tgF , qall φ) ∈ b → Σ ℕ (λ c → (tgN , inst c 0 φ) ∈ b)

delta2Sat-of-sat : (b : TBranch) → ((nd : TNode) → nd ∈ b → expand true nd b ≡ nothing) → Delta2Sat b
delta2Sat-of-sat b hsat φ hmem with delta2-none {φ} {b} (hsat _ hmem)
... | c , hc = c , mem-of-memB _ b hc

------------------------------------------------------------------------
-- The tables, read backwards — each cell by computation

znot-F : znot F ≡ T
znot-F = refl

znot-weak : (u : V) → (u ≡ T) ⊎ (u ≡ Z) → znot u ≡ F
znot-weak .T (inl refl) = refl
znot-weak .Z (inr refl) = refl

zand-TT : zand T T ≡ T
zand-TT = refl

zand-weak-l : (u w : V) → (u ≡ F) ⊎ (u ≡ Z) → zand u w ≡ F
zand-weak-l .F T (inl refl) = refl
zand-weak-l .F F (inl refl) = refl
zand-weak-l .F Z (inl refl) = refl
zand-weak-l .Z T (inr refl) = refl
zand-weak-l .Z F (inr refl) = refl
zand-weak-l .Z Z (inr refl) = refl

zand-weak-r : (u w : V) → (w ≡ F) ⊎ (w ≡ Z) → zand u w ≡ F
zand-weak-r T .F (inl refl) = refl
zand-weak-r F .F (inl refl) = refl
zand-weak-r Z .F (inl refl) = refl
zand-weak-r T .Z (inr refl) = refl
zand-weak-r F .Z (inr refl) = refl
zand-weak-r Z .Z (inr refl) = refl

zor-T-l : (w : V) → zor T w ≡ T
zor-T-l T = refl
zor-T-l F = refl
zor-T-l Z = refl

zor-T-r : (u : V) → zor u T ≡ T
zor-T-r T = refl
zor-T-r F = refl
zor-T-r Z = refl

-- The cell the proof stands on: Z ∨ Z = F.
zor-weak : (u w : V) → (u ≡ F) ⊎ (u ≡ Z) → (w ≡ F) ⊎ (w ≡ Z) → zor u w ≡ F
zor-weak .F .F (inl refl) (inl refl) = refl
zor-weak .F .Z (inl refl) (inr refl) = refl
zor-weak .Z .F (inr refl) (inl refl) = refl
zor-weak .Z .Z (inr refl) (inr refl) = refl

zimp-F-l : (w : V) → zimp F w ≡ T
zimp-F-l T = refl
zimp-F-l F = refl
zimp-F-l Z = refl

zimp-T-r : (u : V) → zimp u T ≡ T
zimp-T-r T = refl
zimp-T-r F = refl
zimp-T-r Z = refl

zimp-weak : (u w : V) → (u ≡ T) ⊎ (u ≡ Z) → (w ≡ F) ⊎ (w ≡ Z) → zimp u w ≡ F
zimp-weak .T .F (inl refl) (inl refl) = refl
zimp-weak .T .Z (inl refl) (inr refl) = refl
zimp-weak .Z .F (inr refl) (inl refl) = refl
zimp-weak .Z .Z (inr refl) (inr refl) = refl

------------------------------------------------------------------------
-- The satisfaction lemma

SatS : Tag → TBranch → QFm → Set
SatS tg b φ = (tg , φ) ∈ b → Σ V (λ v → Holds (termI b) (termρ b) (termd b) [] φ v × (tagSign tg v ≡ true))

SatAll : TBranch → QFm → Set
SatAll b φ = SatS tgT b φ × SatS tgF b φ × SatS tgP b φ × SatS tgN b φ

-- The parameters of a closed atom on the branch are its own terms, once read through the model.
atom-terms : (b : TBranch) (ts : List Trm) → closedL 0 ts ≡ true → ((c : ℕ) → par c ∈ ts → memN c (candidates b) ≡ true) →
  parsOf (mapNorm b (trmVals (termρ b) [] (termd b) ts)) ≡ ts
atom-terms b [] _ _ = refl
atom-terms b (bvar zero ∷ _) () _
atom-terms b (bvar (suc _) ∷ _) () _
atom-terms b (par c ∷ r) h hp =
  cong₂ _∷_ (cong par (trans (norm-norm b c) (norm-id b c (hp c here)))) (atom-terms b r h (λ c' hc' → hp c' (there hc')))

-- ATOMS: what the branch says is what the model says.
sat-atom : (b : TBranch) → closedB b ≡ false → (P : ℕ) (ts : List Trm) → closedAt 0 (atom P ts) ≡ true → SatAll b (atom P ts)
sat-atom b hopen P ts hc = sT , sF , sP , sN
  where
  A : V
  A = atomVal b P ts
  mt mf : Bool
  mt = memB (tgT , atom P ts) b
  mf = memB (tgF , atom P ts) b
  hread : (tg : Tag) → (tg , atom P ts) ∈ b → Holds (termI b) (termρ b) (termd b) [] (atom P ts) A
  hread tg hmem = cong (atomVal b P) (atom-terms b ts hc (λ c hc' → atom-par-cand b tg P ts c hmem hc'))
  noclash : (tg tg' : Tag) → (tg , atom P ts) ∈ b → (tg' , atom P ts) ∈ b → clashTag tg tg' ≡ false
  noclash tg tg' h1 h2 = open-no-clash b hopen _ _ h1 h2 refl
  at-t : mt ≡ true → A ≡ T
  at-t e = if-true {x = T} {y = if mf then F else Z} _ e
  at-f : mt ≡ false → mf ≡ true → A ≡ F
  at-f e e' = trans (if-false {x = T} {y = if mf then F else Z} _ e) (if-true {x = F} {y = Z} _ e')
  at-z : mt ≡ false → mf ≡ false → A ≡ Z
  at-z e e' = trans (if-false {x = T} {y = if mf then F else Z} _ e) (if-false {x = F} {y = Z} _ e')
  sT : SatS tgT b (atom P ts)
  sT hmem = A , hread tgT hmem , atS SignT (at-t (memB-of-mem _ b hmem)) refl
  sF : SatS tgF b (atom P ts)
  sF hmem = A , hread tgF hmem , boolCase mt
    (λ e → ⊥-elim (true≢false (noclash tgF tgT hmem (mem-of-memB _ b e))))
    (λ e → atS SignF (at-f e (memB-of-mem _ b hmem)) refl)
  sP : SatS tgP b (atom P ts)
  sP hmem = A , hread tgP hmem , boolCase mt (λ e → atS SignP (at-t e) refl)
    (λ e → boolCase mf (λ e' → ⊥-elim (true≢false (noclash tgP tgF hmem (mem-of-memB _ b e')))) (λ e' → atS SignP (at-z e e') refl))
  sN : SatS tgN b (atom P ts)
  sN hmem = A , hread tgN hmem , boolCase mt
    (λ e → ⊥-elim (true≢false (noclash tgN tgT hmem (mem-of-memB _ b e))))
    (λ e → boolCase mf (λ e' → atS SignN (at-f e e') refl) (λ e' → atS SignN (at-z e e') refl))

-- Promotion read backwards: P from T, N from F.
upP : (b : TBranch) (φ : QFm) → ((tgP , φ) ∈ b → one ((tgT , φ) ∷ []) b ≡ nothing) → SatS tgT b φ → SatS tgP b φ
upP b φ hs ht hmem with ht (mem-of-memB _ b (one-none {(tgT , φ) ∷ []} {b} (hs hmem) _ here))
... | v , hv , hs' = v , hv , atS SignP (to (vT v) hs') refl

upN : (b : TBranch) (φ : QFm) → ((tgN , φ) ∈ b → one ((tgF , φ) ∷ []) b ≡ nothing) → SatS tgF b φ → SatS tgN b φ
upN b φ hs hf hmem with hf (mem-of-memB _ b (one-none {(tgF , φ) ∷ []} {b} (hs hmem) _ here))
... | v , hv , hs' = v , hv , atS SignN (to (vF v) hs') refl

le-of-add-le-l : {a b c : ℕ} → a + b ≤ c → a ≤ c
le-of-add-le-l {a} {b} h = ≤-trans (≤-+-r a b) h
le-of-add-le-r : {a b c : ℕ} → a + b ≤ c → b ≤ c
le-of-add-le-r {a} {b} h = ≤-trans (≤-+-l a b) h

-- A node of the branch, as a membership proof from a Boolean.
mb : (b : TBranch) (nd : TNode) → memB nd b ≡ true → nd ∈ b
mb b nd = mem-of-memB nd b

-- EVERY NODE OF AN OPEN SATURATED BRANCH IS SATISFIED in the term model — by recursion on the size of the formula,
-- each compound read backwards through its rule.
sat-saturated : (d2 : Bool) (b : TBranch) → closedB b ≡ false → ((nd : TNode) → nd ∈ b → expand d2 nd b ≡ nothing) → Delta2Sat b →
  (n : ℕ) (φ : QFm) → size φ ≤ n → closedAt 0 φ ≡ true → SatAll b φ
sat-saturated d2 b hopen hsat hδ₂ n (atom P ts) _ hc = sat-atom b hopen P ts hc
sat-saturated d2 b hopen hsat hδ₂ zero (neg _) () _
sat-saturated d2 b hopen hsat hδ₂ zero (conj _ _) () _
sat-saturated d2 b hopen hsat hδ₂ zero (disj _ _) () _
sat-saturated d2 b hopen hsat hδ₂ zero (imp _ _) () _
sat-saturated d2 b hopen hsat hδ₂ zero (qall _) () _
sat-saturated d2 b hopen hsat hδ₂ zero (qex _) () _
sat-saturated d2 b hopen hsat hδ₂ (suc n) (neg φ) (s≤s hs) hc =
  ht , hf , upP b (neg φ) (λ hm → hsat _ hm) ht , upN b (neg φ) (λ hm → hsat _ hm) hf
  where
  ih = sat-saturated d2 b hopen hsat hδ₂ n φ hs hc
  ht : SatS tgT b (neg φ)
  ht hmem with fst (snd ih) (mb b _ (one-none {(tgF , φ) ∷ []} {b} (hsat _ hmem) _ here))
  ... | u , hu , hs' = znot u , (u , hu , refl) , atS SignT (cong znot (to (vF u) hs')) refl
  hf : SatS tgF b (neg φ)
  hf hmem with fst (snd (snd ih)) (mb b _ (one-none {(tgP , φ) ∷ []} {b} (hsat _ hmem) _ here))
  ... | u , hu , hs' = znot u , (u , hu , refl) , atS SignF (znot-weak u (to (vP u) hs')) refl
sat-saturated d2 b hopen hsat hδ₂ (suc n) (conj φ ψ) (s≤s hs) hc =
  ht , hf , upP b (conj φ ψ) (λ hm → hsat _ hm) ht , upN b (conj φ ψ) (λ hm → hsat _ hm) hf
  where
  ih1 = sat-saturated d2 b hopen hsat hδ₂ n φ (le-of-add-le-l hs) (fst (andT _ _ hc))
  ih2 = sat-saturated d2 b hopen hsat hδ₂ n ψ (le-of-add-le-r {size φ} hs) (snd (andT (closedAt 0 φ) _ hc))
  ht : SatS tgT b (conj φ ψ)
  ht hmem with fst ih1 (mb b _ (one-none {(tgT , φ) ∷ (tgT , ψ) ∷ []} {b} (hsat _ hmem) _ here))
             | fst ih2 (mb b _ (one-none {(tgT , φ) ∷ (tgT , ψ) ∷ []} {b} (hsat _ hmem) _ (there here)))
  ... | u , hu , hsu | w , hw , hsw = zand u w , (u , w , hu , hw , refl) , atS SignT (cong₂ zand (to (vT u) hsu) (to (vT w) hsw)) refl
  hf : SatS tgF b (conj φ ψ)
  hf hmem with two-none {tgN , φ} {tgN , ψ} {b} (hsat _ hmem)
  ... | inl h1 with snd (snd (snd ih1)) (mb b _ h1) | total-term b (termρ b) ψ []
  ...   | u , hu , hsu | w , hw = zand u w , (u , w , hu , hw , refl) , atS SignF (zand-weak-l u w (to (vN u) hsu)) refl
  hf hmem | inr h2 with snd (snd (snd ih2)) (mb b _ h2) | total-term b (termρ b) φ []
  ...   | w , hw , hsw | u , hu = zand u w , (u , w , hu , hw , refl) , atS SignF (zand-weak-r u w (to (vN w) hsw)) refl
sat-saturated d2 b hopen hsat hδ₂ (suc n) (disj φ ψ) (s≤s hs) hc =
  ht , hf , upP b (disj φ ψ) (λ hm → hsat _ hm) ht , upN b (disj φ ψ) (λ hm → hsat _ hm) hf
  where
  ih1 = sat-saturated d2 b hopen hsat hδ₂ n φ (le-of-add-le-l hs) (fst (andT _ _ hc))
  ih2 = sat-saturated d2 b hopen hsat hδ₂ n ψ (le-of-add-le-r {size φ} hs) (snd (andT (closedAt 0 φ) _ hc))
  ht : SatS tgT b (disj φ ψ)
  ht hmem with two-none {tgT , φ} {tgT , ψ} {b} (hsat _ hmem)
  ... | inl h1 with fst ih1 (mb b _ h1) | total-term b (termρ b) ψ []
  ...   | u , hu , hsu | w , hw = zor u w , (u , w , hu , hw , refl) , atS SignT (trans (cong (λ x → zor x w) (to (vT u) hsu)) (zor-T-l w)) refl
  ht hmem | inr h2 with fst ih2 (mb b _ h2) | total-term b (termρ b) φ []
  ...   | w , hw , hsw | u , hu = zor u w , (u , w , hu , hw , refl) , atS SignT (trans (cong (zor u) (to (vT w) hsw)) (zor-T-r u)) refl
  hf : SatS tgF b (disj φ ψ)
  hf hmem with snd (snd (snd ih1)) (mb b _ (one-none {(tgN , φ) ∷ (tgN , ψ) ∷ []} {b} (hsat _ hmem) _ here))
             | snd (snd (snd ih2)) (mb b _ (one-none {(tgN , φ) ∷ (tgN , ψ) ∷ []} {b} (hsat _ hmem) _ (there here)))
  ... | u , hu , hsu | w , hw , hsw = zor u w , (u , w , hu , hw , refl) , atS SignF (zor-weak u w (to (vN u) hsu) (to (vN w) hsw)) refl
sat-saturated d2 b hopen hsat hδ₂ (suc n) (imp φ ψ) (s≤s hs) hc =
  ht , hf , upP b (imp φ ψ) (λ hm → hsat _ hm) ht , upN b (imp φ ψ) (λ hm → hsat _ hm) hf
  where
  ih1 = sat-saturated d2 b hopen hsat hδ₂ n φ (le-of-add-le-l hs) (fst (andT _ _ hc))
  ih2 = sat-saturated d2 b hopen hsat hδ₂ n ψ (le-of-add-le-r {size φ} hs) (snd (andT (closedAt 0 φ) _ hc))
  ht : SatS tgT b (imp φ ψ)
  ht hmem with two-none {tgF , φ} {tgT , ψ} {b} (hsat _ hmem)
  ... | inl h1 with fst (snd ih1) (mb b _ h1) | total-term b (termρ b) ψ []
  ...   | u , hu , hsu | w , hw = zimp u w , (u , w , hu , hw , refl) , atS SignT (trans (cong (λ x → zimp x w) (to (vF u) hsu)) (zimp-F-l w)) refl
  ht hmem | inr h2 with fst ih2 (mb b _ h2) | total-term b (termρ b) φ []
  ...   | w , hw , hsw | u , hu = zimp u w , (u , w , hu , hw , refl) , atS SignT (trans (cong (zimp u) (to (vT w) hsw)) (zimp-T-r u)) refl
  hf : SatS tgF b (imp φ ψ)
  hf hmem with fst (snd (snd ih1)) (mb b _ (one-none {(tgP , φ) ∷ (tgN , ψ) ∷ []} {b} (hsat _ hmem) _ here))
             | snd (snd (snd ih2)) (mb b _ (one-none {(tgP , φ) ∷ (tgN , ψ) ∷ []} {b} (hsat _ hmem) _ (there here)))
  ... | u , hu , hsu | w , hw , hsw = zimp u w , (u , w , hu , hw , refl) , atS SignF (zimp-weak u w (to (vP u) hsu) (to (vN w) hsw)) refl
sat-saturated d2 b hopen hsat hδ₂ (suc n) (qall φ) (s≤s hsn) hc =
  ht , hf , upP b (qall φ) (λ hm → hsat _ hm) ht , upN b (qall φ) (λ hm → hsat _ hm) hf
  where
  inst-ih : (c : ℕ) → SatAll b (inst c 0 φ)
  inst-ih c = sat-saturated d2 b hopen hsat hδ₂ n (inst c 0 φ) (subst (λ m → m ≤ n) (sym (size-inst c φ 0)) hsn) (closed-inst c φ 0 hc)
  at-norm : (a : ℕ) (v : V) → Holds (termI b) (termρ b) (termd b) (a ∷ []) φ v ↔ Holds (termI b) (termρ b) (termd b) (norm b a ∷ []) φ v
  at-norm a v = holds-norm b φ (termρ b) (termρ b) (termρ-norm b) (termd b) (termd b) (termd-norm b) (a ∷ []) (norm b a ∷ []) refl v
  ht : SatS tgT b (qall φ)
  ht hmem = T , (mk↔ (λ _ → hall) (λ _ → refl) , inl refl) , refl
    where
    hall : (a : ℕ) → Holds (termI b) (termρ b) (termd b) (a ∷ []) φ T
    hall a with fst (inst-ih (norm b a)) (mb b _ (firstNew-none tgT φ b (candidates b) (gammaT-none {φ} {b} (hsat _ hmem)) (norm b a) (norm-mem b a)))
    ... | u , hu , hsu = from (at-norm a T)
          (subst (λ x → Holds (termI b) (termρ b) (termd b) (x ∷ []) φ T) (norm-norm b a)
            (to (holds-inst (termI b) (termρ b) (termd b) (norm b a) φ [] T 0) (subst (Holds (termI b) (termρ b) (termd b) [] (inst (norm b a) 0 φ)) (to (vT u) hsu) hu)))
  hf : SatS tgF b (qall φ)
  hf hmem with hδ₂ φ hmem
  ... | c , hcm with snd (snd (snd (inst-ih c))) hcm
  ...   | w , hw , hsw = F , (mk↔ (λ ()) (λ hall → ⊥-elim (hwT (holds-det (termI b) (termρ b) (termd b) (inst c 0 φ) [] w T hw
                               (from (holds-inst (termI b) (termρ b) (termd b) c φ [] T 0) (hall (termρ b c)))))) , inr refl) , refl
    where
    hwT : ¬ (w ≡ T)
    hwT = to (vN-neq w) (to (vN w) hsw)
sat-saturated d2 b hopen hsat hδ₂ (suc n) (qex φ) (s≤s hsn) hc =
  ht , hf , upP b (qex φ) (λ hm → hsat _ hm) ht , upN b (qex φ) (λ hm → hsat _ hm) hf
  where
  inst-ih : (c : ℕ) → SatAll b (inst c 0 φ)
  inst-ih c = sat-saturated d2 b hopen hsat hδ₂ n (inst c 0 φ) (subst (λ m → m ≤ n) (sym (size-inst c φ 0)) hsn) (closed-inst c φ 0 hc)
  at-norm : (a : ℕ) (v : V) → Holds (termI b) (termρ b) (termd b) (a ∷ []) φ v ↔ Holds (termI b) (termρ b) (termd b) (norm b a ∷ []) φ v
  at-norm a v = holds-norm b φ (termρ b) (termρ b) (termρ-norm b) (termd b) (termd b) (termd-norm b) (a ∷ []) (norm b a ∷ []) refl v
  ht : SatS tgT b (qex φ)
  ht hmem with deltaT-none {φ} {b} (hsat _ hmem)
  ... | c , hcm with fst (inst-ih c) (mb b _ hcm)
  ...   | u , hu , hsu = T , (mk↔ (λ _ → termρ b c , to (holds-inst (termI b) (termρ b) (termd b) c φ [] T 0)
                               (subst (Holds (termI b) (termρ b) (termd b) [] (inst c 0 φ)) (to (vT u) hsu) hu)) (λ _ → refl) , inl refl) , refl
  hf : SatS tgF b (qex φ)
  hf hmem = F , (mk↔ (λ ()) noW , inr refl) , refl
    where
    noW : Σ ℕ (λ a → Holds (termI b) (termρ b) (termd b) (a ∷ []) φ T) → F ≡ T
    noW (a , ha) with snd (snd (snd (inst-ih (norm b a)))) (mb b _ (firstNew-none tgN φ b (candidates b) (gammaF-none {φ} {b} (hsat _ hmem)) (norm b a) (norm-mem b a)))
    ... | w , hw , hsw = ⊥-elim (to (vN-neq w) (to (vN w) hsw) (holds-det (termI b) (termρ b) (termd b) φ (norm b a ∷ []) w T
          (subst (λ x → Holds (termI b) (termρ b) (termd b) (x ∷ []) φ w) (norm-norm b a)
            (to (holds-inst (termI b) (termρ b) (termd b) (norm b a) φ [] w 0) hw))
          (to (at-norm a T) ha)))

------------------------------------------------------------------------
-- From a stuck run to its open saturated branch

memT-append-right : {x : TNode} (l : List TNode) {r : List TNode} → x ∈ r → x ∈ (l ++ r)
memT-append-right [] h = h
memT-append-right (y ∷ l) h = there (memT-append-right l h)

memBr-append-split : {x : TBranch} (l : List TBranch) {r : List TBranch} → x ∈ (l ++ r) → (x ∈ l) ⊎ (x ∈ r)
memBr-append-split [] h = inr h
memBr-append-split (y ∷ l) here = inl here
memBr-append-split (y ∷ l) (there h) with memBr-append-split l h
... | inl hl = inl (there hl)
... | inr hr = inr hr

Ext : TBranch → List TBranch → Set
Ext b succs = (s : TBranch) → s ∈ succs → (x : TNode) → x ∈ b → x ∈ s

one-ext : {ns : List TNode} {b : TBranch} {succs : List TBranch} → one ns b ≡ just succs → Ext b succs
one-ext {ns} {b} h s hs x hx with one-sound {ns} {b} h
one-ext {ns} {b} h .(ns ++ b) here x hx | refl = memT-append-right ns hx
one-ext {ns} {b} h s (there ()) x hx | refl

single-ext : {y : TNode} {b : TBranch} {succs : List TBranch} → succs ≡ ((y ∷ b) ∷ []) → Ext b succs
single-ext refl _ here x hx = there hx
single-ext refl _ (there ()) x hx

two-ext : {n1 n2 : TNode} {b : TBranch} {succs : List TBranch} → two n1 n2 b ≡ just succs → Ext b succs
two-ext {n1} {n2} {b} h s hs x hx with two-sound {n1} {n2} {b} h
two-ext h _ here x hx | refl = there hx
two-ext h _ (there here) x hx | refl = there hx
two-ext h _ (there (there ())) x hx | refl

-- A STEP ONLY ADDS: every node of the branch is on every successor.
expand-extends : (d2 : Bool) (nd : TNode) (b : TBranch) (succs : List TBranch) → expand d2 nd b ≡ just succs → Ext b succs
expand-extends d2 (tgT , atom _ _) b succs ()
expand-extends d2 (tgT , neg φ) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgT , conj φ ψ) b succs h = one-ext {(tgT , φ) ∷ (tgT , ψ) ∷ []} {b} h
expand-extends d2 (tgT , disj φ ψ) b succs h = two-ext {tgT , φ} {tgT , ψ} {b} h
expand-extends d2 (tgT , imp φ ψ) b succs h = two-ext {tgF , φ} {tgT , ψ} {b} h
expand-extends d2 (tgT , qall φ) b succs h = single-ext (snd (gammaT-sound {φ} {b} h))
expand-extends d2 (tgT , qex φ) b succs h = single-ext (deltaT-sound {φ} {b} h)
expand-extends d2 (tgF , atom _ _) b succs ()
expand-extends d2 (tgF , neg φ) b succs h = one-ext {(tgP , φ) ∷ []} {b} h
expand-extends d2 (tgF , conj φ ψ) b succs h = two-ext {tgN , φ} {tgN , ψ} {b} h
expand-extends d2 (tgF , disj φ ψ) b succs h = one-ext {(tgN , φ) ∷ (tgN , ψ) ∷ []} {b} h
expand-extends d2 (tgF , imp φ ψ) b succs h = one-ext {(tgP , φ) ∷ (tgN , ψ) ∷ []} {b} h
expand-extends d2 (tgF , qall φ) b succs h = allF d2 h
  where
  allF : (d2' : Bool) → (if d2' then delta2 φ b else nothing) ≡ just succs → Ext b succs
  allF false ()
  allF true h' = single-ext (delta2-sound {φ} {b} h')
expand-extends d2 (tgF , qex φ) b succs h = single-ext (snd (gammaF-sound {φ} {b} h))
expand-extends d2 (tgP , atom _ _) b succs ()
expand-extends d2 (tgP , φ@(neg _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgP , φ@(conj _ _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgP , φ@(disj _ _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgP , φ@(imp _ _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgP , φ@(qall _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgP , φ@(qex _)) b succs h = one-ext {(tgT , φ) ∷ []} {b} h
expand-extends d2 (tgN , atom _ _) b succs ()
expand-extends d2 (tgN , φ@(neg _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgN , φ@(conj _ _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgN , φ@(disj _ _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgN , φ@(imp _ _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgN , φ@(qall _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h
expand-extends d2 (tgN , φ@(qex _)) b succs h = one-ext {(tgF , φ) ∷ []} {b} h

pick-extends : (d2 : Bool) (scan b : TBranch) (succs : List TBranch) → pick d2 scan b ≡ just succs → Ext b succs
pick-extends d2 [] b succs ()
pick-extends d2 (nd ∷ r) b succs h with expand d2 nd b in hexp
... | just s' with h
...   | refl = expand-extends d2 nd b s' hexp
pick-extends d2 (nd ∷ r) b succs h | nothing = pick-extends d2 r b succs h

pick-none : (d2 : Bool) (scan b : TBranch) → pick d2 scan b ≡ nothing → (nd : TNode) → nd ∈ scan → expand d2 nd b ≡ nothing
pick-none d2 [] b _ nd ()
pick-none d2 (nd' ∷ r) b h nd hnd with expand d2 nd' b in hexp
pick-none d2 (nd' ∷ r) b () nd hnd | just _
pick-none d2 (nd' ∷ r) b h .nd' here | nothing = hexp
pick-none d2 (nd' ∷ r) b h nd (there hnd') | nothing = pick-none d2 r b h nd hnd'

Exposed : Bool → List TBranch → Set
Exposed d2 bs = Σ TBranch (λ b → (closedB b ≡ false) × ((nd : TNode) → nd ∈ b → expand d2 nd b ≡ nothing) ×
  Σ TBranch (λ b0 → (b0 ∈ bs) × ((x : TNode) → x ∈ b0 → x ∈ b)))

-- A STUCK RUN EXPOSES ITS BRANCH: open, saturated, and extending one of the branches the run started from.
stuck-branch : (d2 : Bool) (fuel : ℕ) (bs : List TBranch) → search d2 fuel bs ≡ stuck → Exposed d2 bs
stuck-branch d2 zero [] ()
stuck-branch d2 (suc _) [] ()
stuck-branch d2 zero (_ ∷ _) ()
stuck-branch d2 (suc f) (b0 ∷ rest) h with closedB b0 in hc
... | true with stuck-branch d2 f rest h
...   | b , hopen , hsat , b1 , hb1 , hsub = b , hopen , hsat , b1 , there hb1 , hsub
stuck-branch d2 (suc f) (b0 ∷ rest) h | false with pick d2 (revB b0) b0 in hp
... | just succs with stuck-branch d2 f (succs ++ rest) h
...   | b , hopen , hsat , b1 , hb1 , hsub with memBr-append-split succs hb1
...     | inl hl = b , hopen , hsat , b0 , here , (λ x hx → hsub x (pick-extends d2 (revB b0) b0 succs hp b1 hl x hx))
...     | inr hr = b , hopen , hsat , b1 , there hr , hsub
stuck-branch d2 (suc f) (b0 ∷ rest) h | false | nothing =
  b0 , hc , (λ nd hnd → pick-none d2 (revB b0) b0 hp nd (mem-revB-of-mem hnd)) , b0 , here , (λ _ hx → hx)

------------------------------------------------------------------------
-- The theorem

mem-tagAll : (Γ : List QFm) (γ : QFm) → γ ∈ Γ → (tgT , γ) ∈ tagAll Γ
mem-tagAll (.γ ∷ r) γ here = here
mem-tagAll (γ' ∷ r) γ (there h) = there (mem-tagAll r γ h)

Refutes : List QFm → QFm → (ℕ → List ℕ → V) → ℕ → (ℕ → ℕ) → Set
Refutes Γ φ I d ρ = ((ρ' : ℕ → ℕ) → Total I ρ' d) × ((γ : QFm) → γ ∈ Γ → Holds I ρ d [] γ T) × ¬ Holds I ρ d [] φ T

-- THE HINTIKKA LEMMA: an open saturated branch extending Γ ⊢ φ, with its δ₂ clause discharged, refutes the sequent:
-- a total finite model makes every premise T and the conclusion not T.
countermodel-of-saturated : (d2 : Bool) (Γ : List QFm) (φ : QFm) (b : TBranch) → closedB b ≡ false →
  ((nd : TNode) → nd ∈ b → expand d2 nd b ≡ nothing) → Delta2Sat b → ((x : TNode) → x ∈ initBranch Γ φ → x ∈ b) →
  ((γ : QFm) → γ ∈ Γ → closedAt 0 γ ≡ true) → closedAt 0 φ ≡ true → Refutes Γ φ (termI b) (termd b) (termρ b)
countermodel-of-saturated d2 Γ φ b hopen hsat hδ₂ hsub hΓc hφc = total-term b , prem , concl
  where
  prem : (γ : QFm) → γ ∈ Γ → Holds (termI b) (termρ b) (termd b) [] γ T
  prem γ hγ with fst (sat-saturated d2 b hopen hsat hδ₂ (size γ) γ ≤-refl (hΓc γ hγ)) (hsub _ (there (mem-tagAll Γ γ hγ)))
  ... | v , hv , hs = subst (Holds (termI b) (termρ b) (termd b) [] γ) (to (vT v) hs) hv
  concl : ¬ Holds (termI b) (termρ b) (termd b) [] φ T
  concl hT with snd (snd (snd (sat-saturated d2 b hopen hsat hδ₂ (size φ) φ ≤-refl hφc))) (hsub _ here)
  ... | w , hw , hs = to (vN-neq w) (to (vN w) hs) (holds-det (termI b) (termρ b) (termd b) φ [] w T hw hT)

-- A STUCK RUN WITH δ₂ IS A COUNTERMODEL, for closed Γ and φ.
stuck-refutes : (Γ : List QFm) (φ : QFm) (fuel : ℕ) → search true fuel (initBranch Γ φ ∷ []) ≡ stuck →
  ((γ : QFm) → γ ∈ Γ → closedAt 0 γ ≡ true) → closedAt 0 φ ≡ true →
  Σ (ℕ → List ℕ → V) (λ I → Σ ℕ (λ d → Σ (ℕ → ℕ) (λ ρ → Refutes Γ φ I d ρ)))
stuck-refutes Γ φ fuel h hΓc hφc with stuck-branch true fuel (initBranch Γ φ ∷ []) h
... | b , hopen , hsat , .(initBranch Γ φ) , here , hsub =
  termI b , termd b , termρ b , countermodel-of-saturated true Γ φ b hopen hsat (delta2Sat-of-sat b hsat) hsub hΓc hφc
... | b , hopen , hsat , b0 , there () , hsub

-- SOUNDNESS AND THIS HALF OF COMPLETENESS, FACE TO FACE: with δ₂, a closed run proves the sequent under the
-- classical hypothesis; a stuck run refutes it with no hypothesis at all.
closed-or-stuck-decides : {α : Set} (Γ : List QFm) (φ : QFm) (fuel : ℕ) →
  ((γ : QFm) → γ ∈ Γ → closedAt 0 γ ≡ true) → closedAt 0 φ ≡ true →
  (search true fuel (initBranch Γ φ ∷ []) ≡ closed → (I : ℕ → List α → V) (d : α) → ((ρ : ℕ → α) → Total I ρ d) → Delta2Step I d →
     (ρ : ℕ → α) → ((γ : QFm) → γ ∈ Γ → Holds I ρ d [] γ T) → Holds I ρ d [] φ T) ×
  (search true fuel (initBranch Γ φ ∷ []) ≡ stuck → Σ (ℕ → List ℕ → V) (λ I → Σ ℕ (λ d → Σ (ℕ → ℕ) (λ ρ → Refutes Γ φ I d ρ))))
closed-or-stuck-decides Γ φ fuel hΓc hφc =
  (λ h I d htot hδ ρ hΓ → entails-of-closed Γ φ true fuel h I d htot (λ _ → hδ) ρ hΓ) ,
  (λ h → stuck-refutes Γ φ fuel h hΓc hφc)
