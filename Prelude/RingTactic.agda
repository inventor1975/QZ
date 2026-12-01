-- Prelude.RingTactic — the macros `ring` and `ring≤`: read the goal (an equation, or an inequality, of ℕ built from
-- + , × , numerals and suc), collect the other subterms as atoms, build the two Expr's of Prelude.Ring and hand
-- `solve` (or `solve≤`) the proof `refl`. The macro only BUILDS a term; Agda then type-checks it like any other — a
-- macro that misreads the goal produces a term that does not check, never a false theorem. Reflection is allowed under
-- --safe. Atoms are compared syntactically (variables, constants, applications, numerals); two copies of one atom
-- that differ in form are taken as different atoms, which can only make `ring` fail, not lie.
module Prelude.RingTactic where

open import Prelude.Base using (ℕ; zero; suc; Σ; _,_; _×_; fst; snd)
import Prelude.Base as P
open import Prelude.Nat using (_+_; _*_; _≤_; Fin; fzero; fsuc)
import Prelude.Ring as R
open import Agda.Builtin.Reflection
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Nat using (_==_)
open import Agda.Builtin.String renaming (String to String')

private
  infixl 1 _>>=_
  _>>=_ : {A B : Set} → TC A → (A → TC B) → TC B
  m >>= f = bindTC m f

  ifB : {A : Set} → Bool → A → A → A
  ifB true a _ = a
  ifB false _ b = b

  andB : Bool → Bool → Bool
  andB true b = b
  andB false _ = false

  vArg : Term → Arg Term
  vArg t = arg (arg-info visible (modality relevant quantity-ω)) t

  mutual
    termEq : Term → Term → Bool
    termEq (var x as) (var y bs) = andB (x == y) (argsEq as bs)
    termEq (con c as) (con d bs) = andB (primQNameEquality c d) (argsEq as bs)
    termEq (def f as) (def g bs) = andB (primQNameEquality f g) (argsEq as bs)
    termEq (lit (nat m)) (lit (nat n)) = m == n
    {-# CATCHALL #-}
    termEq _ _ = false

    argsEq : List (Arg Term) → List (Arg Term) → Bool
    argsEq [] [] = true
    argsEq (arg _ a ∷ as) (arg _ b ∷ bs) = andB (termEq a b) (argsEq as bs)
    {-# CATCHALL #-}
    argsEq _ _ = false

  -- The atom table: append-only, so an index once given stays valid.
  addAtom : List Term → Term → List Term × ℕ
  addAtom [] t = (t ∷ []) , 0
  addAtom (u ∷ us) t = ifB (termEq u t) ((u ∷ us) , 0) (step (addAtom us t))
    where
    step : List Term × ℕ → List Term × ℕ
    step (us' , i) = (u ∷ us') , suc i

  finTerm : ℕ → Term
  finTerm zero = con (quote fzero) []
  finTerm (suc k) = con (quote fsuc) (vArg (finTerm k) ∷ [])

  atom : List Term → Term → List Term × Term
  atom as t with addAtom as t
  ... | as' , i = as' , con (quote R.Expr.var) (vArg (finTerm i) ∷ [])

  -- Structural on the goal's term: every recursive call is on a subterm.
  toExpr : List Term → Term → List Term × Term
  toExpr as (def f (arg i a ∷ arg j b ∷ [])) =
    ifB (primQNameEquality f (quote _+_)) (two (quote R._:+_) (toExpr as a))
      (ifB (primQNameEquality f (quote _*_)) (two (quote R._:*_) (toExpr as a))
        (atom as (def f (arg i a ∷ arg j b ∷ []))))
    where
    two : Name → List Term × Term → List Term × Term
    two c (as1 , ea) with toExpr as1 b
    ... | as2 , eb = as2 , con c (vArg ea ∷ vArg eb ∷ [])
  toExpr as (lit (nat n)) = as , con (quote R.Expr.con) (vArg (lit (nat n)) ∷ [])
  toExpr as (con c (arg i a ∷ [])) =
    ifB (primQNameEquality c (quote suc)) (one (toExpr as a)) (atom as (con c (arg i a ∷ [])))
    where
    one : List Term × Term → List Term × Term
    one (as1 , ea) = as1 , con (quote R._:+_) (vArg (con (quote R.Expr.con) (vArg (lit (nat 1)) ∷ [])) ∷ vArg ea ∷ [])
  toExpr as (con c []) =
    ifB (primQNameEquality c (quote zero)) (as , con (quote R.Expr.con) (vArg (lit (nat 0)) ∷ [])) (atom as (con c []))
  {-# CATCHALL #-}
  toExpr as t = atom as t

  listTerm : List Term → Term
  listTerm [] = con (quote P.List.[]) []
  listTerm (t ∷ ts) = con (quote P.List._∷_) (vArg t ∷ vArg (listTerm ts) ∷ [])

  -- Read both sides, then build `solver e₁ e₂ refl (envOf atoms)`.
  build : Name → Term → Term → Term → TC ⊤
  build solver hole l r with toExpr [] l
  ... | as1 , e1 with toExpr as1 r
  ...   | as2 , e2 = unify hole (def solver (vArg e1 ∷ vArg e2 ∷ vArg (con (quote P.refl) []) ∷
                                               vArg (def (quote R.envOf) (vArg (listTerm as2) ∷ [])) ∷ []))

  notGoal : String' → Term → TC ⊤
  notGoal msg goal = typeError (strErr msg ∷ termErr goal ∷ [])

  -- The goal must be l ≡ r (the four arguments of _≡_: level, type, l, r).
  ringGoal : Term → Term → TC ⊤
  ringGoal hole (def eq (_ ∷ _ ∷ arg _ l ∷ arg _ r ∷ [])) =
    ifB (primQNameEquality eq (quote P._≡_)) (build (quote R.solve) hole l r) (notGoal "ring: not an equation: " (def eq []))
  {-# CATCHALL #-}
  ringGoal hole goal = notGoal "ring: not an equation: " goal

  -- The goal must be l ≤ r.
  leGoal : Term → Term → TC ⊤
  leGoal hole (def le (arg _ l ∷ arg _ r ∷ [])) =
    ifB (primQNameEquality le (quote _≤_)) (build (quote R.solve≤) hole l r) (notGoal "ring≤: not an inequality: " (def le []))
  {-# CATCHALL #-}
  leGoal hole goal = notGoal "ring≤: not an inequality: " goal

macro
  -- Proves an equation of ℕ that holds in every commutative semiring: `proof = ring`.
  ring : Term → TC ⊤
  ring hole = inferType hole >>= ringGoal hole

  -- Proves l ≤ r when r − l is a polynomial with natural coefficients: `proof = ring≤`.
  ring≤ : Term → TC ⊤
  ring≤ hole = inferType hole >>= leGoal hole
