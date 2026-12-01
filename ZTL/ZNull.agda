-- ZTL.ZNull — SQL's NULL, related to ZTL's own atoms and signs only (the Lean file's PURE BRANCH of 2026-11-22: the
-- lazy-register embedding and the WHERE-agreement items were removed there, and are not ported). The comparison with
-- NULL is the mark atom — the SAME atom IEEE's == landed on in ZNaN; the boundaries are the four signs (WHERE = SignT,
-- CHECK = SignP, IS TRUE / FALSE / NOT TRUE / NOT FALSE = T / F / N / P, IS UNKNOWN = the mark test); SQL has two
-- boundaries with opposite defaults, ZTL one (the mark falls to F, never to T); and SQL's two equalities (NULL = NULL is
-- UNKNOWN, NULL IS NOT DISTINCT FROM NULL is TRUE) against ZTL's one, which withholds. Twin of ../ZTL/lean/ZNull.lean.
module ZTL.ZNull where

open import Prelude.Base
open import Prelude.Int
open import ZTL.Values
open import ZTL.TableauCert using (SignT; SignF; SignN; SignP)
open import ZTL.ZNaN

data Tv : Set where
  tt ff un : Tv

sqlNot : Tv → Tv
sqlNot tt = ff
sqlNot ff = tt
sqlNot un = un

sqlAnd sqlOr : Tv → Tv → Tv
sqlAnd tt tt = tt
sqlAnd tt ff = ff
sqlAnd tt un = un
sqlAnd ff tt = ff
sqlAnd ff ff = ff
sqlAnd ff un = ff
sqlAnd un tt = un
sqlAnd un ff = ff
sqlAnd un un = un
sqlOr tt tt = tt
sqlOr tt ff = tt
sqlOr tt un = tt
sqlOr ff tt = tt
sqlOr ff ff = ff
sqlOr ff un = un
sqlOr un tt = tt
sqlOr un ff = un
sqlOr un un = un

toV : Tv → V
toV tt = T
toV ff = F
toV un = Z

-- The expression layer is not the greedy register: the signature cell.
not-the-greedy-register : (toV (sqlNot (sqlNot un)) ≡ Z) × (znot (znot Z) ≡ T)
not-the-greedy-register = refl , refl

data Dv : Set where
  v : ℤ → Dv
  null : Dv

embD : Dv → ZQ
embD (v a) = val a
embD null = mark

-- §8.2 <comparison predicate>: UNKNOWN if either operand is the null value.
sqlCmp : (Ord3 → Tv) → Dv → Dv → Tv
sqlCmp f (v a) (v b) = f (cmp3 a b)
sqlCmp f (v _) null = un
sqlCmp f null (v _) = un
sqlCmp f null null = un

eqT ltT geT : Ord3 → Tv
eqT lt = ff
eqT eq = tt
eqT gt = ff
ltT lt = tt
ltT eq = ff
ltT gt = ff
geT lt = ff
geT eq = tt
geT gt = tt

sqlEq sqlLt sqlGe : Dv → Dv → Tv
sqlEq = sqlCmp eqT
sqlLt = sqlCmp ltT
sqlGe = sqlCmp geT

-- SQL's = and IEEE's == land on ONE ZTL atom.
eq-atom : (x y : Dv) → toV (sqlEq x y) ≡ zeq (embD x) (embD y)
eq-atom (v a) (v b) with cmp3 a b
... | lt = refl
... | eq = refl
... | gt = refl
eq-atom (v _) null = refl
eq-atom null (v _) = refl
eq-atom null null = refl

lt-atom : (x y : Dv) → toV (sqlLt x y) ≡ zlt (embD x) (embD y)
lt-atom (v a) (v b) with cmp3 a b
... | lt = refl
... | eq = refl
... | gt = refl
lt-atom (v _) null = refl
lt-atom null (v _) = refl
lt-atom null null = refl

-- "NULL = NULL is not true".
null-eq-null : sqlEq null null ≡ un
null-eq-null = refl

------------------------------------------------------------------------
-- The boundaries are the four signs

whereKeeps checkPasses isTrue isFalse isUnknown isNotTrue isNotFalse isNotUnknown : Tv → Bool
whereKeeps tt = true
whereKeeps ff = false
whereKeeps un = false
checkPasses tt = true
checkPasses ff = false
checkPasses un = true
isTrue tt = true
isTrue ff = false
isTrue un = false
isFalse tt = false
isFalse ff = true
isFalse un = false
isUnknown tt = false
isUnknown ff = false
isUnknown un = true
isNotTrue tt = false
isNotTrue ff = true
isNotTrue un = true
isNotFalse tt = true
isNotFalse ff = false
isNotFalse un = true
isNotUnknown tt = true
isNotUnknown ff = true
isNotUnknown un = false

-- One checker for all eight boundary theorems.
onTv : (p q : Tv → Bool) → p tt ≡ q tt → p ff ≡ q ff → p un ≡ q un → (x : Tv) → p x ≡ q x
onTv p q a b c tt = a
onTv p q a b c ff = b
onTv p q a b c un = c

where-signT : (p : Tv) → whereKeeps p ≡ SignT (toV p)
where-signT = onTv whereKeeps (λ p → SignT (toV p)) refl refl refl
check-signP : (p : Tv) → checkPasses p ≡ SignP (toV p)
check-signP = onTv checkPasses (λ p → SignP (toV p)) refl refl refl
isTrue-signT : (p : Tv) → isTrue p ≡ SignT (toV p)
isTrue-signT = onTv isTrue (λ p → SignT (toV p)) refl refl refl
isFalse-signF : (p : Tv) → isFalse p ≡ SignF (toV p)
isFalse-signF = onTv isFalse (λ p → SignF (toV p)) refl refl refl
isNotTrue-signN : (p : Tv) → isNotTrue p ≡ SignN (toV p)
isNotTrue-signN = onTv isNotTrue (λ p → SignN (toV p)) refl refl refl
isNotFalse-signP : (p : Tv) → isNotFalse p ≡ SignP (toV p)
isNotFalse-signP = onTv isNotFalse (λ p → SignP (toV p)) refl refl refl
-- IS UNKNOWN is the mark test.
isUnknown-isZ : (p : Tv) → isUnknown p ≡ SignT (isZ (toV p))
isUnknown-isZ = onTv isUnknown (λ p → SignT (isZ (toV p))) refl refl refl
isNotUnknown-isZ : (p : Tv) → isNotUnknown p ≡ not (SignT (isZ (toV p)))
isNotUnknown-isZ = onTv isNotUnknown (λ p → not (SignT (isZ (toV p)))) refl refl refl

------------------------------------------------------------------------
-- Two boundaries, opposite defaults

-- WHERE drops x < NULL and x >= NULL alike…
where-both-polarities : (x : Dv) → (whereKeeps (sqlLt x null) ≡ false) × (whereKeeps (sqlGe x null) ≡ false)
where-both-polarities (v _) = refl , refl
where-both-polarities null = refl , refl

-- …and a CHECK constraint PASSES both.
check-both-polarities : (x : Dv) → (checkPasses (sqlLt x null) ≡ true) × (checkPasses (sqlGe x null) ≡ true)
check-both-polarities (v _) = refl , refl
check-both-polarities null = refl , refl

-- ZTL'S COLLAPSE IS WHERE'S, NEVER CHECK'S.
collapse-is-where : (SignT (znot Z) ≡ false) × (SignT (zand T Z) ≡ false) × (SignT (zor F Z) ≡ false) × (SignP (zand T Z) ≡ false)
collapse-is-where = refl , refl , refl , refl

------------------------------------------------------------------------
-- Negation-normal conditions (the reading kept by the Lean file)

data Cond : Set where
  lit nlit : V → Cond
  cand cor : Cond → Cond → Cond

evalG : Cond → V
evalG (lit a) = a
evalG (nlit a) = znot a
evalG (cand c d) = zand (evalG c) (evalG d)
evalG (cor c d) = zor (evalG c) (evalG d)

signT-zand : (a b : V) → SignT (zand a b) ≡ (SignT a && SignT b)
signT-zand T T = refl
signT-zand T F = refl
signT-zand T Z = refl
signT-zand F T = refl
signT-zand F F = refl
signT-zand F Z = refl
signT-zand Z T = refl
signT-zand Z F = refl
signT-zand Z Z = refl

signT-zor : (a b : V) → SignT (zor a b) ≡ (SignT a || SignT b)
signT-zor T T = refl
signT-zor T F = refl
signT-zor T Z = refl
signT-zor F T = refl
signT-zor F F = refl
signT-zor F Z = refl
signT-zor Z T = refl
signT-zor Z F = refl
signT-zor Z Z = refl

-- IS NOT DISTINCT FROM: "two null values are not distinct".
sqlNotDistinct : Dv → Dv → Tv
sqlNotDistinct (v a) (v b) = eqT (cmp3 a b)
sqlNotDistinct (v _) null = ff
sqlNotDistinct null (v _) = ff
sqlNotDistinct null null = tt

-- SQL AFFIRMS THE IDENTITY OF MARKS IN ONE PREDICATE AND WITHHOLDS IT IN THE OTHER; ZTL WITHHOLDS.
two-equalities : (sqlEq null null ≡ un) × (sqlNotDistinct null null ≡ tt) × (zeq mark mark ≡ Z)
two-equalities = refl , refl , refl

-- Off the null the two SQL equalities coincide.
equalities-agree-off-null : (a b : ℤ) → sqlNotDistinct (v a) (v b) ≡ sqlEq (v a) (v b)
equalities-agree-off-null a b = refl
