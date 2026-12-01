-- Q.QZ21R2 — the data ring of Q(√2): pairs of integers (a, b) read a + b·√2 over Q.R2's field r2. Twin of
-- ../ZTL/lean/QZ21R2.lean (Logik1, 2026-11-29). root2-sq: √2·√2 is the integer 2 read into Q(√2) (computed); zr2 =
-- Q.QZ21.ext over the integers; zr2-nat-ne: a natural number that is not 0 is not zero in Q(√2); r2le: the order of
-- Q(√2) as a computation. Q.QZ21's DRing lives in the module (F I l hn), so zr2 takes the index list and its
-- no-duplicates proof (Lean's does not need them). --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ21R2 where

open import Prelude.Base
open import Prelude.List
open import Q.OF using (OF)
open import Q.Canon using (QC; normI; mk')
open import Q.Born using (NoDup)
open import Q.QLat using (qInv)
open import Q.Ext2 using (E2)
import Q.Ext2
open import Q.RatQ using (qOF)
open import Q.R2 using (r2; r2Inv; root2; r2-nontrivial; dleQ; eqE2; eqE2-sound)
import Q.QZ18 as Z18
import Q.QZ21 as Z21

r2-one-ne : ¬ (OF.one r2 ≡ OF.zer r2)
r2-one-ne e = r2-nontrivial (sym e)

-- the order of Q(√2), as a computation
r2le : (x y : E2 QC) → Dec (OF.le r2 x y)
r2le x y = Q.Ext2.WithDec.posDec qOF dleQ (Q.Ext2.eadd qOF y (Q.Ext2.eneg qOF x))

module _ (l : List ℕ) (hn : NoDup r2 l) where
  opaque
    unfolding normI mk'
    b-root2 : eqE2 (OF.mul r2 root2 root2) (Z18.zi r2 r2Inv l hn (2 , 0)) ≡ true
    b-root2 = refl

  -- √2·√2 is the integer 2, read into Q(√2)
  root2-sq : OF.mul r2 root2 root2 ≡ Z21.DRing.h (Z21.z2Ring r2 r2Inv l hn) (2 , 0)
  root2-sq = eqE2-sound (OF.mul r2 root2 root2) (Z18.zi r2 r2Inv l hn (2 , 0)) b-root2

  -- Z[√2] as data for Q(√2)
  zr2 : Z21.DRing r2 r2Inv l hn (Z18.Z2 × Z18.Z2)
  zr2 = Z21.ext r2 r2Inv l hn (Z21.z2Ring r2 r2Inv l hn) (2 , 0) root2 root2-sq

  -- a natural number that is not 0 is not zero in Q(√2)
  zr2-nat-ne : (k : ℕ) → ¬ (k ≡ 0) → ¬ (Z21.DRing.h zr2 ((k , 0) , (0 , 0)) ≡ OF.zer r2)
  zr2-nat-ne k hk e = Z18.nat-ne-zero r2 r2Inv l hn r2-one-ne k hk
    (trans (sym (Z21.ext-h-nat r2 r2Inv l hn (2 , 0) root2 root2-sq k)) e)
