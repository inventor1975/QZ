-- Q.QZ19Q5 — the instance Q(√5) of Q.QZ19: the canonical rationals with a square root of five are an ordered field of
-- the kernel, with an inverse, a test for zero, min and max. Twin of ../ZTL/lean/QZ19Q5.lean (Logik2, 2026-11-29), for
-- KCBS's √5 and Hardy's optimum. Premises: 0 ≤ 1+1+1+1+1 from the field's laws (nn5) and Q.Sqrt5.no-sqrt5. One
-- computed line: √5·√5 = 5. Every step with explicit ends (Q.RatQ and Q.Sqrt5 traps: cadd is not injective).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ19Q5 where

open import Prelude.Base
open import Q.OF using (OF)
open import Q.Canon using (QC; normI; mk')
open import Q.RatQ using (qOF; czero; cone; cadd; cmul)
open import Q.Born using (MinMax)
open import Q.GS using (Inv)
open import Q.QLat using (qInv)
open import Q.Sqrt5 using (no-sqrt5)
open import Q.R2 using (dleQ; eqE2; eqE2-sound)
import Q.Ext2
import Q.QZ19

-- 2, 3, 4, 5 among the canonical rationals, in the syntax of the laws below
two3 four five : QC
two3 = OF.add qOF (Q.Ext2.two qOF) (OF.one qOF)
four = OF.add qOF two3 (OF.one qOF)
five = OF.add qOF four (OF.one qOF)

nn3 : OF.le qOF (OF.zer qOF) two3
nn3 = Q.Ext2.nn-add qOF {Q.Ext2.two qOF} {OF.one qOF} (Q.Ext2.two-nonneg qOF) (Q.Ext2.zero-le-one qOF)

nn4 : OF.le qOF (OF.zer qOF) four
nn4 = Q.Ext2.nn-add qOF {two3} {OF.one qOF} nn3 (Q.Ext2.zero-le-one qOF)

-- five is not negative: a sum of ones (the laws of an ordered field); implicit arguments given
nn5 : OF.le qOF (OF.zer qOF) five
nn5 = Q.Ext2.nn-add qOF {four} {OF.one qOF} nn4 (Q.Ext2.zero-le-one qOF)

-- the same five in the syntax of Q.Sqrt5, one step at a time with explicit ends
e2 : Q.Ext2.two qOF ≡ cadd cone cone
e2 = cong₂ cadd {OF.one qOF} {cone} {OF.one qOF} {cone} refl refl
e3 : two3 ≡ cadd (cadd cone cone) cone
e3 = cong₂ cadd {Q.Ext2.two qOF} {cadd cone cone} {OF.one qOF} {cone} e2 refl
e4 : four ≡ cadd (cadd (cadd cone cone) cone) cone
e4 = cong₂ cadd {two3} {cadd (cadd cone cone) cone} {OF.one qOF} {cone} e3 refl
e5 : five ≡ cadd (cadd (cadd (cadd cone cone) cone) cone) cone
e5 = cong₂ cadd {four} {cadd (cadd (cadd cone cone) cone) cone} {OF.one qOF} {cone} e4 refl

-- five has no root among the rationals (Q.Sqrt5)
nr5 : Q.QZ19.NoRoot qOF five nn5
nr5 x y h = no-sqrt5 x y (trans h e)
  where
  e : cmul five (OF.mul qOF y y) ≡ cmul (cadd (cadd (cadd (cadd cone cone) cone) cone) cone) (cmul y y)
  e = cong₂ cmul {five} {cadd (cadd (cadd (cadd cone cone) cone) cone) cone} {OF.mul qOF y y} {cmul y y} e5 refl

module W = Q.QZ19.WithDec qOF five nn5 dleQ

-- Q(√5)
r5 : OF (Q.QZ19.Ed QC)
r5 = W.extOF nr5

r5Inv : Inv r5
r5Inv = W.WithInv.extInv qInv nr5

r5mm : MinMax r5
r5mm = W.extMinMax nr5

-- √5, and 5 as a number of Q(√5)
root5 five5 : Q.QZ19.Ed QC
root5 = czero , cone
five5 = five , czero

opaque
  unfolding normI mk'

  b-sq5 : eqE2 (OF.mul r5 root5 root5) five5 ≡ true
  b-sq5 = refl

-- √5 · √5 = 5, computed
sq5 : OF.mul r5 root5 root5 ≡ five5
sq5 = eqE2-sound (OF.mul r5 root5 root5) five5 b-sq5
