-- Q.QZ19Q3 — the instance Q(√3) of Q.QZ19: the canonical rationals with a square root of three are an ordered field
-- of the kernel, with an inverse, a test for zero, min and max. Twin of ../ZTL/lean/QZ19Q3.lean (Logik2, 2026-11-28).
-- Premises: 0 ≤ 1 + 1 + 1 from the field's laws (nn3, through Q.Ext2's nn-add) and no rational squares to three
-- times a nonzero square (Q.Sqrt3.no-sqrt3). One computed line: √3·√3 = 3 (inside `opaque unfolding normI mk'`, read
-- back by Q.R2.eqE2-sound). Not here: the tower Q(√2)(√3). --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ19Q3 where

open import Prelude.Base
open import Q.OF using (OF)
open import Q.Canon using (QC; normI; mk')
open import Q.RatQ using (qOF; czero; cone; cadd; cmul)
open import Q.Born using (MinMax)
open import Q.GS using (Inv)
open import Q.QLat using (qInv)
open import Q.Sqrt3 using (no-sqrt3)
open import Q.R2 using (dleQ; eqE2; eqE2-sound)
import Q.Ext2
import Q.QZ19

-- three among the canonical rationals, as (1 + 1) + 1 — written in the syntax of the laws below (Ext2's two), so that
-- no conversion has to unfold the rational arithmetic (the Q.RatQ trap: cadd is not injective)
three : QC
three = OF.add qOF (Q.Ext2.two qOF) (OF.one qOF)

-- three is not negative: 0 ≤ 1 + 1 and 0 ≤ 1 (the laws of an ordered field); implicit arguments given
nn3 : OF.le qOF (OF.zer qOF) three
nn3 = Q.Ext2.nn-add qOF {Q.Ext2.two qOF} {OF.one qOF} (Q.Ext2.two-nonneg qOF) (Q.Ext2.zero-le-one qOF)

-- three has no root among the rationals (Q.Sqrt3), the statement carried over by congruence with explicit ends
nr3 : Q.QZ19.NoRoot qOF three nn3
nr3 x y h = no-sqrt3 x y (trans h e3)
  where
  e2 : Q.Ext2.two qOF ≡ cadd cone cone
  e2 = cong₂ cadd {OF.one qOF} {cone} {OF.one qOF} {cone} refl refl
  e-three : three ≡ cadd (cadd cone cone) cone
  e-three = cong₂ cadd {Q.Ext2.two qOF} {cadd cone cone} {OF.one qOF} {cone} e2 refl
  e3 : cmul three (OF.mul qOF y y) ≡ cmul (cadd (cadd cone cone) cone) (cmul y y)
  e3 = cong₂ cmul {three} {cadd (cadd cone cone) cone} {OF.mul qOF y y} {cmul y y} e-three refl

module W = Q.QZ19.WithDec qOF three nn3 dleQ

-- Q(√3)
r3 : OF (Q.QZ19.Ed QC)
r3 = W.extOF nr3

r3Inv : Inv r3
r3Inv = W.WithInv.extInv qInv nr3

r3mm : MinMax r3
r3mm = W.extMinMax nr3

-- √3, and 3 as a number of Q(√3)
root3 three3 : Q.QZ19.Ed QC
root3 = czero , cone
three3 = three , czero

opaque
  unfolding normI mk'

  b-sq3 : eqE2 (OF.mul r3 root3 root3) three3 ≡ true
  b-sq3 = refl

-- √3 · √3 = 3, computed
sq3 : OF.mul r3 root3 root3 ≡ three3
sq3 = eqE2-sound (OF.mul r3 root3 root3) three3 b-sq3
