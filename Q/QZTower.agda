-- Q.QZTower — a number of negative norm has no square root in F[√d], so the tower of Q.QZ19 can be climbed: the first
-- two-storey field Q(√5)(√g), g = (√5 − 1)/2. Twin of ../ZTL/lean/QZTower.lean (Logik2, 2026-11-29).
-- noRoot-of-neg-norm: x·x = e·(y·y) in F[√d] gives N(x)² = N(e)·N(y)²; with N(e) < 0 both sides are 0, so N(y) = 0
-- and y = 0. G5: N(g) = −1, g > 0 (b = 1/2 ≥ 0 and N ≤ 0), r5g = Q(√5)(√g), √g·√g = g computed. Every step with
-- explicit ends (the Q.RatQ / Q.Sqrt5 traps). --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZTower where

open import Prelude.Base
open import Q.OF using (OF; module OFL)
import Q.QZ19

-- A NUMBER OF NEGATIVE NORM HAS NO SQUARE ROOT in F[√d] (dnnG: any proof that 0 ≤ e in F[√d]; NoRoot does not use it)
noRoot-of-neg-norm : {α : Set} (F : OF α) (dd : α) (dnn : OF.le F (OF.zer F) dd)
  (dle : (x y : α) → Dec (OF.le F x y)) (nr : Q.QZ19.NoRoot F dd dnn) (e : Q.QZ19.Ed α) →
  OF.le F (Q.QZ19.nrm F dd dnn e) (OF.zer F) → ¬ (Q.QZ19.nrm F dd dnn e ≡ OF.zer F) →
  (dnnG : OF.le (Q.QZ19.WithDec.extOF F dd dnn dle nr) (OF.zer (Q.QZ19.WithDec.extOF F dd dnn dle nr)) e) →
  Q.QZ19.NoRoot (Q.QZ19.WithDec.extOF F dd dnn dle nr) e dnnG
noRoot-of-neg-norm {α} F dd dnn dle nr e hle hne dnnG x y h = go1 (OF.mul-eq-zero F r0)
  where
  N : Q.QZ19.Ed α → α
  N = Q.QZ19.nrm F dd dnn
  em : Q.QZ19.Ed α → Q.QZ19.Ed α → Q.QZ19.Ed α
  em = Q.QZ19.emul F dd dnn
  h' : em x x ≡ em e (em y y)
  h' = h
  eq : OF.mul F (N x) (N x) ≡ OF.mul F (N e) (OF.mul F (N y) (N y))
  eq = trans (sym (Q.QZ19.nrm-mul F dd dnn x x))
    (trans (cong N h') (trans (Q.QZ19.nrm-mul F dd dnn e (em y y)) (cong (OF.mul F (N e)) (Q.QZ19.nrm-mul F dd dnn y y))))
  r0 : OF.mul F (N e) (OF.mul F (N y) (N y)) ≡ OF.zer F
  r0 = OF.le-antisymm F (OF.nonpos-mul F hle (OF.sq-nonneg F (N y)))
    (Q.QZ19.lsub F dd dnn refl eq (OF.sq-nonneg F (N x)))
  go2 : (N y ≡ OF.zer F) ⊎ (N y ≡ OF.zer F) → y ≡ Q.QZ19.ezero F dd dnn
  go2 (inl k) = Q.QZ19.zero-of-nrm-zero F dd dnn nr {y} k
  go2 (inr k) = Q.QZ19.zero-of-nrm-zero F dd dnn nr {y} k
  go1 : (N e ≡ OF.zer F) ⊎ (OF.mul F (N y) (N y) ≡ OF.zer F) → y ≡ Q.QZ19.ezero F dd dnn
  go1 (inl k) = ⊥-elim (hne k)
  go1 (inr k) = go2 (OF.mul-eq-zero F k)

-- THE GENERAL FORM: if the norm of e has no square root in F, e has none in F[√d] (a negative norm is the special
-- case; KCBS's sin²(4π/5) = (5 − √5)/8 has the positive norm 5/16, rootless in Q by Q.Sqrt5)
noRoot-of-norm-noRoot : {α : Set} (F : OF α) (dd : α) (dnn : OF.le F (OF.zer F) dd)
  (dle : (x y : α) → Dec (OF.le F x y)) (nr : Q.QZ19.NoRoot F dd dnn) (e : Q.QZ19.Ed α)
  (cnn : OF.le F (OF.zer F) (Q.QZ19.nrm F dd dnn e)) → Q.QZ19.NoRoot F (Q.QZ19.nrm F dd dnn e) cnn →
  (dnnG : OF.le (Q.QZ19.WithDec.extOF F dd dnn dle nr) (OF.zer (Q.QZ19.WithDec.extOF F dd dnn dle nr)) e) →
  Q.QZ19.NoRoot (Q.QZ19.WithDec.extOF F dd dnn dle nr) e dnnG
noRoot-of-norm-noRoot {α} F dd dnn dle nr e cnn hN dnnG x y h =
  Q.QZ19.zero-of-nrm-zero F dd dnn nr {y} (hN (N x) (N y) eq)
  where
  N : Q.QZ19.Ed α → α
  N = Q.QZ19.nrm F dd dnn
  h' : Q.QZ19.emul F dd dnn x x ≡ Q.QZ19.emul F dd dnn e (Q.QZ19.emul F dd dnn y y)
  h' = h
  eq : OF.mul F (N x) (N x) ≡ OF.mul F (N e) (OF.mul F (N y) (N y))
  eq = trans (sym (Q.QZ19.nrm-mul F dd dnn x x))
    (trans (cong N h') (trans (Q.QZ19.nrm-mul F dd dnn e (Q.QZ19.emul F dd dnn y y)) (cong (OF.mul F (N e)) (Q.QZ19.nrm-mul F dd dnn y y))))

-- ═══ the first two-storey field: Q(√5)(√g), g = (√5 − 1)/2 ═══
module G5 where
  open import Q.Canon using (QC; normI; mk')
  open import Q.RatQ using (qOF; czero; cone; frac; qOF-nontrivial)
  open import Q.R2 using (dleQ; eqE2; eqE2-sound)
  open import Q.Qubit using (eqQ; eqQ-sound)
  open import Q.QZ19Q5 using (five; nn5; nr5)
  import Q.Ext2

  half : QC
  half = frac 1 false 1

  -- g = −1/2 + (1/2)·√5
  g : Q.QZ19.Ed QC
  g = OF.neg qOF half , half

  N5 : Q.QZ19.Ed QC → QC
  N5 = Q.QZ19.nrm qOF five nn5

  opaque
    unfolding normI mk'
    b-norm : eqQ (N5 g) (OF.neg qOF (OF.one qOF)) ≡ true
    b-norm = refl
    b-half : eqQ (OF.add qOF half half) (OF.one qOF) ≡ true
    b-half = refl

  -- N(g) = (1/2)² − 5·(1/2)² = −1
  g-norm : N5 g ≡ OF.neg qOF (OF.one qOF)
  g-norm = eqQ-sound (N5 g) (OF.neg qOF (OF.one qOF)) b-norm

  g-norm-le : OF.le qOF (N5 g) (OF.zer qOF)
  g-norm-le = Q.QZ19.lsub qOF five nn5 {OF.neg qOF (OF.one qOF)} {N5 g} {OF.zer qOF} {OF.zer qOF} (sym g-norm) refl
    (Q.QZ19.neg-np qOF five nn5 {OF.one qOF} (Q.QZ19.zero-le-one qOF five nn5))

  g-norm-ne : ¬ (N5 g ≡ OF.zer qOF)
  g-norm-ne k = qOF-nontrivial (sym e1)
    where
    e0 : OF.neg qOF (OF.one qOF) ≡ OF.zer qOF
    e0 = trans (sym g-norm) k
    e1 : OF.one qOF ≡ OF.zer qOF
    e1 = trans (sym (OF.neg-neg qOF (OF.one qOF))) (trans (cong (OF.neg qOF) e0) (OFL.neg-zero qOF))

  -- 0 ≤ 1/2 from the laws (1/2 + 1/2 = 1 is an equality: computed)
  half-nonneg : OF.le qOF (OF.zer qOF) half
  half-nonneg = OF.le-of-double qOF {OF.zer qOF} {half}
    (Q.QZ19.lsub qOF five nn5 {OF.zer qOF} {OF.add qOF (OF.zer qOF) (OF.zer qOF)} {OF.one qOF} {OF.add qOF half half}
      (sym (OF.add-zero qOF (OF.zer qOF))) (sym (eqQ-sound (OF.add qOF half half) (OF.one qOF) b-half))
      (Q.QZ19.zero-le-one qOF five nn5))

  -- NO ALIAS OF THE FIELD in a type: a name for Q(√5) (r5, or a local one) makes Agda compare the field's records
  -- field by field against the literal extOF — >10 min (MEASURED 29.11); with the literal form or an inferred type,
  -- 0.25 s. So Q(√5) is written out as WithDec.extOF qOF five nn5 dleQ nr5 wherever a type needs it.

  -- the order of Q(√5) is decidable
  dle5 : (x y : Q.QZ19.Ed QC) → Dec (OF.le (Q.QZ19.WithDec.extOF qOF five nn5 dleQ nr5) x y)
  dle5 x y = Q.QZ19.WithDec.posDec qOF five nn5 dleQ (Q.QZ19.eadd qOF five nn5 y (Q.QZ19.eneg qOF five nn5 x))

  -- g > 0 in Q(√5): the second way (b ≥ 0, N ≤ 0); the type is the generic lemma's own
  nng : _
  nng = Q.QZ19.WithDec.zero-le-ext qOF five nn5 dleQ nr5 {g} (inr (half-nonneg , g-norm-le))

  -- g has no square root in Q(√5): its norm is negative
  nrg : _
  nrg = noRoot-of-neg-norm qOF five nn5 dleQ nr5 g g-norm-le g-norm-ne nng

  -- Q(√5)(√g): a two-storey ordered field of the kernel
  r5g : OF (Q.QZ19.Ed (Q.QZ19.Ed QC))
  r5g = Q.QZ19.WithDec.extOF (Q.QZ19.WithDec.extOF qOF five nn5 dleQ nr5) g nng dle5 nrg

  rootg gg : Q.QZ19.Ed (Q.QZ19.Ed QC)
  rootg = Q.QZ19.ezero qOF five nn5 , Q.QZ19.eone qOF five nn5
  gg = g , Q.QZ19.ezero qOF five nn5

  eq4 : Q.QZ19.Ed (Q.QZ19.Ed QC) → Q.QZ19.Ed (Q.QZ19.Ed QC) → Bool
  eq4 p q = eqE2 (fst p) (fst q) && eqE2 (snd p) (snd q)

  eq4-sound : (p q : Q.QZ19.Ed (Q.QZ19.Ed QC)) → eq4 p q ≡ true → p ≡ q
  eq4-sound p q h = cong₂ _,_ (eqE2-sound (fst p) (fst q) (al (eqE2 (fst p) (fst q)) (eqE2 (snd p) (snd q)) h))
    (eqE2-sound (snd p) (snd q) (ar (eqE2 (fst p) (fst q)) (eqE2 (snd p) (snd q)) h))
    where
    al : (a b : Bool) → (a && b) ≡ true → a ≡ true
    al true b _ = refl
    al false b ()
    ar : (a b : Bool) → (a && b) ≡ true → b ≡ true
    ar true b k = k
    ar false b ()

  opaque
    unfolding normI mk'
    b-sqg : eq4 (OF.mul r5g rootg rootg) gg ≡ true
    b-sqg = refl

  -- √g · √g = g, computed
  sqg : OF.mul r5g rootg rootg ≡ gg
  sqg = eq4-sound (OF.mul r5g rootg rootg) gg b-sqg
