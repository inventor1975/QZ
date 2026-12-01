-- Q.QZLG — measurements in time: a sequential correlation is a Jordan product (Lüders), and Leggett–Garg's K₃ = 3/2
-- exactly over Q(√3). Twin of ../ZTL/lean/QZLG.lean (Logik2, 2026-11-29). jordan-luders: with A = 2P − 1 and
-- P̄ = 1 − P, A·B + B·A = 2·(P·B·P − P̄·B·P̄) (no P·P = P needed); jordan-luders3: with B := {B', C} the earliest question
-- is the outer one; seq-expect: the same through the quadratic form. LG: the doubled observables 2σ(0), 2σ(π/3),
-- 2σ(2π/3) over Q.QZ19Q3's r3 give {A₁,A₂} = {A₂,A₃} = 4·1, {A₁,A₃} = −4·1, so K₃ = 12/8 = 3/2 in every state; every ±1
-- assignment gives at most 1 (Q.QZ20's sweep). Boundary: the classical side encodes macrorealism AND non-invasive
-- measurability together. Ring hole filled by tools/gen/agdagen.py from tools/gen/QZLG.agda.in.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZLG where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg)
open import Q.Born

module _ {α : Set} (F : OF α) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)
  open Alg (matAlg F l hn) using () renaming (≈-refl to mrefl)
  private
    R = matAlg F l hn

  -- 1 − P; the ±1 observable 2P − 1; the Jordan product doubled; the Lüders sum
  mng : Mat F → Mat F
  mng P = matSub F (matOne F) P

  obs : Mat F → Mat F
  obs P = matSub F (matAdd F P P) (matOne F)

  jor2 : Mat F → Mat F → Mat F
  jor2 A B = matAdd F (matMul F l A B) (matMul F l B A)

  luders : Mat F → Mat F → Mat F
  luders P B = matSub F (matMul F l (matMul F l P B) P) (matMul F l (matMul F l (mng P) B) (mng P))

  rg : (b x y z : α) → add (add (add x x) (neg b)) (add (add y y) (neg b)) ≡
    add (add z (neg (add (add b (neg x)) (neg (add y (neg z)))))) (add z (neg (add (add b (neg x)) (neg (add y (neg z))))))
  rg b x y z = (eq-of-normC (E ((b) ∷ (x) ∷ (y) ∷ (z) ∷ [])) (padd (padd (padd (atom 1) (atom 1)) (pneg (atom 0))) (padd (padd (atom 2) (atom 2)) (pneg (atom 0)))) (padd (padd (atom 3) (pneg (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 2) (pneg (atom 3))))))) (padd (atom 3) (pneg (padd (padd (atom 0) (pneg (atom 1))) (pneg (padd (atom 2) (pneg (atom 3)))))))) refl)

  -- (1 − P)·B = B − P·B, entry by entry
  mngB : (P B : Mat F) {i j : ℕ} → i ∈ l → j ∈ l → matMul F l (mng P) B i j ≡ add (B i j) (neg (matMul F l P B i j))
  mngB P B {i} {j} hi hj = trans h1 (cong (λ t → add t (neg (matMul F l P B i j))) h2)
    where
    h1 : matMul F l (mng P) B i j ≡ add (matMul F l (matOne F) B i j) (neg (matMul F l P B i j))
    h1 = Alg.sub-mul R (matOne F) P B i j hi hj
    h2 : matMul F l (matOne F) B i j ≡ B i j
    h2 = Alg.one-mul R B i j hi hj

  -- THE LÜDERS IDENTITY: A·B + B·A = 2·(P·B·P − (1−P)·B·(1−P)) for A = 2P − 1
  jordan-luders : (P B : Mat F) → meq F l (jor2 (obs P) B) (matAdd F (luders P B) (luders P B))
  jordan-luders P B i j hi hj = trans (cong₂ add hA hB) (trans (rg (B i j) x y z) (cong₂ (λ u v → add u v) (cong (λ t → add z (neg t)) (sym hN)) (cong (λ t → add z (neg t)) (sym hN))))
    where
    x y z : α
    x = matMul F l P B i j
    y = matMul F l B P i j
    z = matMul F l (matMul F l P B) P i j
    hA : matMul F l (obs P) B i j ≡ add (add x x) (neg (B i j))
    hA = trans (Alg.sub-mul R (matAdd F P P) (matOne F) B i j hi hj)
      (cong₂ (λ u v → add u (neg v)) (Alg.add-mul R P P B i j hi hj) (Alg.one-mul R B i j hi hj))
    hB : matMul F l B (obs P) i j ≡ add (add y y) (neg (B i j))
    hB = trans (Alg.mul-sub R B (matAdd F P P) (matOne F) i j hi hj)
      (cong₂ (λ u v → add u (neg v)) (Alg.mul-add R B P P i j hi hj) (Alg.mul-one R B i j hi hj))
    e : meq F l (matMul F l (mng P) B) (matSub F B (matMul F l P B))
    e a c ha hc = mngB P B ha hc
    hN : matMul F l (matMul F l (mng P) B) (mng P) i j ≡ add (add (B i j) (neg x)) (neg (add y (neg z)))
    hN = trans (Alg.mul-sub R (matMul F l (mng P) B) (matOne F) P i j hi hj)
      (cong₂ (λ u v → add u (neg v))
        (trans (Alg.mul-one R (matMul F l (mng P) B) i j hi hj) (mngB P B hi hj))
        (trans (Alg.mul-congr R {matMul F l (mng P) B} {matSub F B (matMul F l P B)} {P} {P} e (mrefl P) i j hi hj)
          (Alg.sub-mul R B (matMul F l P B) P i j hi hj)))

  -- THREE TIMES: the earliest question is the outer one
  jordan-luders3 : (P B C : Mat F) → meq F l (jor2 (obs P) (jor2 B C)) (matAdd F (luders P (jor2 B C)) (luders P (jor2 B C)))
  jordan-luders3 P B C = jordan-luders P (jor2 B C)

  -- THE SEQUENTIAL EXPECTATION in a state ψ
  seq-expect : (P B : Mat F) (ψ : ℕ → α) → qf l (jor2 (obs P) B) ψ ≡ add (qf l (luders P B) ψ) (qf l (luders P B) ψ)
  seq-expect P B ψ = trans (qf-congr l (jor2 (obs P) B) (matAdd F (luders P B) (luders P B)) ψ (jordan-luders P B))
    (qf-add l (luders P B) (luders P B) ψ)

-- ═══ Leggett–Garg over Q(√3): one qubit, a step of π/3 ═══
module LG where
  open import Q.Canon using (QC; normI; mk')
  open import Q.RatQ using (qOF; czero; frac)
  open import Q.R2 using (eqE2; eqE2-sound)
  open import Q.QZ19 using (Ed)
  open import Q.QZ19Q3 using (r3)
  import Q.QZ20 as Z20
  open import Q.QZ18 using (Z2)
  import Q.QZ18

  -- ±k + ±m·√3 with whole numbers
  nq : Bool → ℕ → QC
  nq false k = frac k false 0
  nq true k = OF.neg qOF (frac k false 0)

  w : Bool → ℕ → Bool → ℕ → Ed QC
  w s a t b = nq s a , nq t b

  l2 : List ℕ
  l2 = 0 ∷ 1 ∷ []

  nd2 : NoDup r3 l2
  nd2 = Q.QZ18.ndB-sound r3 l2 refl

  m2 : Ed QC → Ed QC → Ed QC → Ed QC → Mat r3
  m2 a b c d zero zero = a
  m2 a b c d zero (suc _) = b
  m2 a b c d (suc _) zero = c
  m2 a b c d (suc _) (suc _) = d

  z0 : Ed QC
  z0 = w false 0 false 0

  -- the doubled observables 2σ(θ) at θ = 0, π/3, 2π/3
  A1 A2 A3 : Mat r3
  A1 = m2 (w false 2 false 0) z0 z0 (w true 2 false 0)
  A2 = m2 (w false 1 false 0) (w false 0 false 1) (w false 0 false 1) (w true 1 false 0)
  A3 = m2 (w true 1 false 0) (w false 0 false 1) (w false 0 false 1) (w false 1 false 0)

  sc : Ed QC → Mat r3
  sc c = m2 c z0 z0 c

  chk : Mat r3 → Mat r3 → Bool
  chk M N = eqE2 (M 0 0) (N 0 0) && eqE2 (M 0 1) (N 0 1) && eqE2 (M 1 0) (N 1 0) && eqE2 (M 1 1) (N 1 1)

  chk-sound : (M N : Mat r3) → chk M N ≡ true → meq r3 l2 M N
  chk-sound M N h = go
    where
    and-l : (a b : Bool) → (a && b) ≡ true → a ≡ true
    and-l true b _ = refl
    and-l false b ()
    and-r : (a b : Bool) → (a && b) ≡ true → b ≡ true
    and-r true b k = k
    and-r false b ()
    c00 c01 c10 c11 : Bool
    c00 = eqE2 (M 0 0) (N 0 0)
    c01 = eqE2 (M 0 1) (N 0 1)
    c10 = eqE2 (M 1 0) (N 1 0)
    c11 = eqE2 (M 1 1) (N 1 1)
    r1 : (c01 && c10 && c11) ≡ true
    r1 = and-r c00 (c01 && c10 && c11) h
    r2 : (c10 && c11) ≡ true
    r2 = and-r c01 (c10 && c11) r1
    e00 = eqE2-sound (M 0 0) (N 0 0) (and-l c00 (c01 && c10 && c11) h)
    e01 = eqE2-sound (M 0 1) (N 0 1) (and-l c01 (c10 && c11) r1)
    e10 = eqE2-sound (M 1 0) (N 1 0) (and-l c10 c11 r2)
    e11 = eqE2-sound (M 1 1) (N 1 1) (and-r c10 c11 r2)
    go : meq r3 l2 M N
    go .0 .0 here here = e00
    go .0 .1 here (there here) = e01
    go .1 .0 (there here) here = e10
    go .1 .1 (there here) (there here) = e11

  K3M : Mat r3
  K3M = matSub r3 (matAdd r3 (jor2 r3 l2 nd2 A1 A2) (jor2 r3 l2 nd2 A2 A3)) (jor2 r3 l2 nd2 A1 A3)

  opaque
    unfolding normI mk'
    b12 : chk (jor2 r3 l2 nd2 A1 A2) (sc (w false 4 false 0)) ≡ true
    b12 = refl
    b23 : chk (jor2 r3 l2 nd2 A2 A3) (sc (w false 4 false 0)) ≡ true
    b23 = refl
    b13 : chk (jor2 r3 l2 nd2 A1 A3) (sc (w true 4 false 0)) ≡ true
    b13 = refl
    bK3 : chk K3M (sc (w false 12 false 0)) ≡ true
    bK3 = refl

  -- {A₁,A₂} = {A₂,A₃} = 4·1 and {A₁,A₃} = −4·1
  lg-12 : meq r3 l2 (jor2 r3 l2 nd2 A1 A2) (sc (w false 4 false 0))
  lg-12 = chk-sound _ _ b12
  lg-23 : meq r3 l2 (jor2 r3 l2 nd2 A2 A3) (sc (w false 4 false 0))
  lg-23 = chk-sound _ _ b23
  lg-13 : meq r3 l2 (jor2 r3 l2 nd2 A1 A3) (sc (w true 4 false 0))
  lg-13 = chk-sound _ _ b13
  -- THE QUANTUM SIDE: 12·1, so K₃ = 12/8 = 3/2 in every state
  lg-K3 : meq r3 l2 K3M (sc (w false 12 false 0))
  lg-K3 = chk-sound _ _ bK3

  -- THE CLASSICAL SIDE: q₁q₂ + q₂q₃ − q₁q₃ ≤ 1 for every ±1 assignment (Q.QZ20's sweep)
  lgTerms : List (Z2 × List ℕ)
  lgTerms = ((1 , 0) , 0 ∷ 1 ∷ []) ∷ ((1 , 0) , 1 ∷ 2 ∷ []) ∷ ((0 , 1) , 0 ∷ 2 ∷ []) ∷ []

  lg-classical : (s : ℕ → Bool) → Z20.zle (Z20.fval s lgTerms) (1 , 0)
  lg-classical = Z20.classical-bound {lgTerms} {0 ∷ 1 ∷ 2 ∷ []} {1 , 0} refl refl
