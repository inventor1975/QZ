-- Q.QLat — Q.GS over real numbers: the lattice of projections of Q^n, computed. Twin of research/qz/QZ13.lean
-- (Logik1, 2026-11-28). qInv: the canonical rationals have the inverse and the test for zero Q.GS asks for; qLat:
-- the lattice of all symmetric projections of the rational n×n matrices; qBorn: the Born weight of any rational state
-- is a probability of layer 3 on it, unconditionally; qSplits; join-ab, join-aa, join-3: the Gram–Schmidt join
-- COMPUTES (a ∨ b = 1 in the qubit; the rays of (1,0,0) and (1,1,0) join to diag(1,1,0)).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QLat where

open import Prelude.Base
open import Prelude.List
import ZTL.QuantumWitness as QW
open import Q.Bridge using (NLat)
import Q.Range
open import Q.OF using (OF; module OFL)
open import Q.Canon using (QC; normI; mk')
import Q.Canon
open import Q.RatQ using (qOF; czero; cinv; cmul-inv; decEqC; frac)
open import Q.Born
open import Q.Ray using (ray)
open import Q.GS
open import Q.Qubit using (l2; nd2; emb; eq4; eqQ; mmQ; half)

open OF qOF
open OFL qOF using (qf)

-- the rationals: the inverse and the test for zero
qInv : Inv qOF
qInv = record { inv = cinv ; mul-inv = λ {a} h → cmul-inv a h ; dec = λ a → decEqC a czero }

-- their lattice of all symmetric projections, over any index list
qLat : (l : List ℕ) (hn : NoDup qOF l) → NLat (Steps.Proj qOF qInv l hn)
qLat l hn = Steps.projLat qOF qInv l hn

-- THE BORN WEIGHT OF ANY RATIONAL STATE VECTOR IS A PROBABILITY OF LAYER 3 ON THE LATTICE OF ALL PROJECTIONS
qBorn : (l : List ℕ) (hn : NoDup qOF l) (ψ : Vec qOF) → Q.Range.Range.Prob (qLat l hn) (scale qOF mmQ (WithL.N qOF l hn mmQ ψ))
qBorn l hn ψ = Steps.born-prob-all qOF qInv l hn mmQ ψ

-- dimension 3
l3 : List ℕ
l3 = 0 ∷ 1 ∷ 2 ∷ []

nd3 : NoDup qOF l3
nd3 = (λ { (there (there ())) }) , (λ { (there ()) }) , (λ ()) , tt

e1 v110 : Vec qOF
e1 zero = one
e1 (suc _) = zer
v110 zero = one
v110 (suc zero) = one
v110 (suc (suc zero)) = zer
v110 (suc (suc (suc _))) = one

dg : ℕ → QC
dg zero = one
dg (suc zero) = one
dg (suc (suc _)) = zer

d110 : Mat qOF
d110 i j = if Q.Canon.eqN i j then dg i else zer

eq9 : Mat qOF → Mat qOF → Bool
eq9 M N = eqQ (M 0 0) (N 0 0) && (eqQ (M 0 1) (N 0 1) && (eqQ (M 0 2) (N 0 2) && (eqQ (M 1 0) (N 1 0) && (eqQ (M 1 1) (N 1 1) &&
  (eqQ (M 1 2) (N 1 2) && (eqQ (M 2 0) (N 2 0) && (eqQ (M 2 1) (N 2 1) && eqQ (M 2 2) (N 2 2))))))))

-- THE JOIN COMPUTES (the canonical representatives evaluated here only)
opaque
  unfolding normI mk'

  -- in the qubit, a ∨ b is the whole space
  join-ab : eq4 (Steps.join qOF qInv l2 nd2 (emb QW.a) (emb QW.b)) (matOne qOF) ≡ true
  join-ab = refl

  -- a ∨ ¬a too, while a ∨ a is a
  join-aa : (eq4 (Steps.join qOF qInv l2 nd2 (emb QW.a) (emb QW.a')) (matOne qOF) && eq4 (Steps.join qOF qInv l2 nd2 (emb QW.a) (emb QW.a)) (emb QW.a)) ≡ true
  join-aa = refl

  -- dimension 3: the rays of (1,0,0) and (1,1,0) join to diag(1,1,0), the nine entries
  join-3 : eq9 (Steps.join qOF qInv l3 nd3 (ray qOF one e1) (ray qOF half v110)) d110 ≡ true
  join-3 = refl
