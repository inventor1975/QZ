-- Q.Qubit — the qubit over REAL NUMBERS: Q.Proj–Q.Ray with nothing conditional left. Twin of research/qz/QZ11.lean
-- (Logik1, 2026-11-28). The field: qOF (Q.RatQ, canonical rationals, computing). The lattice: the qubit's six
-- questions (mo2) as real symmetric 2×2 matrices a = diag(1,0), ¬a = diag(0,1), b = ½[[1,1],[1,1]],
-- ¬b = ½[[1,−1],[−1,1]], 0, 1. realQubit: a lattice of projections of the matrices (every law checked by evaluation);
-- realProb: the Born weight of ANY state is a probability of layer 3 on it; born-values (ψ = (1,0): QZ5's table);
-- tilted (ψ = (1,2)); real-closed, real-splits, real-no-split (Q.Comm); b-is-ray (Q.Ray). One lattice of one qubit.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Qubit where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Prelude.Decide using (isYes)
import ZTL.QuantumWitness as QW
open import Q.Bridge using (NLat)
import Q.Range
import Q.MO2 as M
open import Q.OF using (OF; module OFL)
open import Q.Canon using (QC; normI; mk')
open import Q.RatQ using (qOF; frac; decEqC; cmn; cmx; le-mn; mx-le)
open import Q.Born
open import Q.Proj using (module Theory)
import Q.Proj
open import Q.Comm using (module Algebra; mat-assoc)
open import Q.Ray using (ray)

open OF qOF

-- the two indices
l2 : List ℕ
l2 = 0 ∷ 1 ∷ []

nd2 : NoDup qOF l2
nd2 = (λ { (there ()) }) , (λ ()) , tt

-- a 2×2 matrix from its four entries (other indices read as the last row / column)
m2 : QC → QC → QC → QC → Mat qOF
m2 a b c d zero zero = a
m2 a b c d zero (suc _) = b
m2 a b c d (suc _) zero = c
m2 a b c d (suc _) (suc _) = d

eqQ : QC → QC → Bool
eqQ a b = isYes (decEqC a b)

eqQ-sound : (a b : QC) → eqQ a b ≡ true → a ≡ b
eqQ-sound a b h with decEqC a b
... | yes e = e
eqQ-sound a b () | no _

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()

and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

-- equal in the four entries, decided
eq4 : Mat qOF → Mat qOF → Bool
eq4 M N = eqQ (M 0 0) (N 0 0) && (eqQ (M 0 1) (N 0 1) && (eqQ (M 1 0) (N 1 0) && eqQ (M 1 1) (N 1 1)))

of4 : (M N : Mat qOF) → eq4 M N ≡ true → meq qOF l2 M N
of4 M N h zero zero here here = eqQ-sound _ _ (and-l h)
of4 M N h zero (suc zero) here (there here) = eqQ-sound _ _ (and-l (and-r {eqQ (M 0 0) (N 0 0)} h))
of4 M N h (suc zero) zero (there here) here = eqQ-sound _ _ (and-l (and-r {eqQ (M 0 1) (N 0 1)} (and-r {eqQ (M 0 0) (N 0 0)} h)))
of4 M N h (suc zero) (suc zero) (there here) (there here) = eqQ-sound _ _ (and-r {eqQ (M 1 0) (N 1 0)} (and-r {eqQ (M 0 1) (N 0 1)} (and-r {eqQ (M 0 0) (N 0 0)} h)))
of4 M N h _ _ (there (there ())) _
of4 M N h _ _ _ (there (there ()))

to4 : (M N : Mat qOF) → meq qOF l2 M N → eq4 M N ≡ true
to4 M N h = andI (tB (h 0 0 here here)) (andI (tB (h 0 1 here (there here))) (andI (tB (h 1 0 (there here) here)) (tB (h 1 1 (there here) (there here)))))
  where
  andI : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
  andI refl refl = refl
  tB : {a b : QC} → a ≡ b → eqQ a b ≡ true
  tB {a} {b} e with decEqC a b
  ... | yes _ = refl
  ... | no n = ⊥-elim (n e)

half mhalf : QC
half = frac 1 false 1
mhalf = frac 1 true 1

-- the qubit's six questions as real symmetric matrices
emb : QW.Q → Mat qOF
emb QW.bot = m2 zer zer zer zer
emb QW.top = m2 one zer zer one
emb QW.a = m2 one zer zer zer
emb QW.a' = m2 zer zer zer one
emb QW.b = m2 half half half half
emb QW.b' = m2 half mhalf mhalf half

all2 : (QW.Q → QW.Q → Bool) → Bool
all2 p = QW.allQ (λ x → QW.allQ (λ y → p x y))

imp : Bool → Bool → Bool
imp x y = not x || y

imp-sound : (x y : Bool) → imp x y ≡ true → x ≡ true → y ≡ true
imp-sound true y h _ = h
imp-sound false y _ ()

-- the predicates checked
pIsP : QW.Q → Bool
pIsP x = eq4 (matMul qOF l2 (emb x) (emb x)) (emb x)
pLeTo pLeOf pSum pProd : QW.Q → QW.Q → Bool
pLeTo x y = imp (QW.leq x y) (eq4 (matMul qOF l2 (emb x) (emb y)) (emb x) && eq4 (matMul qOF l2 (emb y) (emb x)) (emb x))
pLeOf x y = imp (eq4 (matMul qOF l2 (emb x) (emb y)) (emb x) && eq4 (matMul qOF l2 (emb y) (emb x)) (emb x)) (QW.leq x y)
pSum x y = imp (eq4 (matMul qOF l2 (emb x) (emb y)) (matZero qOF) && eq4 (matMul qOF l2 (emb y) (emb x)) (matZero qOF))
               (eq4 (emb (QW.join x y)) (matAdd qOF (emb x) (emb y)))
pProd x y = imp (eq4 (matMul qOF l2 (emb x) (emb y)) (matMul qOF l2 (emb y) (emb x))) (eq4 (emb (QW.meet x y)) (matMul qOF l2 (emb x) (emb y)))
pNeg pSym : QW.Q → Bool
pNeg x = eq4 (emb (QW.neg x)) (matSub qOF (matOne qOF) (emb x))
pSym x = eqQ (emb x 0 1) (emb x 1 0)

open OFL qOF using (qf)

-- the state in which a is sure: ψ = (1, 0); a tilted one: ψ = (1, 2), ψᵀψ = 5
psiA psiT : ℕ → QC
psiA zero = one
psiA (suc _) = zer
psiT zero = one
psiT (suc _) = frac 2 false 0

-- 0, 1/2, 1 of QZ5 as numbers
num : M.H → QC
num M.o = zer
num M.h = half
num M.i = one

pBorn : QW.Q → Bool
pBorn x = eqQ (qf l2 (emb x) psiA) (num (M.born x))

-- b's ray: the vector (1, 1) with c = 1/2
rayB : Mat qOF
rayB = ray qOF half (λ _ → one)

-- the laws, by evaluation (the canonical representatives computed here only)
opaque
  unfolding normI mk'

  c-isP : QW.allQ pIsP ≡ true
  c-isP = refl
  c-le-to : all2 pLeTo ≡ true
  c-le-to = refl
  c-le-of : all2 pLeOf ≡ true
  c-le-of = refl
  c-neg : QW.allQ pNeg ≡ true
  c-neg = refl
  c-top : eq4 (emb QW.top) (matOne qOF) ≡ true
  c-top = refl
  c-bot : eq4 (emb QW.bot) (matZero qOF) ≡ true
  c-bot = refl
  c-sum : all2 pSum ≡ true
  c-sum = refl
  c-sym : QW.allQ pSym ≡ true
  c-sym = refl
  c-born : QW.allQ pBorn ≡ true
  c-born = refl
  c-tilted : (eqQ (qf l2 (matOne qOF) psiT) (frac 5 false 0) && (eqQ (qf l2 (emb QW.a) psiT) (frac 1 false 0) &&
             (eqQ (qf l2 (emb QW.a') psiT) (frac 4 false 0) && (eqQ (qf l2 (emb QW.b) psiT) (frac 9 false 1) &&
              eqQ (qf l2 (emb QW.b') psiT) (frac 1 false 1))))) ≡ true
  c-tilted = refl
  c-prod : all2 pProd ≡ true
  c-prod = refl
  c-ab : eq4 (matMul qOF l2 (emb QW.b) (emb QW.a)) (matMul qOF l2 (emb QW.a) (emb QW.b)) ≡ false
  c-ab = refl
  c-ta : eq4 (matMul qOF l2 (emb QW.top) (emb QW.a)) (matMul qOF l2 (emb QW.a) (emb QW.top)) ≡ true
  c-ta = refl
  c-ray : eq4 (emb QW.b) rayB ≡ true
  c-ray = refl

andI : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
andI refl refl = refl

open Theory (matAlg qOF l2 nd2)
open OnLat M.mo2

-- THE QUBIT'S LATTICE IS A LATTICE OF PROJECTIONS OF THE REAL 2×2 MATRICES
realQubit : Rep
realQubit = record
  { e = emb
  ; isP = λ x → of4 (matMul qOF l2 (emb x) (emb x)) (emb x) (QW.allQ-sound pIsP c-isP x)
  ; le-to = λ {x} {y} h → lt x y h
  ; le-of = λ {x} {y} h → imp-sound (eq4 (matMul qOF l2 (emb x) (emb y)) (emb x) && eq4 (matMul qOF l2 (emb y) (emb x)) (emb x)) (QW.leq x y) (M.all2-sound pLeOf c-le-of x y)
      (andI (to4 (matMul qOF l2 (emb x) (emb y)) (emb x) (fst h)) (to4 (matMul qOF l2 (emb y) (emb x)) (emb x) (snd h)))
  ; neg = λ x → of4 (emb (QW.neg x)) (matSub qOF (matOne qOF) (emb x)) (QW.allQ-sound pNeg c-neg x)
  ; e-top = of4 (emb QW.top) (matOne qOF) c-top
  ; e-bot = of4 (emb QW.bot) (matZero qOF) c-bot
  ; sum = λ x y h → QW.join x y , of4 (emb (QW.join x y)) (matAdd qOF (emb x) (emb y))
      (imp-sound (eq4 (matMul qOF l2 (emb x) (emb y)) (matZero qOF) && eq4 (matMul qOF l2 (emb y) (emb x)) (matZero qOF)) (eq4 (emb (QW.join x y)) (matAdd qOF (emb x) (emb y)))
        (M.all2-sound pSum c-sum x y) (andI (to4 (matMul qOF l2 (emb x) (emb y)) (matZero qOF) (fst h)) (to4 (matMul qOF l2 (emb y) (emb x)) (matZero qOF) (snd h))))
  }
  where
  lt : (x y : QW.Q) → QW.leq x y ≡ true → Le (emb x) (emb y)
  lt x y h = of4 (matMul qOF l2 (emb x) (emb y)) (emb x) (and-l k) , of4 (matMul qOF l2 (emb y) (emb x)) (emb x) (and-r {eq4 (matMul qOF l2 (emb x) (emb y)) (emb x)} k)
    where
    k = imp-sound (QW.leq x y) (eq4 (matMul qOF l2 (emb x) (emb y)) (emb x) && eq4 (matMul qOF l2 (emb y) (emb x)) (emb x)) (M.all2-sound pLeTo c-le-to x y) h

emb-sym : (x : QW.Q) → symM qOF l2 (emb x)
emb-sym x zero zero here here = refl
emb-sym x zero (suc zero) here (there here) = eqQ-sound (emb x 0 1) (emb x 1 0) (QW.allQ-sound pSym c-sym x)
emb-sym x (suc zero) zero (there here) here = sym (eqQ-sound (emb x 0 1) (emb x 1 0) (QW.allQ-sound pSym c-sym x))
emb-sym x (suc zero) (suc zero) (there here) (there here) = refl
emb-sym x _ _ (there (there ())) _
emb-sym x _ _ _ (there (there ()))

-- the minimum and the maximum of the rationals
mmQ : MinMax qOF
mmQ = record { mn = cmn ; mx = cmx ; le-mn = λ {a} {x} {y} → le-mn {a} {x} {y} ; mx-le = λ {a} {x} {y} → mx-le {a} {x} {y} }

-- THE BORN WEIGHT OF ANY STATE VECTOR IS A PROBABILITY OF LAYER 3 ON THE QUBIT — nothing conditional left
realProb : (ψ : ℕ → QC) → Q.Range.Range.Prob M.mo2 (scale qOF mmQ (WithL.N qOF l2 nd2 mmQ ψ))
realProb ψ = WithL.born-prob qOF l2 nd2 mmQ ψ M.mo2 realQubit emb-sym

-- FOR ψ = (1, 0) THE BORN WEIGHT IS QZ5'S TABLE, computed from the matrices
born-values : (x : QW.Q) → qf l2 (emb x) psiA ≡ num (M.born x)
born-values x = eqQ-sound (qf l2 (emb x) psiA) (num (M.born x)) (QW.allQ-sound pBorn c-born x)

-- ψ = (1, 2), ψᵀψ = 5: a 1, ¬a 4, b 9/2, ¬b 1/2
tilted-b : qf l2 (emb QW.b) psiT ≡ frac 9 false 1
tilted-b = eqQ-sound (qf l2 (emb QW.b) psiT) (frac 9 false 1) (and-l (and-r {eqQ (qf l2 (emb QW.a') psiT) (frac 4 false 0)} (and-r {eqQ (qf l2 (emb QW.a) psiT) (frac 1 false 0)}
  (and-r {eqQ (qf l2 (matOne qOF) psiT) (frac 5 false 0)} c-tilted))))


private
  A1 = eqQ (qf l2 (matOne qOF) psiT) (frac 5 false 0)
  A2 = eqQ (qf l2 (emb QW.a) psiT) (frac 1 false 0)
  A3 = eqQ (qf l2 (emb QW.a') psiT) (frac 4 false 0)
  A4 = eqQ (qf l2 (emb QW.b) psiT) (frac 9 false 1)

tilted-one : qf l2 (matOne qOF) psiT ≡ frac 5 false 0
tilted-one = eqQ-sound (qf l2 (matOne qOF) psiT) (frac 5 false 0) (and-l c-tilted)

tilted-a : (qf l2 (emb QW.a) psiT ≡ frac 1 false 0) × (qf l2 (emb QW.a') psiT ≡ frac 4 false 0)
tilted-a = eqQ-sound (qf l2 (emb QW.a) psiT) (frac 1 false 0) (and-l (and-r {A1} c-tilted)) ,
  eqQ-sound (qf l2 (emb QW.a') psiT) (frac 4 false 0) (and-l (and-r {A2} (and-r {A1} c-tilted)))

-- the other half of Lean's tilted_b: ¬b 1/2
tilted-b' : qf l2 (emb QW.b') psiT ≡ frac 1 false 1
tilted-b' = eqQ-sound (qf l2 (emb QW.b') psiT) (frac 1 false 1) (and-r {A4} (and-r {A3} (and-r {A2} (and-r {A1} c-tilted))))

open Algebra (matAlg qOF l2 nd2)
open InLat M.mo2 using (Closed; comm-split; split-comm)

-- the lattice's operators ARE the matrices, propositionally: conversions go through these (a definitional conversion
-- between the two forms unfolds VR's qmul/qadd down to their positivity proofs - MEASURED: it did not finish in 900 s)
eE : (x : QW.Q) → Rep.e realQubit x ≡ emb x
eE x = refl

cmE : {x y : QW.Q} → Cm (Rep.e realQubit x) (Rep.e realQubit y) → Cm (emb x) (emb y)
cmE {x} {y} h = subst2 (λ A B → Cm A B) (eE x) (eE y) h
  where
  subst2 : {A : Set} (P : A → A → Set) {a a' b b' : A} → a ≡ a' → b ≡ b' → P a b → P a' b'
  subst2 P refl refl p = p

Ecm : {x y : QW.Q} → Cm (emb x) (emb y) → Cm (Rep.e realQubit x) (Rep.e realQubit y)
Ecm {x} {y} h = subst2 (λ A B → Cm A B) (sym (eE x)) (sym (eE y)) h
  where
  subst2 : {A : Set} (P : A → A → Set) {a a' b b' : A} → a ≡ a' → b ≡ b' → P a b → P a' b'
  subst2 P refl refl p = p

prodQ : (x y : QW.Q) → Cm (emb x) (emb y) → Q.Proj.Alg._≈_ (matAlg qOF l2 nd2) (emb (QW.meet x y)) (Q.Proj.Alg.mul (matAlg qOF l2 nd2) (emb x) (emb y))
prodQ x y h = of4 (emb (QW.meet x y)) (matMul qOF l2 (emb x) (emb y)) (imp-sound A B (M.all2-sound pProd c-prod x y) hA)
  where
  A = eq4 (matMul qOF l2 (emb x) (emb y)) (matMul qOF l2 (emb y) (emb x))
  B = eq4 (emb (QW.meet x y)) (matMul qOF l2 (emb x) (emb y))
  hA : A ≡ true
  hA = to4 (matMul qOF l2 (emb x) (emb y)) (matMul qOF l2 (emb y) (emb x)) h

real-closed : Closed realQubit
real-closed x y h = QW.meet x y , conv
  where
  P : Mat qOF → Mat qOF → Mat qOF → Set
  P T X Y = Q.Proj.Alg._≈_ (matAlg qOF l2 nd2) T (Q.Proj.Alg.mul (matAlg qOF l2 nd2) X Y)
  subst3 : {a a' b b' c c' : Mat qOF} → a ≡ a' → b ≡ b' → c ≡ c' → P a b c → P a' b' c'
  subst3 refl refl refl p = p
  conv : P (Rep.e realQubit (QW.meet x y)) (Rep.e realQubit x) (Rep.e realQubit y)
  conv = subst3 {emb (QW.meet x y)} {Rep.e realQubit (QW.meet x y)} {emb x} {Rep.e realQubit x} {emb y} {Rep.e realQubit y}
    (sym (eE (QW.meet x y))) (sym (eE x)) (sym (eE y)) (prodQ x y (cmE {x} {y} h))

ab-do-not-commute : ¬ (Cm (emb QW.b) (emb QW.a))
ab-do-not-commute h = ft (trans (sym c-ab) (to4 (matMul qOF l2 (emb QW.b) (emb QW.a)) (matMul qOF l2 (emb QW.a) (emb QW.b)) h))
  where
  ft : false ≡ true → ⊥
  ft ()

hA2 : Assoc
hA2 = mat-assoc qOF l2 nd2

hcTA : Cm (Rep.e realQubit QW.top) (Rep.e realQubit QW.a)
hcTA = Ecm {QW.top} {QW.a} (of4 (matMul qOF l2 (emb QW.top) (emb QW.a)) (matMul qOF l2 (emb QW.a) (emb QW.top)) c-ta)

-- the top splits along a…
real-splits : NLat._≤_ M.mo2 QW.top (QW.join (QW.meet QW.top QW.a) (QW.meet QW.top (QW.neg QW.a)))
real-splits = comm-split hA2 realQubit real-closed QW.top QW.a
  hcTA

-- …and b does not split along a, because over the real numbers their projections do not commute
real-no-split : ¬ (NLat._≤_ M.mo2 QW.b (QW.join (QW.meet QW.b QW.a) (QW.meet QW.b (QW.neg QW.a))))
real-no-split h = ab-do-not-commute (cmE {QW.b} {QW.a} (split-comm realQubit QW.b QW.a h))

-- b is the ray of (1, 1) with c = 1/2 (Q.Ray)
b-is-ray : meq qOF l2 (emb QW.b) rayB
b-is-ray = of4 (emb QW.b) rayB c-ray
