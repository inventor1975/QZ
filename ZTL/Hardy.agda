-- ZTL.Hardy — Hardy's paradox through the ZTL lens: the physics (exact, in integers), the mechanical grounding rule, the
-- verdicts and their grades. |ψ⟩ ∝ |00⟩ + |01⟩ + |10⟩; with unnormalized integer vectors the amplitudes are integers:
-- amp(X−, X−) = −1 (the contested run happens, P = 1/12), the three certainties have amplitude 0, and 2·P(X−) does not
-- commute with P(Z1). THE RULE: an atom about the asked question is T/F by the answer; an atom about the other
-- (non-commuting) question is Z. Then: the chain is F in the contested run and stays F along EVERY refinement (REFUTED);
-- each law alone can still turn T; a control run earns its law hereditarily; and over the whole run space the rule never
-- refutes a law of physics. The honest split: arithmetic, rule and logic are checked; that "unasked and non-commuting ↦ Z"
-- is the right reading is the rule — a premise, stated. Twin of ../ZTL/lean/Hardy.lean (which carries its own copy of the
-- kernel; here the one ZTL kernel and ZTime's Refines / Hereditary are reused).
module ZTL.Hardy where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; subst)
open import Prelude.List using (length)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb)
open import ZTL.ZTime using (Marking; Refines; Hereditary)

------------------------------------------------------------------------
-- The physics, in integers (signed integers as pairs p − n)

S : Set
S = ℕ × ℕ

sadd smul : S → S → S
sadd x y = (fst x + fst y) , (snd x + snd y)
smul x y = (fst x * fst y + snd x * snd y) , (fst x * snd y + snd x * fst y)

-- x = y as integers.
seq : S → S → Bool
seq x y = eqb (fst x + snd y) (fst y + snd x)

one zero' neg1 : S
one = 1 , 0
zero' = 0 , 0
neg1 = 0 , 1

-- A question's answer vector, unnormalized: (question X?, answer bit).
vec : Bool → Bool → S × S
vec false false = one , zero'
vec false true = zero' , one
vec true false = one , one
vec true true = one , neg1

psi : Bool → Bool → S
psi false false = one
psi false true = one
psi true false = one
psi true true = zero'

comp : S × S → Bool → S
comp v false = fst v
comp v true = snd v

-- The integer amplitude ⟨a⊗b|ψ⟩.
amp : Bool → Bool → Bool → Bool → S
amp qa oa qb ob =
  sadd (sadd (smul (smul (comp (vec qa oa) false) (comp (vec qb ob) false)) (psi false false))
             (smul (smul (comp (vec qa oa) false) (comp (vec qb ob) true)) (psi false true)))
       (sadd (smul (smul (comp (vec qa oa) true) (comp (vec qb ob) false)) (psi true false))
             (smul (smul (comp (vec qa oa) true) (comp (vec qb ob) true)) (psi true true)))

-- The run happens: nonzero amplitude.
occursR : Bool → Bool → Bool → Bool → Bool
occursR qa oa qb ob = not (seq (amp qa oa qb ob) zero')

-- The contested run happens: amp(X−, X−) = −1.
contested-occurs : seq (amp true true true true) neg1 ≡ true
contested-occurs = refl

-- The three certainties.
certainties : (occursR true true false false ≡ false) × (occursR false false true true ≡ false) × (occursR false true false true ≡ false)
certainties = refl , refl , refl

record M2 : Set where
  constructor m2
  field
    ma mb mc md : S
open M2

mmul : M2 → M2 → M2
mmul x y = m2 (sadd (smul (ma x) (ma y)) (smul (mb x) (mc y))) (sadd (smul (ma x) (mb y)) (smul (mb x) (md y)))
              (sadd (smul (mc x) (ma y)) (smul (md x) (mc y))) (sadd (smul (mc x) (mb y)) (smul (md x) (md y)))

meq : M2 → M2 → Bool
meq x y = seq (ma x) (ma y) && seq (mb x) (mb y) && seq (mc x) (mc y) && seq (md x) (md y)

pZ1 pXm2 : M2
pZ1 = m2 zero' zero' zero' one
pXm2 = m2 one neg1 neg1 one

-- The two questions do not commute.
incompatible : meq (mmul pZ1 pXm2) (mmul pXm2 pZ1) ≡ false
incompatible = refl

------------------------------------------------------------------------
-- The chain and its three laws

xa xb za zb : Fm
xa = atom 0
xb = atom 1
za = atom 2
zb = atom 3

law1 law2 law3 chain : Fm
law1 = imp xa zb
law2 = imp xb za
law3 = neg (conj za zb)
chain = conj xa (conj xb (conj law1 (conj law2 law3)))

ofBool : Bool → V
ofBool true = T
ofBool false = F

-- THE RULE.
ground : Bool → Bool → Bool → Bool → Marking
ground qa oa qb ob zero = if qa then ofBool oa else Z
ground qa oa qb ob (suc zero) = if qb then ofBool ob else Z
ground qa oa qb ob (suc (suc zero)) = if qa then Z else ofBool oa
ground qa oa qb ob (suc (suc (suc zero))) = if qb then Z else ofBool ob
ground qa oa qb ob (suc (suc (suc (suc _)))) = F

contested : Marking
contested = ground true true true true

contested-marks : (contested 0 ≡ T) × (contested 1 ≡ T) × (contested 2 ≡ Z) × (contested 3 ≡ Z)
contested-marks = refl , refl , refl , refl

chainV : V → V → V → V → V
chainV a b c d = zand a (zand b (zand (zimp a d) (zand (zimp b c) (znot (zand c d)))))

chain-eval : (m : Marking) → evalF m chain ≡ chainV (m 0) (m 1) (m 2) (m 3)
chain-eval m = refl

contested-false : evalF contested chain ≡ F
contested-false = refl

chainTT : (c d : V) → chainV T T c d ≡ F
chainTT T T = refl
chainTT T F = refl
chainTT T Z = refl
chainTT F T = refl
chainTT F F = refl
chainTT F Z = refl
chainTT Z T = refl
chainTT Z F = refl
chainTT Z Z = refl

-- REFUTED, not merely sound: along every refinement of the contested run the chain stays F.
contested-hereditary : Hereditary chain contested
contested-hereditary m' h = trans (cong₂ (λ a b → chainV a b (m' 2) (m' 3)) (h 0 (λ ())) (h 1 (λ ()))) (chainTT (m' 2) (m' 3))

-- Fill the Z atoms of m by g — a refinement by construction.
fill : Marking → (ℕ → V) → Marking
fill m g k = if m k ==V Z then g k else m k

neZ : (x : V) → ¬ (x ≡ Z) → (x ==V Z) ≡ false
neZ T _ = refl
neZ F _ = refl
neZ Z h = ⊥-elim (h refl)

fill-refines : (m : Marking) (g : ℕ → V) → Refines (fill m g) m
fill-refines m g k hk rewrite neZ (m k) hk = refl

four : Bool → Bool → Bool → Bool → ℕ → V
four b0 b1 b2 b3 zero = ofBool b0
four b0 b1 b2 b3 (suc zero) = ofBool b1
four b0 b1 b2 b3 (suc (suc zero)) = ofBool b2
four b0 b1 b2 b3 (suc (suc (suc _))) = ofBool b3

Ex4 : (Bool → Bool → Bool → Bool → Set) → Set
Ex4 P = Σ Bool (λ b0 → Σ Bool (λ b1 → Σ Bool (λ b2 → Σ Bool (λ b3 → P b0 b1 b2 b3))))

LawT : Marking → Fm → Bool → Bool → Bool → Bool → Set
LawT m φ b0 b1 b2 b3 = evalF (fill m (four b0 b1 b2 b3)) φ ≡ T

-- In the contested run each law ALONE can still turn T: only their conjunction is refuted.
laws-alone-survive : Ex4 (LawT contested law1) × Ex4 (LawT contested law2) × Ex4 (LawT contested law3)
laws-alone-survive = (false , false , false , true , refl) , (false , false , true , false , refl) , (false , false , false , false , refl)

------------------------------------------------------------------------
-- The control: where the rule could have failed

control-occurs : (occursR true true false true ≡ true) × (occursR true true false false ≡ false)
control-occurs = refl , refl

control : Marking
control = ground true true false true

control-earned : (evalF control zb ≡ T) × (evalF control law1 ≡ T) × Hereditary law1 control
control-earned = refl , refl , (λ m' h → cong₂ zimp (h 0 (λ ())) (h 3 (λ ())))

control-mirror : (occursR false true true true ≡ true) × (occursR false false true true ≡ false) ×
  (evalF (ground false true true true) za ≡ T) × (evalF (ground false true true true) law2 ≡ T)
control-mirror = refl , refl , refl , refl

------------------------------------------------------------------------
-- The run space: the rule never refutes a law of physics

anyB : (Bool → Bool) → Bool
anyB q = q true || q false

any4 : (Bool → Bool → Bool → Bool → Bool) → Bool
any4 p = anyB (λ b0 → anyB (λ b1 → anyB (λ b2 → anyB (λ b3 → p b0 b1 b2 b3))))

anyB-sound : (q : Bool → Bool) → anyB q ≡ true → Σ Bool (λ b → q b ≡ true)
anyB-sound q h = boolCase' (q true) refl
  where
  boolCase' : (x : Bool) → q true ≡ x → Σ Bool (λ b → q b ≡ true)
  boolCase' true e = true , e
  boolCase' false e = false , subst (λ t → (t || q false) ≡ true → q false ≡ true) (sym e) (λ z → z) h

any4-sound : (p : Bool → Bool → Bool → Bool → Bool) → any4 p ≡ true → Ex4 (λ b0 b1 b2 b3 → p b0 b1 b2 b3 ≡ true)
any4-sound p h with anyB-sound (λ b0 → anyB (λ b1 → anyB (λ b2 → anyB (λ b3 → p b0 b1 b2 b3)))) h
... | b0 , h0 with anyB-sound (λ b1 → anyB (λ b2 → anyB (λ b3 → p b0 b1 b2 b3))) h0
...   | b1 , h1 with anyB-sound (λ b2 → anyB (λ b3 → p b0 b1 b2 b3)) h1
...     | b2 , h2 with anyB-sound (λ b3 → p b0 b1 b2 b3) h2
...       | b3 , h3 = b0 , b1 , b2 , b3 , h3

lawB : Marking → Fm → Bool → Bool → Bool → Bool → Bool
lawB m φ b0 b1 b2 b3 = evalF (fill m (four b0 b1 b2 b3)) φ ==V T

toLaw : (m : Marking) (φ : Fm) → Ex4 (λ b0 b1 b2 b3 → lawB m φ b0 b1 b2 b3 ≡ true) → Ex4 (LawT m φ)
toLaw m φ (b0 , b1 , b2 , b3 , h) = b0 , b1 , b2 , b3 , ==V-sound _ _ h

runCheck : Bool → Bool → Bool → Bool → Bool
runCheck qa oa qb ob = not (occursR qa oa qb ob) ||
  (any4 (lawB (ground qa oa qb ob) law1) && any4 (lawB (ground qa oa qb ob) law2) && any4 (lawB (ground qa oa qb ob) law3))

and-l : {a b : Bool} → (a && b) ≡ true → a ≡ true
and-l {true} _ = refl
and-l {false} ()
and-r : {a b : Bool} → (a && b) ≡ true → b ≡ true
and-r {true} h = h
and-r {false} ()

run-ok : (qa oa qb ob : Bool) → runCheck qa oa qb ob ≡ true
run-ok true true true true = refl
run-ok true true true false = refl
run-ok true true false true = refl
run-ok true true false false = refl
run-ok true false true true = refl
run-ok true false true false = refl
run-ok true false false true = refl
run-ok true false false false = refl
run-ok false true true true = refl
run-ok false true true false = refl
run-ok false true false true = refl
run-ok false true false false = refl
run-ok false false true true = refl
run-ok false false true false = refl
run-ok false false false true = refl
run-ok false false false false = refl

-- For every run that happens and each of the three laws, some refinement of the rule's grounding makes the law T.
no-law-refuted : (qa oa qb ob : Bool) → occursR qa oa qb ob ≡ true →
  Ex4 (LawT (ground qa oa qb ob) law1) × Ex4 (LawT (ground qa oa qb ob) law2) × Ex4 (LawT (ground qa oa qb ob) law3)
no-law-refuted qa oa qb ob h =
  toLaw g law1 (any4-sound (lawB g law1) (and-l {a1} c)) ,
  toLaw g law2 (any4-sound (lawB g law2) (and-l {a2} (and-r {a1} c))) ,
  toLaw g law3 (any4-sound (lawB g law3) (and-r {a2} (and-r {a1} c)))
  where
  g = ground qa oa qb ob
  a1 = any4 (lawB g law1)
  a2 = any4 (lawB g law2)
  c : (a1 && a2 && any4 (lawB g law3)) ≡ true
  c = drop-not (occursR qa oa qb ob) h (run-ok qa oa qb ob)
    where
    drop-not : (o : Bool) {r : Bool} → o ≡ true → (not o || r) ≡ true → r ≡ true
    drop-not true refl e = e
    drop-not false () e

-- How many of the 16 question/answer combinations happen: 13 (the stand's count).
happens : List (Bool × Bool × Bool × Bool)
happens = go (true ∷ false ∷ [])
  where
  bs : List Bool
  bs = false ∷ true ∷ []
  pick : Bool → Bool → Bool → Bool → List (Bool × Bool × Bool × Bool) → List (Bool × Bool × Bool × Bool)
  pick qa oa qb ob acc = if occursR qa oa qb ob then (qa , oa , qb , ob) ∷ acc else acc
  go : List Bool → List (Bool × Bool × Bool × Bool)
  go _ = foldr (λ qa acc → foldr (λ oa acc → foldr (λ qb acc → foldr (λ ob acc → pick qa oa qb ob acc) acc bs) acc bs) acc bs) [] bs
    where
    foldr : {A B : Set} → (A → B → B) → B → List A → B
    foldr f z [] = z
    foldr f z (x ∷ xs) = f x (foldr f z xs)

thirteen-runs : length happens ≡ 13
thirteen-runs = refl
