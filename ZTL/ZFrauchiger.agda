-- ZTL.ZFrauchiger — the Frauchiger–Renner chain under ZTL's time. Frauchiger & Renner's state is Hardy's: with the
-- record of Fbar's coin r (h, t) and F's spin z (dn, up), Ψ ∝ |h,dn⟩ + |t,dn⟩ + |t,up⟩. Four agents chain three
-- probability-1 statements S3, S2, S1, and W gets ok in 1/12 of the runs. THE PHYSICS, exactly in integers: the
-- contested run happens; S3 holds after okb, S2 and S1 there with 1/2 only; with Fbar's record copied first, S3 holds
-- with 1/3 only; the record's projector and Wbar's question do not commute. THE LOGIC: whenever Fbar's record has
-- expired (atom 4 is Z) the chain is never earned; the measured run is OPEN (F now, not refuted); with the copy it is
-- REFUTED; the control (Wbar reads in the record's own basis) is EARNED. PREMISE, said: that a record measured in a
-- non-commuting basis EXPIRES is the rule — read off the commutator, not derived from the logic.
-- Twin of ../ZTL/lean/ZFrauchiger.lean.
module ZTL.ZFrauchiger where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZTime using (Marking; Refines; Hereditary)
open import ZTL.Hardy using (S; sadd; smul; seq; one; zero'; neg1; M2; mmul; meq; pZ1; pXm2; incompatible)

------------------------------------------------------------------------
-- The physics, in integers

psiFR : Bool → Bool → S
psiFR false false = one
psiFR false true = zero'
psiFR true false = one
psiFR true true = one

okb ok fail : Bool → S
okb false = one
okb true = neg1
ok false = one
ok true = neg1
fail false = one
fail true = one

ampOkOk : S
ampOkOk =
  sadd (sadd (smul (smul (okb false) (ok false)) (psiFR false false))
             (smul (smul (okb false) (ok true)) (psiFR false true)))
       (sadd (smul (smul (okb true) (ok false)) (psiFR true false))
             (smul (smul (okb true) (ok true)) (psiFR true true)))

-- The contested run happens: amp = 1, P = 1/12.
contradiction-run : seq ampOkOk one ≡ true
contradiction-run = refl

-- The state Wbar's okb leaves on L.
post : Bool → S
post z = sadd (smul (okb false) (psiFR false z)) (smul (okb true) (psiFR true z))

s3-after-okb : (seq (post false) zero' ≡ true) × (seq (post true) zero' ≡ false)
s3-after-okb = refl , refl

infixl 6 _∸_
_∸_ : ℕ → ℕ → ℕ
m ∸ zero = m
zero ∸ suc n = zero
suc m ∸ suc n = m ∸ n

-- Squared magnitude of a signed integer.
sq : S → ℕ
sq x = fst x * fst x + snd x * snd x ∸ 2 * fst x * snd x

s2-s1-after-okb : (sq (okb true) * 2 ≡ sq (okb false) + sq (okb true)) × (sq (fail true) * 2 ≡ sq (fail false) + sq (fail true))
s2-s1-after-okb = refl , refl

-- Fbar's record copied to E (e = r).
psiC : Bool → Bool → Bool → S
psiC false false z = psiFR false z
psiC true true z = psiFR true z
psiC false true _ = zero'
psiC true false _ = zero'

postC : Bool → Bool → S
postC e z = sadd (smul (okb false) (psiC false e z)) (smul (okb true) (psiC true e z))

-- With the copy, S3 holds with 1/3 only.
copy-s3 : (3 * (sq (postC false true) + sq (postC true true)) ≡
             sq (postC false false) + sq (postC false true) + sq (postC true false) + sq (postC true true)) ×
          (sq (postC false true) + sq (postC true true) ≡ 1)
copy-s3 = refl , refl

record-erased : meq (mmul pZ1 pXm2) (mmul pXm2 pZ1) ≡ false
record-erased = incompatible

------------------------------------------------------------------------
-- The logic. Atoms: 0 Wbar got okb, 1 S3, 2 F saw up, 3 S2, 4 Fbar saw t, 5 S1.

chainFR : Fm
chainFR = conj (atom 0) (conj (atom 1) (conj (atom 2) (conj (atom 3) (conj (atom 4) (atom 5)))))

chainV : V → V → V → V → V → V → V
chainV a b c d e f = zand a (zand b (zand c (zand d (zand e f))))

chain-eval : (m : Marking) → evalF m chainFR ≡ chainV (m 0) (m 1) (m 2) (m 3) (m 4) (m 5)
chain-eval m = refl

-- m with atom 4 (Fbar's record) set to F.
kill4 : Marking → Marking
kill4 m zero = m zero
kill4 m (suc zero) = m 1
kill4 m (suc (suc zero)) = m 2
kill4 m (suc (suc (suc zero))) = m 3
kill4 m (suc (suc (suc (suc zero)))) = F
kill4 m (suc (suc (suc (suc (suc n))))) = m (suc (suc (suc (suc (suc n)))))

kill4-refines : (m : Marking) → m 4 ≡ Z → Refines (kill4 m) m
kill4-refines m h zero hn = refl
kill4-refines m h (suc zero) hn = refl
kill4-refines m h (suc (suc zero)) hn = refl
kill4-refines m h (suc (suc (suc zero))) hn = refl
kill4-refines m h (suc (suc (suc (suc zero)))) hn = ⊥-elim (hn h)
kill4-refines m h (suc (suc (suc (suc (suc n))))) hn = refl

zandF-l : (x : V) → zand F x ≡ F
zandF-l T = refl
zandF-l F = refl
zandF-l Z = refl

zandF-r : (x : V) → zand x F ≡ F
zandF-r T = refl
zandF-r F = refl
zandF-r Z = refl

-- A conjunction with an F conjunct is F, whatever the rest.
chainV-F5 : (a b c d f : V) → chainV a b c d F f ≡ F
chainV-F5 a b c d f =
  trans (cong (λ t → zand a (zand b (zand c (zand d t)))) (zandF-l f))
  (trans (cong (λ t → zand a (zand b (zand c t))) (zandF-r d))
  (trans (cong (λ t → zand a (zand b t)) (zandF-r c))
  (trans (cong (zand a) (zandF-r b)) (zandF-r a))))

-- THE THEOREM: no conclusion is earned through an expired record.
expired-never-earns : (m : Marking) → m 4 ≡ Z → ¬ ((evalF m chainFR ≡ T) × Hereditary chainFR m)
expired-never-earns m h (hT , hH) = F≢T (trans (sym (chainV-F5 (m 0) (m 1) (m 2) (m 3) (m 5))) (trans e hT))
  where
  e : evalF (kill4 m) chainFR ≡ evalF m chainFR
  e = hH (kill4 m) (kill4-refines m h)
  F≢T : ¬ (F ≡ T)
  F≢T ()

-- The run fr.py grounds at tick 15: atoms 0, 1, 2 T; Fbar's record, S2, S1 expired (Z).
paradox : Marking
paradox zero = T
paradox (suc zero) = T
paradox (suc (suc zero)) = T
paradox (suc (suc (suc _))) = Z

allT : Marking
allT _ = T

-- OPEN: F now, and not refuted — the refinement with every expired atom T makes the chain T.
paradox-open : (evalF paradox chainFR ≡ F) × (evalF allT chainFR ≡ T) × Refines allT paradox
paradox-open = refl , refl , r
  where
  r : Refines allT paradox
  r zero _ = refl
  r (suc zero) _ = refl
  r (suc (suc zero)) _ = refl
  r (suc (suc (suc n))) hn = ⊥-elim (hn refl)

-- With the copy: S3 is F by the physics, the record stands (T), the rest T.
copyRun : Marking
copyRun zero = T
copyRun (suc zero) = F
copyRun (suc (suc _)) = T

-- REFUTED: F along every refinement (no atom is Z, so every refinement is the run itself).
copy-refuted : (evalF copyRun chainFR ≡ F) × Hereditary chainFR copyRun
copy-refuted = refl , λ m' h →
  cong₂ (λ a b → zand a b) (h 0 (λ ()))
  (cong₂ (λ a b → zand a b) (h 1 (λ ()))
  (cong₂ (λ a b → zand a b) (h 2 (λ ()))
  (cong₂ (λ a b → zand a b) (h 3 (λ ()))
  (cong₂ zand (h 4 (λ ())) (h 5 (λ ()))))))

-- The control: Wbar reads the record in its own basis — nothing expires; W's chain is earned.
controlChain : Fm
controlChain = conj (atom 4) (atom 5)

control-earned : (evalF allT controlChain ≡ T) × Hereditary controlChain allT
control-earned = refl , λ m' h → cong₂ zand (h 4 (λ ())) (h 5 (λ ()))
