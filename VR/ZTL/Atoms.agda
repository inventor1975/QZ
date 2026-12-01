{-# OPTIONS --guardedness #-}
-- VR.ZTL.Atoms — VR Part II, step (а): the operational set universe raised onto ZTL — witnessed identity as
-- zero-trust atoms. Twin of ../VR/VRCycle/VR/ZTL/Atoms.lean. Lean's VR/ZTL/Kernel.lean is a pinned copy of the ZTL
-- kernel; here it IS ZTL.Values (VR imports ZTL; ZTL never imports VR — the guard checks it).
-- Formula constructors prefixed f (fatom fnot fand for fimp fxor fxnor): `not` is Bool's.
module VR.ZTL.Atoms where

open import Prelude.Base
open import Prelude.Level using (⊥ℓ-elim; lzero)
open import ZTL.Values using (T; F; Z; znot; zand; zor; zimp; zxor; zxnor) renaming (V to ZV)
open import VR.Sets.Op.Pointed using (OpSet; Equiv; Mem; equiv-refl; equiv-symm; equiv-trans; quine; IsGrounded; quine-not-grounded; quine-self-mem)
open import VR.Sets.Op.Builder using (not-mem-emptySup)
open import VR.Sets.Op.Omega using (vn)
open import VR.Sets.Op.Extensionality using (equiv-iff-same-mem)
open import VR.Sets.Op.Becoming using (vn-inj)
import Prelude.Level as L

-- A ZTL verdict on the identity atom x ≈ y, carried WITH its certificate.
data EqVerdict {ℓ : Level} (x y : OpSet ℓ) : Set ℓ where
  earnedT : Equiv x y → EqVerdict x y
  earnedF : (Equiv x y → ⊥) → EqVerdict x y
  unexamined : EqVerdict x y

val : {ℓ : Level} {x y : OpSet ℓ} → EqVerdict x y → ZV
val (earnedT _) = T
val (earnedF _) = F
val unexamined = Z

-- The zero-trust start: before examination the atom is worth Z.
zero-trust-start : {ℓ : Level} (x y : OpSet ℓ) → val (unexamined {x = x} {y}) ≡ Z
zero-trust-start x y = refl

-- Soundness of T and of F, by the shape of the type.
sound-T : {ℓ : Level} {x y : OpSet ℓ} (v : EqVerdict x y) → val v ≡ T → Equiv x y
sound-T (earnedT w) _ = w
sound-T (earnedF _) ()
sound-T unexamined ()

sound-F : {ℓ : Level} {x y : OpSet ℓ} (v : EqVerdict x y) → val v ≡ F → Equiv x y → ⊥
sound-F (earnedF w) _ = w
sound-F (earnedT _) ()
sound-F unexamined ()

-- refl: identity with oneself is always earnable.
vrefl : {ℓ : Level} (x : OpSet ℓ) → EqVerdict x x
vrefl x = earnedT (equiv-refl x)

refl-val : {ℓ : Level} (x : OpSet ℓ) → val (vrefl x) ≡ T
refl-val x = refl

-- symm: verdicts preserved.
vsymm : {ℓ : Level} {x y : OpSet ℓ} → EqVerdict x y → EqVerdict y x
vsymm (earnedT w) = earnedT (equiv-symm w)
vsymm (earnedF w) = earnedF (λ h → w (equiv-symm h))
vsymm unexamined = unexamined

symm-val : {ℓ : Level} {x y : OpSet ℓ} (v : EqVerdict x y) → val (vsymm v) ≡ val v
symm-val (earnedT _) = refl
symm-val (earnedF _) = refl
symm-val unexamined = refl

-- trans on earned T: composition of the carried witnesses.
composeT : {ℓ : Level} {x y z : OpSet ℓ} (v : EqVerdict x y) (w : EqVerdict y z) → val v ≡ T → val w ≡ T → EqVerdict x z
composeT v w hv hw = earnedT (equiv-trans (sound-T v hv) (sound-T w hw))

composeT-val : {ℓ : Level} {x y z : OpSet ℓ} (v : EqVerdict x y) (w : EqVerdict y z) (hv : val v ≡ T) (hw : val w ≡ T) → val (composeT v w hv hw) ≡ T
composeT-val v w hv hw = refl

-- The identity verdict on the operational naturals: decided for every pair.
vnVerdict : (n m : ℕ) → EqVerdict (vn n) (vn m)
vnVerdict n m with n ≟ℕ m
... | yes refl = earnedT (equiv-refl (vn n))
... | no h = earnedF (λ e → h (vn-inj e))

-- TOTALITY: on the vn register no identity atom stays Z.
vnVerdict-ne-Z : (n m : ℕ) → ¬ (val (vnVerdict n m) ≡ Z)
vnVerdict-ne-Z n m with n ≟ℕ m
... | yes refl = λ ()
... | no h = λ ()

-- CLASSICALITY: T exactly on the true identities.
vnVerdict-T-iff : (n m : ℕ) → (val (vnVerdict n m) ≡ T) ↔ (n ≡ m)
vnVerdict-T-iff n m with n ≟ℕ m
... | yes refl = mk↔ (λ _ → refl) (λ _ → refl)
... | no h = mk↔ (λ ()) (λ hm → ⊥-elim (h hm))

-- The Quine atom earns its identity while ungrounded: groundedness of the SET and earnability of its IDENTITY are
-- orthogonal.
quine-orthogonality : (IsGrounded (quine {lzero}) → ⊥) × (val (vrefl (quine {lzero})) ≡ T)
quine-orthogonality = (λ h → ⊥ℓ-elim (quine-not-grounded h)) , refl

-- Apartness across the divide: Ω reveals a member, ∅ reveals none.
quine-not-equiv-vn0 : Equiv (quine {lzero}) (vn 0) → ⊥
quine-not-equiv-vn0 h = ⊥ℓ-elim (not-mem-emptySup (quine {lzero}) (L.to (L.to equiv-iff-same-mem h quine) quine-self-mem))

quineVsEmpty : EqVerdict (quine {lzero}) (vn 0)
quineVsEmpty = earnedF quine-not-equiv-vn0

quineVsEmpty-val : val quineVsEmpty ≡ F
quineVsEmpty-val = refl

------------------------------------------------------------------------
-- Formulas over abstract atoms; the fully earned register is classical

data Fm (α : Set) : Set where
  fatom : α → Fm α
  fnot : Fm α → Fm α
  fand for fimp fxor fxnor : Fm α → Fm α → Fm α

evalV : {α : Set} → (α → ZV) → Fm α → ZV
evalV env (fatom a) = env a
evalV env (fnot φ) = znot (evalV env φ)
evalV env (fand φ ψ) = zand (evalV env φ) (evalV env ψ)
evalV env (for φ ψ) = zor (evalV env φ) (evalV env ψ)
evalV env (fimp φ ψ) = zimp (evalV env φ) (evalV env ψ)
evalV env (fxor φ ψ) = zxor (evalV env φ) (evalV env ψ)
evalV env (fxnor φ ψ) = zxnor (evalV env φ) (evalV env ψ)

-- The classical reading over the facts.
Truth : {α : Set} → (α → Set) → Fm α → Set
Truth fact (fatom a) = fact a
Truth fact (fnot φ) = ¬ Truth fact φ
Truth fact (fand φ ψ) = Truth fact φ × Truth fact ψ
Truth fact (for φ ψ) = Truth fact φ ⊎ Truth fact ψ
Truth fact (fimp φ ψ) = Truth fact φ → Truth fact ψ
Truth fact (fxor φ ψ) = ¬ (Truth fact φ ↔ Truth fact ψ)
Truth fact (fxnor φ ψ) = Truth fact φ ↔ Truth fact ψ

-- Decided v P: v is an earned, truthful verdict on P.
Decided : ZV → Set → Set
Decided v P = ((v ≡ T) × P) ⊎ ((v ≡ F) × ¬ P)

dnot : {a : ZV} {P : Set} → Decided a P → Decided (znot a) (¬ P)
dnot (inl (refl , hp)) = inr (refl , (λ hn → hn hp))
dnot (inr (refl , hp)) = inl (refl , hp)

dand : {a b : ZV} {P Q : Set} → Decided a P → Decided b Q → Decided (zand a b) (P × Q)
dand (inl (refl , hp)) (inl (refl , hq)) = inl (refl , hp , hq)
dand (inl (refl , hp)) (inr (refl , hq)) = inr (refl , (λ h → hq (snd h)))
dand (inr (refl , hp)) (inl (refl , hq)) = inr (refl , (λ h → hp (fst h)))
dand (inr (refl , hp)) (inr (refl , hq)) = inr (refl , (λ h → hp (fst h)))

dor : {a b : ZV} {P Q : Set} → Decided a P → Decided b Q → Decided (zor a b) (P ⊎ Q)
dor (inl (refl , hp)) (inl (refl , hq)) = inl (refl , inl hp)
dor (inl (refl , hp)) (inr (refl , hq)) = inl (refl , inl hp)
dor (inr (refl , hp)) (inl (refl , hq)) = inl (refl , inr hq)
dor (inr (refl , hp)) (inr (refl , hq)) = inr (refl , (λ { (inl x) → hp x ; (inr y) → hq y }))

dimp : {a b : ZV} {P Q : Set} → Decided a P → Decided b Q → Decided (zimp a b) (P → Q)
dimp (inl (refl , hp)) (inl (refl , hq)) = inl (refl , (λ _ → hq))
dimp (inl (refl , hp)) (inr (refl , hq)) = inr (refl , (λ h → hq (h hp)))
dimp (inr (refl , hp)) (inl (refl , hq)) = inl (refl , (λ hp' → ⊥-elim (hp hp')))
dimp (inr (refl , hp)) (inr (refl , hq)) = inl (refl , (λ hp' → ⊥-elim (hp hp')))

dxor : {a b : ZV} {P Q : Set} → Decided a P → Decided b Q → Decided (zxor a b) (¬ (P ↔ Q))
dxor (inl (refl , hp)) (inl (refl , hq)) = inr (refl , (λ hn → hn (mk↔ (λ _ → hq) (λ _ → hp))))
dxor (inl (refl , hp)) (inr (refl , hq)) = inl (refl , (λ hiff → hq (to hiff hp)))
dxor (inr (refl , hp)) (inl (refl , hq)) = inl (refl , (λ hiff → hp (from hiff hq)))
dxor (inr (refl , hp)) (inr (refl , hq)) = inr (refl , (λ hn → hn (mk↔ (λ hp' → ⊥-elim (hp hp')) (λ hq' → ⊥-elim (hq hq')))))

dxnor : {a b : ZV} {P Q : Set} → Decided a P → Decided b Q → Decided (zxnor a b) (P ↔ Q)
dxnor (inl (refl , hp)) (inl (refl , hq)) = inl (refl , mk↔ (λ _ → hq) (λ _ → hp))
dxnor (inl (refl , hp)) (inr (refl , hq)) = inr (refl , (λ hiff → hq (to hiff hp)))
dxnor (inr (refl , hp)) (inl (refl , hq)) = inr (refl , (λ hiff → hp (from hiff hq)))
dxnor (inr (refl , hp)) (inr (refl , hq)) = inl (refl , mk↔ (λ hp' → ⊥-elim (hp hp')) (λ hq' → ⊥-elim (hq hq')))

-- THE FULLY-EARNED REGISTER IS CLASSICAL: over decided truthful atoms, every formula's greedy ZTL value is decided
-- and truthful — the zero-trust connectives neither lie nor refuse.
earned-register-classical : {α : Set} (env : α → ZV) (fact : α → Set) → ((a : α) → Decided (env a) (fact a)) →
  (φ : Fm α) → Decided (evalV env φ) (Truth fact φ)
earned-register-classical env fact h (fatom a) = h a
earned-register-classical env fact h (fnot φ) = dnot (earned-register-classical env fact h φ)
earned-register-classical env fact h (fand φ ψ) = dand (earned-register-classical env fact h φ) (earned-register-classical env fact h ψ)
earned-register-classical env fact h (for φ ψ) = dor (earned-register-classical env fact h φ) (earned-register-classical env fact h ψ)
earned-register-classical env fact h (fimp φ ψ) = dimp (earned-register-classical env fact h φ) (earned-register-classical env fact h ψ)
earned-register-classical env fact h (fxor φ ψ) = dxor (earned-register-classical env fact h φ) (earned-register-classical env fact h ψ)
earned-register-classical env fact h (fxnor φ ψ) = dxnor (earned-register-classical env fact h φ) (earned-register-classical env fact h ψ)

-- Corollary: over a fully-earned register no formula refuses …
earned-register-ne-Z : {α : Set} (env : α → ZV) (fact : α → Set) → ((a : α) → Decided (env a) (fact a)) → (φ : Fm α) → ¬ (evalV env φ ≡ Z)
earned-register-ne-Z env fact h φ with earned-register-classical env fact h φ
... | inl (he , _) = λ hz → noTZ (trans (sym he) hz)
  where
  noTZ : ¬ (T ≡ Z)
  noTZ ()
... | inr (he , _) = λ hz → noFZ (trans (sym he) hz)
  where
  noFZ : ¬ (F ≡ Z)
  noFZ ()

-- … and T means exactly truth.
earned-register-T-iff : {α : Set} (env : α → ZV) (fact : α → Set) → ((a : α) → Decided (env a) (fact a)) → (φ : Fm α) →
  (evalV env φ ≡ T) ↔ Truth fact φ
earned-register-T-iff env fact h φ with earned-register-classical env fact h φ
... | inl (he , hp) = mk↔ (λ _ → hp) (λ _ → he)
... | inr (he , hp) = mk↔ (λ hT → ⊥-elim (noFT (trans (sym he) hT))) (λ ht → ⊥-elim (hp ht))
  where
  noFT : ¬ (F ≡ T)
  noFT ()
