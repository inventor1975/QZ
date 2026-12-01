-- ZTL.ContextClosure — context closure on the positive fragment. Twin of ../ZTL/lean/ContextClosure.lean.
-- On formulas where the atom a occurs only positively, the kernel's T under a = Z is exactly "T in both completions
-- of a" (closure-coincides); outside the fragment it fails (¬¬a); no syntactic criterion characterises it in general;
-- negation normal form is sound but not complete (b ∨ ¬b).
module ZTL.ContextClosure where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover

eqb : ℕ → ℕ → Bool
eqb zero zero = true
eqb zero (suc _) = false
eqb (suc _) zero = false
eqb (suc m) (suc n) = eqb m n

eqb-true : (m n : ℕ) → eqb m n ≡ true → m ≡ n
eqb-true zero zero _ = refl
eqb-true zero (suc _) ()
eqb-true (suc _) zero ()
eqb-true (suc m) (suc n) h = cong suc (eqb-true m n h)

occurs : ℕ → Fm → Bool
occurs a (atom n) = eqb n a
occurs a top = false
occurs a bot = false
occurs a (neg φ) = occurs a φ
occurs a (conj φ ψ) = occurs a φ || occurs a ψ
occurs a (disj φ ψ) = occurs a φ || occurs a ψ
occurs a (imp φ ψ) = occurs a φ || occurs a ψ
occurs a (xor φ ψ) = occurs a φ || occurs a ψ
occurs a (xnor φ ψ) = occurs a φ || occurs a ψ

-- a occurs only positively.
negFree : ℕ → Fm → Bool
negFree a (atom _) = true
negFree a top = true
negFree a bot = true
negFree a (neg φ) = not (occurs a φ)
negFree a (conj φ ψ) = negFree a φ && negFree a ψ
negFree a (disj φ ψ) = negFree a φ && negFree a ψ
negFree a (imp φ ψ) = not (occurs a φ) && negFree a ψ
negFree a (xor φ ψ) = not (occurs a φ || occurs a ψ)
negFree a (xnor φ ψ) = not (occurs a φ || occurs a ψ)

orF : {x y : Bool} → (x || y) ≡ false → (x ≡ false) × (y ≡ false)
orF {false} {false} _ = refl , refl
orF {true} ()
orF {false} {true} ()

andT : {x y : Bool} → (x && y) ≡ true → (x ≡ true) × (y ≡ true)
andT {true} {true} _ = refl , refl
andT {false} ()
andT {true} {false} ()

notT : {x : Bool} → not x ≡ true → x ≡ false
notT {false} _ = refl
notT {true} ()

setA : ℕ → V → (ℕ → V) → ℕ → V
setA a x v n = if eqb n a then x else v n

eqb-refl : (n : ℕ) → eqb n n ≡ true
eqb-refl zero = refl
eqb-refl (suc n) = eqb-refl n

setA-self : (a : ℕ) (x : V) (v : ℕ → V) → setA a x v a ≡ x
setA-self a x v rewrite eqb-refl a = refl

eval-indep : (a : ℕ) (x : V) (v : ℕ → V) (φ : Fm) → occurs a φ ≡ false → evalF (setA a x v) φ ≡ evalF v φ
eval-indep a x v (atom n) h rewrite h = refl
eval-indep a x v top h = refl
eval-indep a x v bot h = refl
eval-indep a x v (neg φ) h = cong znot (eval-indep a x v φ h)
eval-indep a x v (conj φ ψ) h = cong₂ zand (eval-indep a x v φ (fst (orF h))) (eval-indep a x v ψ (snd (orF h)))
eval-indep a x v (disj φ ψ) h = cong₂ zor (eval-indep a x v φ (fst (orF h))) (eval-indep a x v ψ (snd (orF h)))
eval-indep a x v (imp φ ψ) h = cong₂ zimp (eval-indep a x v φ (fst (orF h))) (eval-indep a x v ψ (snd (orF h)))
eval-indep a x v (xor φ ψ) h = cong₂ zxor (eval-indep a x v φ (fst (orF h))) (eval-indep a x v ψ (snd (orF h)))
eval-indep a x v (xnor φ ψ) h = cong₂ zxnor (eval-indep a x v φ (fst (orF h))) (eval-indep a x v ψ (snd (orF h)))

-- Swap the completion an a-independent formula is read under.
swapC : (a : ℕ) (x y : V) (v : ℕ → V) (φ : Fm) → occurs a φ ≡ false → evalF (setA a x v) φ ≡ evalF (setA a y v) φ
swapC a x y v φ h = trans (eval-indep a x v φ h) (sym (eval-indep a y v φ h))

-- Cover lemmas on formulas (explicit valuation and parts: zand/zor/zimp unfold, so they cannot be inferred).
conjT : (w : ℕ → V) (φ ψ : Fm) → evalF w (conj φ ψ) ≡ T → (evalF w φ ≡ T) × (evalF w ψ ≡ T)
conjT w φ ψ = and-T-split (evalF w φ) (evalF w ψ)
conjI : (w : ℕ → V) (φ ψ : Fm) → evalF w φ ≡ T → evalF w ψ ≡ T → evalF w (conj φ ψ) ≡ T
conjI w φ ψ = and-T-intro
disjT : (w : ℕ → V) (φ ψ : Fm) → evalF w (disj φ ψ) ≡ T → (evalF w φ ≡ T) ⊎ (evalF w ψ ≡ T)
disjT w φ ψ = or-T-split (evalF w φ) (evalF w ψ)
disjL : (w : ℕ → V) (φ ψ : Fm) → evalF w φ ≡ T → evalF w (disj φ ψ) ≡ T
disjL w φ ψ = or-T-l (evalF w ψ)
disjR : (w : ℕ → V) (φ ψ : Fm) → evalF w ψ ≡ T → evalF w (disj φ ψ) ≡ T
disjR w φ ψ = or-T-r (evalF w φ)
impT : (w : ℕ → V) (φ ψ : Fm) → evalF w (imp φ ψ) ≡ T → (evalF w φ ≡ F) ⊎ (evalF w ψ ≡ T)
impT w φ ψ = imp-T-split (evalF w φ) (evalF w ψ)
impL : (w : ℕ → V) (φ ψ : Fm) → evalF w φ ≡ F → evalF w (imp φ ψ) ≡ T
impL w φ ψ = imp-T-l (evalF w ψ)
impR : (w : ℕ → V) (φ ψ : Fm) → evalF w ψ ≡ T → evalF w (imp φ ψ) ≡ T
impR w φ ψ = imp-T-r (evalF w φ)

-- Monotonicity in the positive atom.
mono : (a : ℕ) (v : ℕ → V) (φ : Fm) → negFree a φ ≡ true → evalF (setA a F v) φ ≡ T → evalF (setA a T v) φ ≡ T
mono a v (atom n) _ h with eqb n a
... | true = refl
... | false = h
mono a v top _ h = h
mono a v bot _ h = h
mono a v (neg φ) hnf h = trans (cong znot (swapC a T F v φ (notT hnf))) h
mono a v (conj φ ψ) hnf h with conjT (setA a F v) φ ψ h
... | h1 , h2 = conjI (setA a T v) φ ψ (mono a v φ (fst (andT hnf)) h1) (mono a v ψ (snd (andT hnf)) h2)
mono a v (disj φ ψ) hnf h with disjT (setA a F v) φ ψ h
... | inl hl = disjL (setA a T v) φ ψ (mono a v φ (fst (andT hnf)) hl)
... | inr hr = disjR (setA a T v) φ ψ (mono a v ψ (snd (andT hnf)) hr)
mono a v (imp φ ψ) hnf h with impT (setA a F v) φ ψ h
... | inl hl = impL (setA a T v) φ ψ (trans (swapC a T F v φ (notT (fst (andT {not (occurs a φ)} hnf)))) hl)
... | inr hr = impR (setA a T v) φ ψ (mono a v ψ (snd (andT {not (occurs a φ)} hnf)) hr)
mono a v (xor φ ψ) hnf h with orF (notT hnf)
... | o1 , o2 = trans (cong₂ zxor (swapC a T F v φ o1) (swapC a T F v ψ o2)) h
mono a v (xnor φ ψ) hnf h with orF (notT hnf)
... | o1 , o2 = trans (cong₂ zxnor (swapC a T F v φ o1) (swapC a T F v ψ o2)) h

ZnotT : ¬ (Z ≡ T)
ZnotT ()

FnotT : ¬ (F ≡ T)
FnotT ()

-- THE CLOSURE COINCIDES on the positive fragment: T under the mark ⇔ T in both completions.
closure-coincides : (a : ℕ) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → negFree a φ ≡ true →
  (evalF v φ ≡ T) ↔ ((evalF (setA a T v) φ ≡ T) × (evalF (setA a F v) φ ≡ T))
closure-coincides a v hv (atom n) _ with eqb n a in eq
... | true = mk↔ (λ h → ⊥-elim (ZnotT (trans (sym (trans (cong v (eqb-true n a eq)) hv)) h))) (λ h → ⊥-elim (FnotT (snd h)))
... | false = mk↔ (λ h → h , h) fst
closure-coincides a v hv top _ = mk↔ (λ h → h , h) fst
closure-coincides a v hv bot _ = mk↔ (λ h → h , h) fst
closure-coincides a v hv (neg φ) hnf
  rewrite eval-indep a T v φ (notT hnf) | eval-indep a F v φ (notT hnf) = mk↔ (λ h → h , h) fst
closure-coincides a v hv (conj φ ψ) hnf = mk↔ fwd bwd
  where
  cφ = closure-coincides a v hv φ (fst (andT hnf))
  cψ = closure-coincides a v hv ψ (snd (andT hnf))
  fwd : evalF v (conj φ ψ) ≡ T → (evalF (setA a T v) (conj φ ψ) ≡ T) × (evalF (setA a F v) (conj φ ψ) ≡ T)
  fwd h with conjT v φ ψ h
  ... | h1 , h2 = conjI (setA a T v) φ ψ (fst (to cφ h1)) (fst (to cψ h2)) , conjI (setA a F v) φ ψ (snd (to cφ h1)) (snd (to cψ h2))
  bwd : (evalF (setA a T v) (conj φ ψ) ≡ T) × (evalF (setA a F v) (conj φ ψ) ≡ T) → evalF v (conj φ ψ) ≡ T
  bwd (hT , hF) with conjT (setA a T v) φ ψ hT | conjT (setA a F v) φ ψ hF
  ... | t1 , t2 | f1 , f2 = conjI v φ ψ (from cφ (t1 , f1)) (from cψ (t2 , f2))
closure-coincides a v hv (disj φ ψ) hnf = mk↔ fwd bwd
  where
  nφ = fst (andT hnf)
  nψ = snd (andT hnf)
  cφ = closure-coincides a v hv φ nφ
  cψ = closure-coincides a v hv ψ nψ
  fwd : evalF v (disj φ ψ) ≡ T → (evalF (setA a T v) (disj φ ψ) ≡ T) × (evalF (setA a F v) (disj φ ψ) ≡ T)
  fwd h with disjT v φ ψ h
  ... | inl hl = disjL (setA a T v) φ ψ (fst (to cφ hl)) , disjL (setA a F v) φ ψ (snd (to cφ hl))
  ... | inr hr = disjR (setA a T v) φ ψ (fst (to cψ hr)) , disjR (setA a F v) φ ψ (snd (to cψ hr))
  bwd : (evalF (setA a T v) (disj φ ψ) ≡ T) × (evalF (setA a F v) (disj φ ψ) ≡ T) → evalF v (disj φ ψ) ≡ T
  bwd (hT , hF) with disjT (setA a F v) φ ψ hF
  ... | inl hl = disjL v φ ψ (from cφ (mono a v φ nφ hl , hl))
  ... | inr hr = disjR v φ ψ (from cψ (mono a v ψ nψ hr , hr))
closure-coincides a v hv (imp φ ψ) hnf = mk↔ fwd bwd
  where
  ho = notT (fst (andT {not (occurs a φ)} hnf))
  nψ = snd (andT {not (occurs a φ)} hnf)
  cψ = closure-coincides a v hv ψ nψ
  fwd : evalF v (imp φ ψ) ≡ T → (evalF (setA a T v) (imp φ ψ) ≡ T) × (evalF (setA a F v) (imp φ ψ) ≡ T)
  fwd h with impT v φ ψ h
  ... | inl hl = impL (setA a T v) φ ψ (trans (eval-indep a T v φ ho) hl) , impL (setA a F v) φ ψ (trans (eval-indep a F v φ ho) hl)
  ... | inr hr = impR (setA a T v) φ ψ (fst (to cψ hr)) , impR (setA a F v) φ ψ (snd (to cψ hr))
  bwd : (evalF (setA a T v) (imp φ ψ) ≡ T) × (evalF (setA a F v) (imp φ ψ) ≡ T) → evalF v (imp φ ψ) ≡ T
  bwd (hT , hF) with impT (setA a F v) φ ψ hF
  ... | inl hl = impL v φ ψ (trans (sym (eval-indep a F v φ ho)) hl)
  ... | inr hr = impR v φ ψ (from cψ (mono a v ψ nψ hr , hr))
closure-coincides a v hv (xor φ ψ) hnf with orF (notT hnf)
... | o1 , o2 rewrite eval-indep a T v φ o1 | eval-indep a T v ψ o2 | eval-indep a F v φ o1 | eval-indep a F v ψ o2 = mk↔ (λ h → h , h) fst
closure-coincides a v hv (xnor φ ψ) hnf with orF (notT hnf)
... | o1 , o2 rewrite eval-indep a T v φ o1 | eval-indep a T v ψ o2 | eval-indep a F v φ o1 | eval-indep a F v ψ o2 = mk↔ (λ h → h , h) fst

allZ : ℕ → V
allZ _ = Z

-- Outside the fragment it fails: ¬¬a under a = Z is T, but F in the completion a = F.
outside-fragment-fails : Σ ℕ (λ a → Σ (ℕ → V) (λ v → Σ Fm (λ φ →
  (v a ≡ Z) × (negFree a φ ≡ false) × (evalF v φ ≡ T) × ¬ (evalF (setA a F v) φ ≡ T))))
outside-fragment-fails = 0 , allZ , neg (neg (atom 0)) , refl , refl , refl , (λ ())

vF0 vT0 : ℕ → V
vF0 n = if eqb n 0 then F else Z
vT0 n = if eqb n 0 then T else Z

-- No syntactic characterisation: one formula, two valuations agreeing at a, opposite closure behaviour.
no-syntactic-characterisation : Σ Fm (λ φ → Σ ℕ (λ a → Σ (ℕ → V) (λ v → Σ (ℕ → V) (λ w →
  (v a ≡ Z) × (w a ≡ Z) ×
  ((evalF v φ ≡ T) × (evalF (setA a T v) φ ≡ T) × (evalF (setA a F v) φ ≡ T)) ×
  ((evalF w φ ≡ T) × ¬ (evalF (setA a T w) φ ≡ T))))))
no-syntactic-characterisation = neg (conj (atom 0) (atom 1)) , 1 , vF0 , vT0 , refl , refl , (refl , refl , refl) , (refl , (λ ()))

isLit : Fm → Bool
isLit (atom _) = true
isLit top = false
isLit bot = false
isLit (neg _) = false
isLit (conj _ _) = false
isLit (disj _ _) = false
isLit (imp _ _) = false
isLit (xor _ _) = false
isLit (xnor _ _) = false

isNNF : Fm → Bool
isNNF (atom _) = true
isNNF top = true
isNNF bot = true
isNNF (neg φ) = isLit φ
isNNF (conj φ ψ) = isNNF φ && isNNF ψ
isNNF (disj φ ψ) = isNNF φ && isNNF ψ
isNNF (imp _ _) = false
isNNF (xor _ _) = false
isNNF (xnor _ _) = false

-- NNF IS SOUND: a T under the mark survives every value of the marked atom.
normal-form-sound : (a : ℕ) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → isNNF φ ≡ true → evalF v φ ≡ T → (x : V) → evalF (setA a x v) φ ≡ T
normal-form-sound a v hv (atom n) _ h x with eqb n a in eq
... | true = ⊥-elim (ZnotT (trans (sym (trans (cong v (eqb-true n a eq)) hv)) h))
... | false = h
normal-form-sound a v hv top _ h x = h
normal-form-sound a v hv bot _ h x = h
normal-form-sound a v hv (neg (atom n)) _ h x with eqb n a in eq
... | true = ⊥-elim (FnotT (trans (sym (cong znot (trans (cong v (eqb-true n a eq)) hv))) h))
... | false = h
normal-form-sound a v hv (neg top) ()
normal-form-sound a v hv (neg bot) ()
normal-form-sound a v hv (neg (neg _)) ()
normal-form-sound a v hv (neg (conj _ _)) ()
normal-form-sound a v hv (neg (disj _ _)) ()
normal-form-sound a v hv (neg (imp _ _)) ()
normal-form-sound a v hv (neg (xor _ _)) ()
normal-form-sound a v hv (neg (xnor _ _)) ()
normal-form-sound a v hv (conj φ ψ) hnf h x with conjT v φ ψ h
... | h1 , h2 = conjI (setA a x v) φ ψ (normal-form-sound a v hv φ (fst (andT hnf)) h1 x) (normal-form-sound a v hv ψ (snd (andT hnf)) h2 x)
normal-form-sound a v hv (disj φ ψ) hnf h x with disjT v φ ψ h
... | inl hl = disjL (setA a x v) φ ψ (normal-form-sound a v hv φ (fst (andT hnf)) hl x)
... | inr hr = disjR (setA a x v) φ ψ (normal-form-sound a v hv ψ (snd (andT hnf)) hr x)
normal-form-sound a v hv (imp _ _) ()
normal-form-sound a v hv (xor _ _) ()
normal-form-sound a v hv (xnor _ _) ()

-- … AND NOT COMPLETE: b ∨ ¬b is in NNF and upheld by both completions, yet the kernel refuses it.
normal-form-incomplete : Σ ℕ (λ a → Σ (ℕ → V) (λ v → Σ Fm (λ φ →
  (v a ≡ Z) × (isNNF φ ≡ true) × ((evalF (setA a T v) φ ≡ T) × (evalF (setA a F v) φ ≡ T)) × ¬ (evalF v φ ≡ T))))
normal-form-incomplete = 0 , allZ , disj (atom 0) (neg (atom 0)) , refl , refl , (refl , refl) , (λ ())
