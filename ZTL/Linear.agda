-- ZTL.Linear — what the greedy register can lose, and what it cannot: the axis is MULTIPLICITY. linear-no-loss: if the
-- withheld atom a occurs at most once in φ, v a = Z, and both completions give the same classical x, the verdict is x —
-- the judge can lose a truth only where the same dirty ground is mentioned twice. (Single occurrence does NOT make kernel
-- and completion coincide outright: ¬¬p over-grants with one occurrence — over-grants need a negation over the mark,
-- losses need the mark twice.) Twin of ../ZTL/lean/Linear.lean; the five binary cases are one generic step (module Bin),
-- whose finite table facts (absorption, never Z) are Boolean checks at instantiation.
module ZTL.Linear where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Cover using (not-T-to)
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; occurs; setA; setA-self; eval-indep)

-- How many times the atom occurs.
occCount : ℕ → Fm → ℕ
occCount a (atom k) = if eqb k a then 1 else 0
occCount a top = 0
occCount a bot = 0
occCount a (neg φ) = occCount a φ
occCount a (conj φ ψ) = occCount a φ + occCount a ψ
occCount a (disj φ ψ) = occCount a φ + occCount a ψ
occCount a (imp φ ψ) = occCount a φ + occCount a ψ
occCount a (xor φ ψ) = occCount a φ + occCount a ψ
occCount a (xnor φ ψ) = occCount a φ + occCount a ψ

z2 : {p q : ℕ} → p + q ≡ 0 → (p ≡ 0) × (q ≡ 0)
z2 {zero} {zero} _ = refl , refl
z2 {zero} {suc _} ()
z2 {suc _} ()

or-ff : {p q : Bool} → p ≡ false → q ≡ false → (p || q) ≡ false
or-ff refl refl = refl

-- Zero occurrences is exactly not occurring.
occCount-zero-iff : (a : ℕ) (φ : Fm) → occCount a φ ≡ 0 → occurs a φ ≡ false
occCount-zero-iff a (atom k) h with eqb k a
... | true = ⊥-elim (one≢zero h)
  where
  one≢zero : ¬ (1 ≡ 0)
  one≢zero ()
... | false = refl
occCount-zero-iff a top _ = refl
occCount-zero-iff a bot _ = refl
occCount-zero-iff a (neg φ) h = occCount-zero-iff a φ h
occCount-zero-iff a (conj φ ψ) h = or-ff (occCount-zero-iff a φ (fst (z2 h))) (occCount-zero-iff a ψ (snd (z2 {occCount a φ} h)))
occCount-zero-iff a (disj φ ψ) h = or-ff (occCount-zero-iff a φ (fst (z2 h))) (occCount-zero-iff a ψ (snd (z2 {occCount a φ} h)))
occCount-zero-iff a (imp φ ψ) h = or-ff (occCount-zero-iff a φ (fst (z2 h))) (occCount-zero-iff a ψ (snd (z2 {occCount a φ} h)))
occCount-zero-iff a (xor φ ψ) h = or-ff (occCount-zero-iff a φ (fst (z2 h))) (occCount-zero-iff a ψ (snd (z2 {occCount a φ} h)))
occCount-zero-iff a (xnor φ ψ) h = or-ff (occCount-zero-iff a φ (fst (z2 h))) (occCount-zero-iff a ψ (snd (z2 {occCount a φ} h)))

------------------------------------------------------------------------
-- The finite facts the binary cases turn on

cls-ne-Z : {y : V} → (y ≡ T) ⊎ (y ≡ F) → ¬ (y ≡ Z)
cls-ne-Z (inl refl) ()
cls-ne-Z (inr refl) ()

-- No connective ever returns the mark.
znot-ne-Z : (y : V) → ¬ (znot y ≡ Z)
znot-ne-Z y = cls-ne-Z (lift1-classical not y)

lift2-ne-Z : (g : Bool → Bool → Bool) (y w : V) → ¬ (lift2 g y w ≡ Z)
lift2-ne-Z g y w = cls-ne-Z (lift2-classical g y w)

setA-miss : (a : ℕ) (x : V) (v : ℕ → V) (k : ℕ) → eqb k a ≡ false → setA a x v k ≡ v k
setA-miss a x v k e rewrite e = refl

TZ : ¬ (T ≡ Z)
TZ ()
FZ : ¬ (F ≡ Z)
FZ ()
TF : ¬ (T ≡ F)
TF ()

-- Z is reachable only at a bare atom, so a subformula reading Z under one completion reads Z under the other and under v.
z-pins-gen : (a : ℕ) (v : ℕ → V) (c d : V) → ¬ (c ≡ Z) → (φ : Fm) → evalF (setA a c v) φ ≡ Z → (evalF v φ ≡ Z) × (evalF (setA a d v) φ ≡ Z)
z-pins-gen a v c d hc (atom k) h with eqb k a in e
... | true = ⊥-elim (hc h)
... | false = h , h
z-pins-gen a v c d hc top ()
z-pins-gen a v c d hc bot ()
z-pins-gen a v c d hc (neg φ) h = ⊥-elim (znot-ne-Z (evalF (setA a c v) φ) h)
z-pins-gen a v c d hc (conj φ ψ) h = ⊥-elim (lift2-ne-Z _&&_ (evalF (setA a c v) φ) (evalF (setA a c v) ψ) h)
z-pins-gen a v c d hc (disj φ ψ) h = ⊥-elim (lift2-ne-Z _||_ (evalF (setA a c v) φ) (evalF (setA a c v) ψ) h)
z-pins-gen a v c d hc (imp φ ψ) h = ⊥-elim (lift2-ne-Z (λ p q → not p || q) (evalF (setA a c v) φ) (evalF (setA a c v) ψ) h)
z-pins-gen a v c d hc (xor φ ψ) h = ⊥-elim (lift2-ne-Z _!=B_ (evalF (setA a c v) φ) (evalF (setA a c v) ψ) h)
z-pins-gen a v c d hc (xnor φ ψ) h = ⊥-elim (lift2-ne-Z _==B_ (evalF (setA a c v) φ) (evalF (setA a c v) ψ) h)

z-pins : (a : ℕ) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → evalF (setA a T v) φ ≡ Z → (evalF v φ ≡ Z) × (evalF (setA a F v) φ ≡ Z)
z-pins a v _ = z-pins-gen a v T F TZ

z-pins' : (a : ℕ) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → evalF (setA a F v) φ ≡ Z → (evalF v φ ≡ Z) × (evalF (setA a T v) φ ≡ Z)
z-pins' a v _ = z-pins-gen a v F T FZ

-- A value the judge could return as a verdict.
isClassical : V → Bool
isClassical T = true
isClassical F = true
isClassical Z = false

------------------------------------------------------------------------
-- The step, generic in the connective

module Steps (a : ℕ) (v : ℕ → V) (hv : v a ≡ Z) where

  LNL : Fm → Set
  LNL φ = occCount a φ ≤ 1 → (x : V) → isClassical x ≡ true → evalF (setA a T v) φ ≡ x → evalF (setA a F v) φ ≡ x → evalF v φ ≡ x

  module Bin (G : V → V → V) (absR : (l : V) → G l T ≡ G l F → G l Z ≡ G l T) (absL : (r : V) → G T r ≡ G F r → G Z r ≡ G T r) where

    -- One side fixed at l; the other side ψ is linear.
    side : (ψ : Fm) → LNL ψ → occCount a ψ ≤ 1 → (l x : V) → isClassical x ≡ true → (rT rF : V) →
      evalF (setA a T v) ψ ≡ rT → evalF (setA a F v) ψ ≡ rF → G l rT ≡ x → G l rF ≡ x → G l (evalF v ψ) ≡ x
    side ψ ih hψ l x hx T T hrT hrF eT eF = trans (cong (G l) (ih hψ T refl hrT hrF)) eT
    side ψ ih hψ l x hx F F hrT hrF eT eF = trans (cong (G l) (ih hψ F refl hrT hrF)) eT
    side ψ ih hψ l x hx Z Z hrT hrF eT eF = trans (cong (G l) (fst (z-pins a v hv ψ hrT))) eT
    side ψ ih hψ l x hx T F hrT hrF eT eF = go (evalF v ψ) refl
      where
      go : (y : V) → evalF v ψ ≡ y → G l (evalF v ψ) ≡ x
      go T e = trans (cong (G l) e) eT
      go F e = trans (cong (G l) e) eF
      go Z e = trans (cong (G l) e) (trans (absR l (trans eT (sym eF))) eT)
    side ψ ih hψ l x hx F T hrT hrF eT eF = go (evalF v ψ) refl
      where
      go : (y : V) → evalF v ψ ≡ y → G l (evalF v ψ) ≡ x
      go T e = trans (cong (G l) e) eF
      go F e = trans (cong (G l) e) eT
      go Z e = trans (cong (G l) e) (trans (absR l (trans eF (sym eT))) eF)
    side ψ ih hψ l x hx T Z hrT hrF eT eF = ⊥-elim (TZ (trans (sym hrT) (snd (z-pins' a v hv ψ hrF))))
    side ψ ih hψ l x hx F Z hrT hrF eT eF = ⊥-elim (FZ (trans (sym hrT) (snd (z-pins' a v hv ψ hrF))))
    side ψ ih hψ l x hx Z T hrT hrF eT eF = ⊥-elim (TZ (trans (sym hrF) (snd (z-pins a v hv ψ hrT))))
    side ψ ih hψ l x hx Z F hrT hrF eT eF = ⊥-elim (FZ (trans (sym hrF) (snd (z-pins a v hv ψ hrT))))

    -- The mirror: the right side fixed at r; the left side φ is linear.
    sideL : (φ : Fm) → LNL φ → occCount a φ ≤ 1 → (r x : V) → isClassical x ≡ true → (lT lF : V) →
      evalF (setA a T v) φ ≡ lT → evalF (setA a F v) φ ≡ lF → G lT r ≡ x → G lF r ≡ x → G (evalF v φ) r ≡ x
    sideL φ ih hφ r x hx T T hT hF eT eF = trans (cong (λ y → G y r) (ih hφ T refl hT hF)) eT
    sideL φ ih hφ r x hx F F hT hF eT eF = trans (cong (λ y → G y r) (ih hφ F refl hT hF)) eT
    sideL φ ih hφ r x hx Z Z hT hF eT eF = trans (cong (λ y → G y r) (fst (z-pins a v hv φ hT))) eT
    sideL φ ih hφ r x hx T F hT hF eT eF = go (evalF v φ) refl
      where
      go : (y : V) → evalF v φ ≡ y → G (evalF v φ) r ≡ x
      go T e = trans (cong (λ y → G y r) e) eT
      go F e = trans (cong (λ y → G y r) e) eF
      go Z e = trans (cong (λ y → G y r) e) (trans (absL r (trans eT (sym eF))) eT)
    sideL φ ih hφ r x hx F T hT hF eT eF = go (evalF v φ) refl
      where
      go : (y : V) → evalF v φ ≡ y → G (evalF v φ) r ≡ x
      go T e = trans (cong (λ y → G y r) e) eF
      go F e = trans (cong (λ y → G y r) e) eT
      go Z e = trans (cong (λ y → G y r) e) (trans (absL r (trans eF (sym eT))) eF)
    sideL φ ih hφ r x hx T Z hT hF eT eF = ⊥-elim (TZ (trans (sym hT) (snd (z-pins' a v hv φ hF))))
    sideL φ ih hφ r x hx F Z hT hF eT eF = ⊥-elim (FZ (trans (sym hT) (snd (z-pins' a v hv φ hF))))
    sideL φ ih hφ r x hx Z T hT hF eT eF = ⊥-elim (TZ (trans (sym hF) (snd (z-pins a v hv φ hT))))
    sideL φ ih hφ r x hx Z F hT hF eT eF = ⊥-elim (FZ (trans (sym hF) (snd (z-pins a v hv φ hT))))

    split-zero : {k : ℕ} → 0 + k ≤ 1 → k ≤ 1
    split-zero h = h

    split-succ : {j k : ℕ} → suc j + k ≤ 1 → (k ≡ 0) × (j ≡ 0)
    split-succ {zero} {zero} _ = refl , refl
    split-succ {zero} {suc _} (s≤s ())
    split-succ {suc _} (s≤s ())

    bin : (φ ψ : Fm) → LNL φ → LNL ψ → occCount a φ + occCount a ψ ≤ 1 → (x : V) → isClassical x ≡ true →
      G (evalF (setA a T v) φ) (evalF (setA a T v) ψ) ≡ x → G (evalF (setA a F v) φ) (evalF (setA a F v) ψ) ≡ x →
      G (evalF v φ) (evalF v ψ) ≡ x
    bin φ ψ ihφ ihψ hc x hx eT eF = go (occCount a φ) refl
      where
      go : (k : ℕ) → occCount a φ ≡ k → G (evalF v φ) (evalF v ψ) ≡ x
      go zero hl = side ψ ihψ (split-zero (subst' hl hc)) (evalF v φ) x hx _ _ refl refl
          (trans (cong (λ y → G y (evalF (setA a T v) ψ)) (sym lT)) eT) (trans (cong (λ y → G y (evalF (setA a F v) ψ)) (sym lF)) eF)
        where
        subst' : {p q : ℕ} → p ≡ q → p + occCount a ψ ≤ 1 → q + occCount a ψ ≤ 1
        subst' refl h = h
        lT = eval-indep a T v φ (occCount-zero-iff a φ hl)
        lF = eval-indep a F v φ (occCount-zero-iff a φ hl)
      go (suc j) hl = sideL φ ihφ hφ (evalF v ψ) x hx _ _ refl refl
          (trans (cong (G (evalF (setA a T v) φ)) (sym rT)) eT) (trans (cong (G (evalF (setA a F v) φ)) (sym rF)) eF)
        where
        sp = split-succ {j} {occCount a ψ} (subst' hl hc)
          where
          subst' : {p q : ℕ} → p ≡ q → p + occCount a ψ ≤ 1 → q + occCount a ψ ≤ 1
          subst' refl h = h
        hφ : occCount a φ ≤ 1
        hφ = subst'' hl (s≤s (subst''' (snd sp)))
          where
          subst'' : {p q : ℕ} → p ≡ q → q ≤ 1 → p ≤ 1
          subst'' refl h = h
          subst''' : {p : ℕ} → p ≡ 0 → p ≤ 0
          subst''' refl = z≤n
        rT = eval-indep a T v ψ (occCount-zero-iff a ψ (fst sp))
        rF = eval-indep a F v ψ (occCount-zero-iff a ψ (fst sp))

-- Absorption, decided by a check over the three values (any lifted connective).
module Absorb (G : V → V → V) (okR : allV (λ l → not (G l T ==V G l F) || (G l Z ==V G l T)) ≡ true)
                               (okL : allV (λ r → not (G T r ==V G F r) || (G Z r ==V G T r)) ≡ true) where
  mp : (p q : Bool) → (not p || q) ≡ true → p ≡ true → q ≡ true
  mp true q h _ = h
  mp false q _ ()
  eqV : (y w : V) → y ≡ w → (y ==V w) ≡ true
  eqV y .y refl = ==V-refl y
  absR : (l : V) → G l T ≡ G l F → G l Z ≡ G l T
  absR l h = ==V-sound _ _ (mp _ _ (allV-sound (λ l → not (G l T ==V G l F) || (G l Z ==V G l T)) okR l) (eqV _ _ h))
  absL : (r : V) → G T r ≡ G F r → G Z r ≡ G T r
  absL r h = ==V-sound _ _ (mp _ _ (allV-sound (λ r → not (G T r ==V G F r) || (G Z r ==V G T r)) okL r) (eqV _ _ h))

module AAnd = Absorb zand refl refl
module AOr = Absorb zor refl refl
module AImp = Absorb zimp refl refl
module AXor = Absorb zxor refl refl
module AXnor = Absorb zxnor refl refl

and-absorb-r = AAnd.absR
and-absorb-l = AAnd.absL
or-absorb-r = AOr.absR
or-absorb-l = AOr.absL
imp-absorb-r = AImp.absR
imp-absorb-l = AImp.absL
xor-absorb-r = AXor.absR
xor-absorb-l = AXor.absL
xnor-absorb-r = AXnor.absR
xnor-absorb-l = AXnor.absL

------------------------------------------------------------------------
-- The main theorem

-- THE JUDGE CAN LOSE A TRUTH ONLY WHERE THE SAME DIRTY GROUND IS MENTIONED TWICE.
linear-no-loss : (a : ℕ) (v : ℕ → V) (hv : v a ≡ Z) (φ : Fm) → Steps.LNL a v hv φ
linear-no-loss a v hv (atom k) _ x hx eT eF with eqb k a in e
... | true = ⊥-elim (TF (trans eT (sym eF)))
... | false = eT
linear-no-loss a v hv top _ x hx eT eF = eT
linear-no-loss a v hv bot _ x hx eT eF = eT
linear-no-loss a v hv (neg φ) hc T hx eT eF =
  cong znot (linear-no-loss a v hv φ hc F refl (not-T-to _ eT) (not-T-to _ eF))
linear-no-loss a v hv (neg φ) hc F hx eT eF = go (evalF (setA a T v) φ) (evalF (setA a F v) φ) refl refl eT eF
  where
  go : (rT rF : V) → evalF (setA a T v) φ ≡ rT → evalF (setA a F v) φ ≡ rF → znot rT ≡ F → znot rF ≡ F → znot (evalF v φ) ≡ F
  go Z _ hrT _ _ _ = cong znot (fst (z-pins a v hv φ hrT))
  go T T hrT hrF _ _ = cong znot (linear-no-loss a v hv φ hc T refl hrT hrF)
  go T Z hrT hrF _ _ = ⊥-elim (TZ (trans (sym hrT) (snd (z-pins' a v hv φ hrF))))
  go T F _ _ _ ()
  go F _ _ _ ()
linear-no-loss a v hv (neg φ) hc Z ()
linear-no-loss a v hv (conj φ ψ) = Steps.Bin.bin a v hv zand and-absorb-r and-absorb-l φ ψ (linear-no-loss a v hv φ) (linear-no-loss a v hv ψ)
linear-no-loss a v hv (disj φ ψ) = Steps.Bin.bin a v hv zor or-absorb-r or-absorb-l φ ψ (linear-no-loss a v hv φ) (linear-no-loss a v hv ψ)
linear-no-loss a v hv (imp φ ψ) = Steps.Bin.bin a v hv zimp imp-absorb-r imp-absorb-l φ ψ (linear-no-loss a v hv φ) (linear-no-loss a v hv ψ)
linear-no-loss a v hv (xor φ ψ) = Steps.Bin.bin a v hv zxor xor-absorb-r xor-absorb-l φ ψ (linear-no-loss a v hv φ) (linear-no-loss a v hv ψ)
linear-no-loss a v hv (xnor φ ψ) = Steps.Bin.bin a v hv zxnor xnor-absorb-r xnor-absorb-l φ ψ (linear-no-loss a v hv φ) (linear-no-loss a v hv ψ)
