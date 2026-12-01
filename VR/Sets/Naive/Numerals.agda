{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Numerals — Stage N10: STRENGTH, negative and sharp. An earned identity forces both sides to be trivial
-- (the ∀ inside ≐ meets D), so a nontrivial set fails even X ≐ X; the von Neumann 1 is fine, but 1 ∈ 2 is quarantined
-- (vn-two-breaks) — the lazy register does not reach 2 (the classical one does: EARNED IF STABLE). Arithmetic lives in
-- the CARRIER (SetsOp). Twin of ../VR/VRCycle/VR/SetsNaive/Numerals.lean.
-- Agda names: zero/one/two → num0/num1/num2 (zero is ℕ's constructor). The Lean rewrites by eqBody_inst / two_inst
-- are definitional here for the concrete numerals.
module VR.Sets.Naive.Numerals where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D)
open import VR.Sets.Naive.Strength using (D-closed; total-trivial; nontrivial-dirty-at-D)
open import VR.Sets.Naive.Judge
open import VR.Sets.Naive.Identity

-- X ≐ X is refuted for no set.
eqv-self-never-refuted : {X : Tm} → Cl X → ¬ Val false (Eqv X X)
eqv-self-never-refuted {X} hX (allF c _ h) = go (subst (Val false) (Eqv-inst {X} {X} hX hX c) h)
  where
  go : Val false (fiff (mem c X) (mem c X)) → ⊥
  go (andFl (negF (andT h1 (negT h2)))) = consistent h1 h2
  go (andFr (negF (andT h1 (negT h2)))) = consistent h1 h2

-- An earned biconditional decides its left side.
iff-earned-decides : {p q : Fm} → Val true (fiff p q) → Val true p ⊎ Val false p
iff-earned-decides {p} {q} (andT (negT h1) (negT h2)) = f h1 h2
  where
  f : Val false (and p (neg q)) → Val false (and q (neg p)) → Val true p ⊎ Val false p
  f (andFl h1') _ = inr h1'
  f (andFr (negF hq)) (andFl h2') = ⊥-elim (consistent hq h2')
  f (andFr (negF hq)) (andFr (negF hp)) = inl hp

-- AN EARNED IDENTITY DECIDES THE DIRTY PROBE on its left side.
eqv-earned-decides-D : {X Y : Tm} → Cl X → Cl Y → Val true (Eqv X Y) → Val true (mem D X) ⊎ Val false (mem D X)
eqv-earned-decides-D {X} {Y} hX hY (allT f) = iff-earned-decides (subst (Val true) (Eqv-inst {X} {Y} hX hY D) (f D D-closed))

-- EARNED IDENTITY IS TRIVIAL: its left side decides every object the same way (∅ or V).
earned-identity-trivial : {X Y : Tm} → Cl X → Cl Y → Val true (Eqv X Y) →
  ((t : Tm) → Cl t → Val true (mem t X)) ⊎ ((t : Tm) → Cl t → Val false (mem t X))
earned-identity-trivial hX hY h with eqv-earned-decides-D hX hY h
... | inl h' = inl (total-trivial hX true h')
... | inr h' = inr (total-trivial hX false h')

-- A NONTRIVIAL SET FAILS EVEN SELF-IDENTITY: X ≐ X is quarantined.
nontrivial-self-quarantine : {X s t : Tm} → Cl X → Cl s → Cl t → Val true (mem s X) → Val false (mem t X) → (v : Bool) → ¬ Val v (Eqv X X)
nontrivial-self-quarantine hX hs ht hin hout false = eqv-self-never-refuted hX
nontrivial-self-quarantine hX hs ht hin hout true h with eqv-earned-decides-D hX hX h
... | inl h' = nontrivial-dirty-at-D hX hs ht hin hout true h'
... | inr h' = nontrivial-dirty-at-D hX hs ht hin hout false h'

------------------------------------------------------------------------
-- The von Neumann numerals

-- x ≐ a as a comprehension body (x = index 0; inside the ∀, z = 0 and x = 1).
eqBody : Tm → Fm
eqBody a = all (fiff (mem x0 (var 1)) (mem x0 a))

num0 num1 num2 : Tm
num0 = E
num1 = abs (eqBody num0)
num2 = abs (or (eqBody num0) (eqBody num1))

num0-closed : Cl num0
num0-closed = refl
V-closed : Cl VSet
V-closed = refl
num1-closed : Cl num1
num1-closed = refl
num2-closed : Cl num2
num2-closed = refl

eqBody-inst : {a : Tm} → Cl a → (c : Tm) → inst (eqBody a) c ≡ Eqv c a
eqBody-inst {a} ha c = cong (λ y → all (fiff (mem x0 c) (mem x0 y))) (Cl-subst ha 1 c)

two-inst : (c : Tm) → inst (or (eqBody num0) (eqBody num1)) c ≡ or (Eqv c num0) (Eqv c num1)
two-inst c = refl

-- 0 ≐ 0 is earned (0 = E is trivial).
zero-eq-zero : Val true (Eqv num0 num0)
zero-eq-zero = allT (λ c _ → andT (negT (andFl (memF (negF top)))) (negT (andFl (memF (negF top)))))

-- 0 ∈ 1 — EARNED.
zero-in-one : Val true (mem num0 num1)
zero-in-one = memT zero-eq-zero

-- V ≐ 0 is refuted (E ∈ V, E ∉ E).
V-eq-zero-refuted : Val false (Eqv VSet num0)
V-eq-zero-refuted = allF E refl (andFl (negF (andT (memT top) (negT (memF (negF top))))))

-- V ∉ 1 — EARNED (refuted membership).
V-not-in-one : Val false (mem VSet num1)
V-not-in-one = memF V-eq-zero-refuted

-- 1 ≐ 0 is refuted (0 ∈ 1, 0 ∉ 0).
one-eq-zero-refuted : Val false (Eqv num1 num0)
one-eq-zero-refuted = allF num0 refl (andFl (negF (andT zero-in-one (negT (memF (negF top))))))

-- 1 ≐ 1 is quarantined: 1 is nontrivial.
one-eq-one-quarantine : (v : Bool) → ¬ Val v (Eqv num1 num1)
one-eq-one-quarantine v = nontrivial-self-quarantine num1-closed num0-closed V-closed zero-in-one V-not-in-one v

-- 0 ∈ 2 — EARNED.
zero-in-two : Val true (mem num0 num2)
zero-in-two = memT (negT (andFl (negF zero-eq-zero)))

-- THE LAZY REGISTER DOES NOT REACH 2: 0 ∈ 2 earned, 1 ∈ 2 quarantined.
vn-two-breaks : Val true (mem num0 num2) × ((v : Bool) → ¬ Val v (mem num1 num2))
vn-two-breaks = zero-in-two , g
  where
  g : (v : Bool) → ¬ Val v (mem num1 num2)
  g true (memT (negT (andFl (negF h)))) = consistent one-eq-zero-refuted h
  g true (memT (negT (andFr (negF h)))) = one-eq-one-quarantine true h
  g false (memF (negF (andT _ (negT h2)))) = one-eq-one-quarantine false h2

-- … but by its definition 1 ≐ 0 ∨ 1 ≐ 1 it is EARNED IF STABLE: the classical register reaches 2.
one-in-two-stable : StableT (or (Eqv num1 num0) (Eqv num1 num1))
one-in-two-stable M = negT (andFr (negF (allT (λ c _ → andT (rd-self-imp M c num1) (rd-self-imp M c num1)))))
