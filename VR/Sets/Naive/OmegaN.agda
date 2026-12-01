{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.OmegaN — Stage N15: ω à la Dedekind, measured. Operationally NO earned member (not even 0); classically
-- every numeral sᵏ0 ∈ ω (EARNED IF STABLE), but whether the dirty D is in ω is OPEN — the classical register does not
-- exclude junk. No standard ω. Twin of ../VR/VRCycle/VR/SetsNaive/OmegaN.lean.
module VR.Sets.Naive.OmegaN where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D)
open import VR.Sets.Naive.Strength using (D-no-value; D-closed; D-bottom; inst-mem-closed)
open import VR.Sets.Naive.Judge
open import VR.Sets.Naive.Identity using (fiff; Cl-mono)
open import VR.Sets.Naive.Numerals using (eqBody; num0; num0-closed)

-- The successor of the bound z (index 0 here): {w : w ∈ z ∨ w ≐ z}; and of a closed term.
succOpen : Tm
succOpen = abs (or (mem x0 (var 1)) (eqBody (var 2)))

nsucc : Tm → Tm
nsucc t = abs (or (mem x0 t) (eqBody t))

-- Ind y (y = index 0), and Ind c for a closed c.
IndY : Fm
IndY = and (mem num0 (var 0)) (all (imp (mem x0 (var 1)) (mem succOpen (var 1))))

Ind : Tm → Fm
Ind c = and (mem num0 c) (all (imp (mem x0 c) (mem succOpen c)))

natω : Tm
natω = abs (all (imp IndY (mem (var 1) (var 0))))

IndY-inst : (c : Tm) → inst IndY c ≡ Ind c
IndY-inst c = refl

memω-def : (x : Tm) → inst (all (imp IndY (mem (var 1) (var 0)))) x ≡ all (imp IndY (mem x (var 0)))
memω-def x = refl

outer-inst : {x : Tm} → Cl x → (c : Tm) → inst (imp IndY (mem x (var 0))) c ≡ imp (Ind c) (mem x c)
outer-inst hx c = cong (λ y → imp (Ind c) (mem y c)) (Cl-subst hx 0 c)

inner-inst : {c : Tm} → Cl c → (n : Tm) → inst (imp (mem x0 c) (mem succOpen c)) n ≡ imp (mem n c) (mem (nsucc n) c)
inner-inst hc n = cong (λ y → imp (mem n y) (mem (nsucc n) y)) (Cl-subst hc 0 n)

------------------------------------------------------------------------
-- Operational register: ω has no earned member

-- ω HAS NO EARNED MEMBER — not even 0.
omega-no-earned-member : {x : Tm} → Cl x → ¬ Val true (mem x natω)
omega-no-earned-member {x} hx (memT (allT f)) = go (subst (Val true) (outer-inst hx D) (f D D-closed))
  where
  go : Val true (imp (Ind D) (mem x D)) → ⊥
  go (negT (andFl (andFl h0))) = D-no-value num0 false h0
  go (negT (andFl (andFr (allF t ht (negF (andT hR _)))))) = D-no-value t true hR
  go (negT (andFr (negF hm))) = D-no-value x true hm

------------------------------------------------------------------------
-- Classical register: the numerals are in ω

num : ℕ → Tm
num zero = num0
num (suc k) = nsucc (num k)

nsucc-closed : {t : Tm} → Cl t → Cl (nsucc t)
nsucc-closed {t} h rewrite Cl-mono t h 1 | Cl-mono t h 2 = refl

num-closed : (k : ℕ) → Cl (num k)
num-closed zero = refl
num-closed (suc k) = nsucc-closed {num k} (num-closed k)

-- Under any completion, if Ind c → n ∈ c reads true, so does Ind c → s n ∈ c.
stable-succ : (M : Completion) {c n : Tm} → Cl c → Cl n → Rd (o M) true (imp (Ind c) (mem n c)) → Rd (o M) true (imp (Ind c) (mem (nsucc n) c))
stable-succ M hc hn (negT (andFl hI)) = negT (andFl hI)
stable-succ M {c} {n} hc hn (negT (andFr (negF (memT hm)))) with dec M (nsucc n) c
... | inl hs = negT (andFr (negF (memT hs)))
... | inr hs = negT (andFl (andFr (allF n hn (subst (Rd (o M) false) (sym (inner-inst hc n)) (negF (andT (memT hm) (negT (memF hs))))))))

-- EVERY NUMERAL IS IN ω, EARNED IF STABLE (by ω's definition).
num-in-omega-stable : (k : ℕ) → StableT (all (imp IndY (mem (num k) (var 0))))
num-in-omega-stable k M = allT (λ c hc → subst (Rd (o M) true) (sym (outer-inst (num-closed k) c)) (go k c hc))
  where
  go : (k : ℕ) (c : Tm) → Cl c → Rd (o M) true (imp (Ind c) (mem (num k) c))
  go zero c hc with dec M num0 c
  ... | inl h = negT (andFr (negF (memT h)))
  ... | inr h = negT (andFl (andFl (memF h)))
  go (suc k) c hc = stable-succ M hc (num-closed k) (go k c hc)

------------------------------------------------------------------------
-- … but the junk is not excluded

E-ne-D : ¬ (E ≡ D)
E-ne-D ()

nsucc-ne-D : (t : Tm) → ¬ (nsucc t ≡ D)
nsucc-ne-D t ()

-- Given excluded middle: "everything not refuted is in".
notRefuted : LEM → Completion
notRefuted lem = record { o = λ a b → ¬ Val false (mem a b) ; dec = λ _ _ → lem _ ; agreeT = λ h h' → consistent h h' ; agreeF = λ h h' → h' h }

-- Given excluded middle: keep D out of D, put everything else in D.
Dout : LEM → Completion
Dout lem = record { o = oD ; dec = λ _ _ → lem _ ; agreeT = aT ; agreeF = aF }
  where
  oD : Tm → Tm → Set
  oD a b = ((b ≡ D) × ¬ (a ≡ D)) ⊎ (¬ (b ≡ D) × Val true (mem a b))
  aT : {a b : Tm} → Val true (mem a b) → oD a b
  aT {a} h = inr ((λ e → D-no-value a true (subst (λ y → Val true (mem a y)) e h)) , h)
  aF : {a b : Tm} → Val false (mem a b) → ¬ oD a b
  aF {a} h (inl (refl , _)) = D-no-value a false h
  aF h (inr (_ , h')) = consistent h h'

-- WHETHER D IS IN ω IS OPEN: "not refuted" puts it in, "D out" keeps it out.
D-in-omega-open : (lem : LEM) →
  Rd (o (notRefuted lem)) true (all (imp IndY (mem D (var 0)))) × Rd (o (Dout lem)) false (all (imp IndY (mem D (var 0))))
D-in-omega-open lem = allT (λ c hc → subst (Rd (o (notRefuted lem)) true) (sym (outer-inst D-closed c)) (first c hc)) ,
  allF D D-closed (negF (andT (andT (memT (inl (refl , E-ne-D))) (allT (λ z _ → negT (andFr (negF (memT (inl (refl , nsucc-ne-D z))))))))
    (negT (memF (λ { (inl (_ , ne)) → ne refl ; (inr (ne , _)) → ne refl })))))
  where
  first : (c : Tm) → Cl c → Rd (o (notRefuted lem)) true (imp (Ind c) (mem D c))
  first c hc with lem (Val false (mem D c))
  ... | inr h = negT (andFr (negF (memT h)))
  ... | inl h = negT (andFl (andFl (memF (λ h' → h' h0))))
    where
    h0 : Val false (mem num0 c)
    h0 = subst (Val false) (inst-mem-closed hc num0) (D-bottom num0-closed (mem x0 c) false (subst (Val false) (sym (inst-mem-closed hc D)) h))
