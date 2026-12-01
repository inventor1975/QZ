-- ZTL.ZFenceDepth — the fence depth is exactly m−1, for EVERY m. NECESSARY: the guard family (b₁ ∧ … ∧ b_{m−1}) →
-- (a → a) over an all-marked start is SOUND, INVARIANT under every refinement leaving any one guard dirty (whatever
-- else is verified, gap atom included), and DEAD once all guards are verified true while the gap stays marked — so
-- sound but not hereditary, for every m. SUFFICIENT: a refinement that has resolved every mark the formula depends on
-- cannot revoke a sound verdict (it has become an ending). The counting step "fewer than m atoms cannot cover m−1
-- guards" stays prose, as in the Lean file. Twin of ../ZTL/lean/ZFenceDepth.lean.
module ZTL.ZFenceDepth where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (occurs)
open import ZTL.NoGift using (evalF-congr-occ)
open import ZTL.ZTime

-- The three-valued facts the construction stands on.
and-Z-left : (x : V) → zand Z x ≡ F
and-Z-left T = refl
and-Z-left F = refl
and-Z-left Z = refl

and-F-right : (x : V) → zand x F ≡ F
and-F-right T = refl
and-F-right F = refl
and-F-right Z = refl

imp-F-left : (x : V) → zimp F x ≡ T
imp-F-left T = refl
imp-F-left F = refl
imp-F-left Z = refl

imp-T-right : (x : V) → zimp x T ≡ T
imp-T-right T = refl
imp-T-right F = refl
imp-T-right Z = refl

and-T-T : zand T T ≡ T
and-T-T = refl
imp-Z-Z : zimp Z Z ≡ F
imp-Z-Z = refl
imp-T-F : zimp T F ≡ F
imp-T-F = refl

-- The law of identity holds on any grounded reference and falls on a mark: the whole gap.
imp-self-of-grounded : (x : V) → ¬ (x ≡ Z) → zimp x x ≡ T
imp-self-of-grounded T _ = refl
imp-self-of-grounded F _ = refl
imp-self-of-grounded Z h = ⊥-elim (h refl)

------------------------------------------------------------------------
-- The construction

allZ : Marking
allZ _ = Z

-- Guards are the atoms 1 … n; atom 0 is the gap.
guardConj : ℕ → Fm
guardConj zero = top
guardConj (suc n) = conj (atom (suc n)) (guardConj n)

gap : Fm
gap = imp (atom 0) (atom 0)

cell : ℕ → Fm
cell n = imp (guardConj n) gap

-- A refinement that verifies exactly the atoms S picks out, to T.
verifyTrue : (ℕ → Bool) → Marking
verifyTrue S n = if S n then T else Z

verifyTrue-refines : (S : ℕ → Bool) → Refines (verifyTrue S) allZ
verifyTrue-refines S n hn = ⊥-elim (hn refl)

guard-allZ : (n : ℕ) → evalF allZ (guardConj (suc n)) ≡ F
guard-allZ n = and-Z-left (evalF allZ (guardConj n))

gap-allZ : evalF allZ gap ≡ F
gap-allZ = imp-Z-Z

cell-greedy : (n : ℕ) → evalF allZ (cell (suc n)) ≡ T
cell-greedy n = trans (cong (λ x → zimp x F) (guard-allZ n)) (imp-F-left F)

-- The verdict is SOUND: once the gap atom is grounded the law of identity stands again.
cell-sound : (n : ℕ) → Sound (cell (suc n)) allZ
cell-sound n c hc = trans (cong (zimp (evalF c (guardConj (suc n)))) (imp-self-of-grounded (c 0) (snd hc 0)))
  (trans (imp-T-right (evalF c (guardConj (suc n)))) (sym (cell-greedy n)))

le-suc-cases : {k n : ℕ} → k ≤ suc n → (k ≤ n) ⊎ (k ≡ suc n)
le-suc-cases z≤n = inl z≤n
le-suc-cases {suc k} {zero} (s≤s z≤n) = inr refl
le-suc-cases {suc k} {suc n} (s≤s p) with le-suc-cases p
... | inl q = inl (s≤s q)
... | inr e = inr (cong suc e)

vT-of : (S : ℕ → Bool) (k : ℕ) → S k ≡ false → verifyTrue S k ≡ Z
vT-of S k h rewrite h = refl

vT-on : (S : ℕ → Bool) (k : ℕ) → S k ≡ true → verifyTrue S k ≡ T
vT-on S k h rewrite h = refl

-- If any guard in range is left dirty, the guard conjunction is still F.
guard-F-of-missing : (S : ℕ → Bool) (n k : ℕ) → 1 ≤ k → k ≤ n → S k ≡ false → evalF (verifyTrue S) (guardConj n) ≡ F
guard-F-of-missing S zero .zero () z≤n hS
guard-F-of-missing S (suc n) k hk hkn hS with le-suc-cases hkn
... | inl hle = trans (cong (zand (verifyTrue S (suc n))) (guard-F-of-missing S n k hk hle hS)) (and-F-right (verifyTrue S (suc n)))
... | inr refl = trans (cong (λ x → zand x (evalF (verifyTrue S) (guardConj n))) (vT-of S (suc n) hS)) (and-Z-left (evalF (verifyTrue S) (guardConj n)))

-- THE SURVIVAL CLAUSE: a refinement leaving one guard dirty reproduces the verdict exactly.
survives-if-a-guard-is-missing : (n : ℕ) (S : ℕ → Bool) (k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ false →
  evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n))
survives-if-a-guard-is-missing n S k hk hkn hS =
  trans (cong (λ x → zimp x (evalF (verifyTrue S) gap)) (guard-F-of-missing S (suc n) k hk hkn hS))
    (trans (imp-F-left (evalF (verifyTrue S) gap)) (sym (cell-greedy n)))

-- All guards verified true: the conjunction opens.
guard-T-of-all : (S : ℕ → Bool) (n : ℕ) → ((k : ℕ) → 1 ≤ k → k ≤ n → S k ≡ true) → evalF (verifyTrue S) (guardConj n) ≡ T
guard-T-of-all S zero _ = refl
guard-T-of-all S (suc n) hA =
  trans (cong₂ zand (vT-on S (suc n) (hA (suc n) (s≤s z≤n) ≤-refl)) (guard-T-of-all S n (λ k hk hkn → hA k hk (≤-step hkn)))) and-T-T
  where
  ≤-step : {a b : ℕ} → a ≤ b → a ≤ suc b
  ≤-step z≤n = z≤n
  ≤-step (s≤s p) = s≤s (≤-step p)

TF : ¬ (F ≡ T)
TF ()

-- THE DEATH CLAUSE: verify every guard while the gap atom stays marked, and the sound verdict T is revoked.
dies-when-all-guards-verified : (n : ℕ) (S : ℕ → Bool) → S 0 ≡ false → ((k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ true) →
  ¬ (evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n)))
dies-when-all-guards-verified n S h0 hA h = TF (trans (sym hcell) (trans h (cell-greedy n)))
  where
  hgap : evalF (verifyTrue S) gap ≡ F
  hgap = trans (cong₂ zimp (vT-of S 0 h0) (vT-of S 0 h0)) imp-Z-Z
  hcell : evalF (verifyTrue S) (cell (suc n)) ≡ F
  hcell = trans (cong₂ zimp (guard-T-of-all S (suc n) hA) hgap) imp-T-F

-- THE FENCE DEPTH IS NECESSARY, FOR EVERY m.
fence-depth-necessary : (n : ℕ) →
  Sound (cell (suc n)) allZ ×
  ((S : ℕ → Bool) (k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ false → evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n))) ×
  ((S : ℕ → Bool) → S 0 ≡ false → ((k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ true) → ¬ (evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n))))
fence-depth-necessary n = cell-sound n , survives-if-a-guard-is-missing n , dies-when-all-guards-verified n

isPos : ℕ → Bool
isPos zero = false
isPos (suc _) = true

-- And therefore the cell is SOUND BUT NOT HEREDITARY, for every m.
sound-not-hereditary : (n : ℕ) → Sound (cell (suc n)) allZ × ¬ Hereditary (cell (suc n)) allZ
sound-not-hereditary n = cell-sound n ,
  (λ hH → dies-when-all-guards-verified n isPos refl pos (hH (verifyTrue isPos) (verifyTrue-refines isPos)))
  where
  pos : (k : ℕ) → 1 ≤ k → k ≤ suc n → isPos k ≡ true
  pos (suc _) _ _ = refl

------------------------------------------------------------------------
-- The other half: depth m−1 SUFFICES

-- Which atoms the formula looks at (ContextClosure.occurs, arguments swapped).
dependsOn : Fm → ℕ → Bool
dependsOn φ a = occurs a φ

-- Agreement on what the formula looks at is agreement on the verdict.
evalF-congr-dep : {m' m : Marking} (φ : Fm) → ((n : ℕ) → dependsOn φ n ≡ true → m' n ≡ m n) → evalF m' φ ≡ evalF m φ
evalF-congr-dep {m'} {m} φ h = evalF-congr-occ m' m φ h

closeV : V → V
closeV T = T
closeV F = F
closeV Z = T

-- Close a refinement into an ending: every standing mark resolved to T.
close : Marking → Marking
close m' n = closeV (m' n)

close-grounded : (m' : Marking) (n : ℕ) → ¬ (close m' n ≡ Z)
close-grounded m' n with m' n
... | T = λ ()
... | F = λ ()
... | Z = λ ()

closeV-fix : (x : V) → ¬ (x ≡ Z) → closeV x ≡ x
closeV-fix T _ = refl
closeV-fix F _ = refl
closeV-fix Z h = ⊥-elim (h refl)

close-fixes : (m' : Marking) (n : ℕ) → ¬ (m' n ≡ Z) → close m' n ≡ m' n
close-fixes m' n h = closeV-fix (m' n) h

close-completion : {m' m : Marking} → Refines m' m → Completion (close m') m
close-completion {m'} {m} hr = (λ n hn → trans (close-fixes m' n (λ z → hn (trans (sym (hr n hn)) z))) (hr n hn)) , close-grounded m'

-- DEPTH m−1 SUFFICES: a refinement that has resolved every mark the formula depends on cannot revoke a SOUND verdict.
resolved-all-marks-agrees : {φ : Fm} {m m' : Marking} → Sound φ m → Refines m' m →
  ((a : ℕ) → dependsOn φ a ≡ true → m a ≡ Z → ¬ (m' a ≡ Z)) → evalF m' φ ≡ evalF m φ
resolved-all-marks-agrees {φ} {m} {m'} hs hr hall =
  trans (evalF-congr-dep φ (λ n hn → sym (close-fixes m' n (hnz n hn)))) (hs (close m') (close-completion hr))
  where
  hnz : (a : ℕ) → dependsOn φ a ≡ true → ¬ (m' a ≡ Z)
  hnz a ha = go (m a) refl
    where
    go : (x : V) → m a ≡ x → ¬ (m' a ≡ Z)
    go Z hm = hall a ha hm
    go T hm z = TZ (trans (sym (trans (hr a (λ e → TZ (trans (sym hm) e))) hm)) z)
      where
      TZ : ¬ (T ≡ Z)
      TZ ()
    go F hm z = FZ (trans (sym (trans (hr a (λ e → FZ (trans (sym hm) e))) hm)) z)
      where
      FZ : ¬ (F ≡ Z)
      FZ ()

-- THE WHOLE DEPTH CLAIM, BOTH HALVES, IN ONE STATEMENT.
fence-depth-exact :
  ((φ : Fm) (m m' : Marking) → Sound φ m → Refines m' m → ((a : ℕ) → dependsOn φ a ≡ true → m a ≡ Z → ¬ (m' a ≡ Z)) →
     evalF m' φ ≡ evalF m φ) ×
  ((n : ℕ) → Sound (cell (suc n)) allZ ×
     ((S : ℕ → Bool) (k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ false → evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n))) ×
     ((S : ℕ → Bool) → S 0 ≡ false → ((k : ℕ) → 1 ≤ k → k ≤ suc n → S k ≡ true) → ¬ (evalF (verifyTrue S) (cell (suc n)) ≡ evalF allZ (cell (suc n)))))
fence-depth-exact = (λ φ m m' hs hr hall → resolved-all-marks-agrees {φ} {m} {m'} hs hr hall) , fence-depth-necessary
