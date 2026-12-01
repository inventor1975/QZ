-- ZTL.ZWidthHard — the width of a guarded witness is all or nothing: no set of fewer than n+1 checks can move it, and
-- n+1 checks move it exactly when its body is refutable on some complete marking (deciding width is as hard as
-- refutability).
-- Twin of ../ZTL/lean/ZWidthHard.lean (Logik2, 2026-11-28). Nat.beq is eqb, a < N is ltB. CHANGED: length-erase1-of-mem
-- states suc (length …) ≡ length S (Lean: length … + 1 = S.length; Agda's + recurses on the first argument).
module ZTL.ZWidthHard where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; suc≰; ≤-split; subst)
open import Prelude.List using (_∈_; here; there; length)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-refl; eqb-true)
open import ZTL.ZBackward using (ltB)
open import ZTL.ZTime using (Marking; Refines)
open import ZTL.ZFenceDepth using (allZ; imp-F-left; close; close-grounded; close-fixes; evalF-congr-dep; dependsOn)
open import ZTL.ZHeredTaut using (witness; witness-allZ; guard; guard-F; guard-T; imp-T-left; dependsOn-guard; orT; evalF-ne-Z)

MovesWithin : Fm → Marking → List ℕ → Set
MovesWithin φ m S = Σ Marking (λ m' → Refines m' m × ((a : ℕ) → ¬ (m' a ≡ m a) → a ∈ S) × ¬ (evalF m' φ ≡ evalF m φ))

WidthLE : Fm → Marking → ℕ → Set
WidthLE φ m k = Σ (List ℕ) (λ S → (length S ≤ k) × MovesWithin φ m S)

erase1 : ℕ → List ℕ → List ℕ
erase1 n [] = []
erase1 n (x ∷ r) = if eqb x n then r else x ∷ erase1 n r

length-erase1-of-mem : (n : ℕ) (S : List ℕ) → n ∈ S → suc (length (erase1 n S)) ≡ length S
length-erase1-of-mem n (x ∷ r) h = go (eqb x n) refl h
  where
  go : (b : Bool) → eqb x n ≡ b → n ∈ (x ∷ r) → suc (length (if b then r else x ∷ erase1 n r)) ≡ suc (length r)
  go true _ _ = refl
  go false e here = ⊥-elim (true≢false (trans (sym (eqb-refl n)) e))
  go false e (there h') = cong suc (length-erase1-of-mem n r h')

mem-erase1-of-ne : (n : ℕ) (S : List ℕ) (i : ℕ) → i ∈ S → ¬ (i ≡ n) → i ∈ erase1 n S
mem-erase1-of-ne n (x ∷ r) i h hne = go (eqb x n) refl h
  where
  go : (b : Bool) → eqb x n ≡ b → i ∈ (x ∷ r) → i ∈ (if b then r else x ∷ erase1 n r)
  go true e here = ⊥-elim (hne (eqb-true i n e))
  go true e (there h') = h'
  go false e here = here
  go false e (there h') = there (mem-erase1-of-ne n r i h' hne)

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s h) = h

lt-or-eq-of-lt-succ : {i N : ℕ} → suc i ≤ suc N → (suc i ≤ N) ⊎ (i ≡ N)
lt-or-eq-of-lt-succ h with ≤-split (unsuc h)
... | inl e = inr e
... | inr lt = inl lt

length-ge-of-all-below : (N : ℕ) (S : List ℕ) → ((i : ℕ) → suc i ≤ N → i ∈ S) → N ≤ length S
length-ge-of-all-below zero S h = z≤n
length-ge-of-all-below (suc N) S h =
  subst (λ x → suc N ≤ x) (length-erase1-of-mem N S hN) (s≤s (length-ge-of-all-below N (erase1 N S) hrest))
  where
  hN : N ∈ S
  hN = h N ≤-refl
  hrest : (i : ℕ) → suc i ≤ N → i ∈ erase1 N S
  hrest i hi = mem-erase1-of-ne N S i (h i (≤-trans hi ≤-suc)) (λ e → suc≰ (subst (λ x → suc x ≤ N) e hi))

stays-if-a-guard-is-marked : (n : ℕ) (ψ : Fm) (m' : Marking) (i : ℕ) → suc i ≤ suc n → m' i ≡ Z →
                             evalF m' (witness (suc n) ψ) ≡ evalF allZ (witness (suc n) ψ)
stays-if-a-guard-is-marked n ψ m' i hi hz =
  trans (cong (λ q → zimp q (evalF m' ψ)) (guard-F m' (suc n) i hi hz)) (trans (imp-F-left (evalF m' ψ)) (sym (witness-allZ n ψ)))

TZ : ¬ (T ≡ Z)
TZ ()
FZ : ¬ (F ≡ Z)
FZ ()

no-move-below : (n : ℕ) (ψ : Fm) → ¬ WidthLE (witness (suc n) ψ) allZ n
no-move-below n ψ (S , hlen , m' , _ , hS , hmove) = suc≰ (≤-trans (length-ge-of-all-below (suc n) S hall) hlen)
  where
  pick : (i : ℕ) → suc i ≤ suc n → (x : V) → m' i ≡ x → i ∈ S
  pick i hi Z hz = ⊥-elim (hmove (stays-if-a-guard-is-marked n ψ m' i hi hz))
  pick i hi T hz = hS i (λ e → TZ (trans (sym hz) e))
  pick i hi F hz = hS i (λ e → FZ (trans (sym hz) e))
  hall : (i : ℕ) → suc i ≤ suc n → i ∈ S
  hall i hi = pick i hi (m' i) refl

fillBelow : ℕ → Marking → Marking
fillBelow N c a = if ltB a N then c a else Z

range : ℕ → List ℕ
range zero = []
range (suc n) = n ∷ range n

mem-range : (N i : ℕ) → suc i ≤ N → i ∈ range N
mem-range zero i ()
mem-range (suc N) i hi with lt-or-eq-of-lt-succ hi
... | inl hlt = there (mem-range N i hlt)
... | inr refl = here

length-range : (N : ℕ) → length (range N) ≡ N
length-range zero = refl
length-range (suc N) = cong suc (length-range N)

ltB-sound : {a N : ℕ} → ltB a N ≡ true → suc a ≤ N
ltB-sound {a} {zero} ()
ltB-sound {zero} {suc N} _ = s≤s z≤n
ltB-sound {suc a} {suc N} h = s≤s (ltB-sound {a} {N} h)

ltB-complete : {a N : ℕ} → suc a ≤ N → ltB a N ≡ true
ltB-complete (s≤s z≤n) = refl
ltB-complete (s≤s (s≤s h)) = ltB-complete (s≤s h)

width-iff-refutable : (n : ℕ) (ψ : Fm) → ((a : ℕ) → dependsOn ψ a ≡ true → suc a ≤ suc n) →
  WidthLE (witness (suc n) ψ) allZ (suc n) ↔ Σ Marking (λ c → ((a : ℕ) → ¬ (c a ≡ Z)) × ¬ (evalF c ψ ≡ T))
width-iff-refutable n ψ hψ = mk↔ fwd bwd
  where
  hlt : (a : ℕ) → dependsOn (witness (suc n) ψ) a ≡ true → suc a ≤ suc n
  hlt a ha with orT (dependsOn (guard (suc n)) a) (dependsOn ψ a) ha
  ... | inl h1 = dependsOn-guard (suc n) a h1
  ... | inr h2 = hψ a h2
  fwd : WidthLE (witness (suc n) ψ) allZ (suc n) → Σ Marking (λ c → ((a : ℕ) → ¬ (c a ≡ Z)) × ¬ (evalF c ψ ≡ T))
  fwd (S , _ , m' , hr , _ , hmove) = close m' , close-grounded m' , notT
    where
    hall : (i : ℕ) → suc i ≤ suc n → ¬ (m' i ≡ Z)
    hall i hi hz = hmove (stays-if-a-guard-is-marked n ψ m' i hi hz)
    hagree : evalF (close m') (witness (suc n) ψ) ≡ evalF m' (witness (suc n) ψ)
    hagree = evalF-congr-dep (witness (suc n) ψ) (λ a ha → close-fixes m' a (hall a (hlt a ha)))
    notT : ¬ (evalF (close m') ψ ≡ T)
    notT hT = hmove (trans (sym hagree)
      (trans (cong (λ q → zimp q (evalF (close m') ψ)) (guard-T (close m') (suc n) (λ i _ → close-grounded m' i)))
      (trans (imp-T-left (evalF (close m') ψ) (evalF-ne-Z (close m') (close-grounded m') ψ))
      (trans hT (sym (witness-allZ n ψ))))))
  bwd : Σ Marking (λ c → ((a : ℕ) → ¬ (c a ≡ Z)) × ¬ (evalF c ψ ≡ T)) → WidthLE (witness (suc n) ψ) allZ (suc n)
  bwd (c , hc , hF) = range (suc n) , subst (λ x → length (range (suc n)) ≤ x) (length-range (suc n)) ≤-refl ,
                      fillBelow (suc n) c , (λ a ha → ⊥-elim (ha refl)) , changes , moves
    where
    go : (a : ℕ) (b : Bool) → ltB a (suc n) ≡ b → ¬ ((if b then c a else Z) ≡ Z) → a ∈ range (suc n)
    go a true e _ = mem-range (suc n) a (ltB-sound e)
    go a false e h = ⊥-elim (h refl)
    changes : (a : ℕ) → ¬ (fillBelow (suc n) c a ≡ allZ a) → a ∈ range (suc n)
    changes a h = go a (ltB a (suc n)) refl h
    fb-agree : (a : ℕ) → suc a ≤ suc n → fillBelow (suc n) c a ≡ c a
    fb-agree a p rewrite ltB-complete p = refl
    hagree : evalF (fillBelow (suc n) c) (witness (suc n) ψ) ≡ evalF c (witness (suc n) ψ)
    hagree = evalF-congr-dep (witness (suc n) ψ) (λ a ha → fb-agree a (hlt a ha))
    moves : ¬ (evalF (fillBelow (suc n) c) (witness (suc n) ψ) ≡ evalF allZ (witness (suc n) ψ))
    moves e = hF (trans (sym (imp-T-left (evalF c ψ) (evalF-ne-Z c hc ψ)))
      (trans (sym (cong (λ q → zimp q (evalF c ψ)) (guard-T c (suc n) (λ i _ → hc i))))
      (trans (sym hagree) (trans e (witness-allZ n ψ)))))

width-is-all-or-nothing : (n : ℕ) (ψ : Fm) → ((a : ℕ) → dependsOn ψ a ≡ true → suc a ≤ suc n) →
  ¬ WidthLE (witness (suc n) ψ) allZ n
  × (WidthLE (witness (suc n) ψ) allZ (suc n) ↔ Σ Marking (λ c → ((a : ℕ) → ¬ (c a ≡ Z)) × ¬ (evalF c ψ ≡ T)))
width-is-all-or-nothing n ψ hψ = no-move-below n ψ , width-iff-refutable n ψ hψ
