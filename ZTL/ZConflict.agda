-- ZTL.ZConflict — conflicting requirements: a refuted core refutes every set containing it, an earned set cannot be
-- refuted; a kernel tree whose FAILS leaves lie in a core C shows no mix is robust on any S ⊇ C; the infeasibility of a
-- core is that of the whole; skipped checks are sound; for systems, an earned enclosure leaves no counterexample.
-- Twin of ../ZTL/lean/ZConflict.lean (Logik2, 2026-11-28). CHANGED DEFINITION (same behaviour): run by eqb j k (Lean:
-- Nat.decEq). The value order's trans is ZCertify's le-trans.
module ZTL.ZConflict where

open import Prelude.Base
open import Prelude.List using (_∈_)
open import Prelude.Nat using () renaming (_≤_ to _≤ℕ_)
open import ZTL.ContextClosure using (eqb)
open import ZTL.ZCertify using (Ord; Point; Box; InBox; Tree; leaf; split; Accepts; cut-cover; cutLo; cutHi)
open Ord using (le; le-trans)
open import ZTL.ZMin using (Problem; Leaf; cost; fails; LeafOK; Robust)
open Problem
open import ZTL.ZLP using (ORing; wsum; infeasible-sound)

module _ {D : Set} where
  Earned : (D → ℕ → Set) → (ℕ → Set) → Set
  Earned sat S = Σ D (λ d → (i : ℕ) → S i → sat d i)

  Refuted : (D → ℕ → Set) → (ℕ → Set) → Set
  Refuted sat S = (d : D) → Σ ℕ (λ i → S i × ¬ sat d i)

  earned-sub : (sat : D → ℕ → Set) {S T : ℕ → Set} → Earned sat S → ((i : ℕ) → T i → S i) → Earned sat T
  earned-sub sat (d , hd) hts = d , (λ i hi → hd i (hts i hi))

  refuted-sup : (sat : D → ℕ → Set) {S T : ℕ → Set} → Refuted sat S → ((i : ℕ) → S i → T i) → Refuted sat T
  refuted-sup sat h hst d with h d
  ... | (i , hi , hn) = i , hst i hi , hn

  not-both : (sat : D → ℕ → Set) {S : ℕ → Set} → Earned sat S → ¬ Refuted sat S
  not-both sat (d , hd) hr with hr d
  ... | (i , hi , hn) = hn (hd i hi)

  probe : (sat : D → ℕ → Set) (U : ℕ → Set) (e : ℕ) → Earned sat (λ j → U j × ¬ (j ≡ e)) →
          (S : ℕ → Set) → ((i : ℕ) → S i → U i × ¬ (i ≡ e)) → ¬ Refuted sat S
  probe sat U e hE S hsub = not-both sat (earned-sub sat hE hsub)

  design-core : (sat : D → ℕ → Set) {C S : ℕ → Set} → Refuted sat C → ((i : ℕ) → C i → S i) → Refuted sat S
  design-core sat hC hcs = refuted-sup sat hC hcs

module _ {α β δ : Set} where
  RobustOn : Problem α β δ → (ℕ → Set) → Point α → Set
  RobustOn P S x = (i : ℕ) (d : δ) → S i → inData P i d → meets P i x d

  LeavesIn : (ℕ → Set) → Tree α (Leaf δ) → Set
  LeavesIn C (leaf cost) = ⊥
  LeavesIn C (leaf (fails i _)) = C i
  LeavesIn C (split _ _ lo hi) = LeavesIn C lo × LeavesIn C hi

  no-mix-core : (O : Ord α) (W : Ord β) (P : Problem α β δ) (L : β) (C : ℕ → Set) (tr : Tree α (Leaf δ)) (B : Box α) →
    LeavesIn C tr → Accepts (LeafOK O W P L) B tr → (S : ℕ → Set) → ((i : ℕ) → C i → S i) →
    (x : Point α) → InBox O B x → ¬ RobustOn P S x
  no-mix-core O W P L C (leaf cost) B () hacc S hcs x hx hr
  no-mix-core O W P L C (leaf (fails i d)) B hin hacc S hcs x hx hr = snd hacc x hx (hr i d (hcs i hin) (fst hacc))
  no-mix-core O W P L C (split i c lo hi) B hin hacc S hcs x hx with cut-cover O {B} {x} i c hx
  ... | inl h1 = no-mix-core O W P L C lo (cutLo B i c) (fst hin) (fst hacc) S hcs x h1
  ... | inr h2 = no-mix-core O W P L C hi (cutHi B i c) (snd hin) (snd hacc) S hcs x h2

  robust-on-all : (P : Problem α β δ) (x : Point α) → Robust P x → RobustOn P (λ _ → ⊤) x
  robust-on-all P x h i d _ hd = h i d hd

infeasible-core : {α : Set} (R : ORing α) (M : α) (lC lS : List (α × α)) → ORing.le R (wsum R lC) M → ¬ ORing.le R (ORing.zr R) M →
  ((yh : α × α) → yh ∈ lC → yh ∈ lS) → ¬ ((yh : α × α) → yh ∈ lS → ORing.le R (ORing.zr R) (fst yh) × ORing.le R (ORing.zr R) (snd yh))
infeasible-core R M lC lS max-sound ng hsub feas = infeasible-sound R M lC max-sound ng (λ yh h → feas yh (hsub yh h))

module _ {α β δ : Set} where
  skip-sound : (O : Ord α) (P : Problem α β δ) {B : Box α} {i : ℕ} {d : δ} (x0 : Point α) → InBox O B x0 → meets P i x0 d →
               ¬ ((x : Point α) → InBox O B x → ¬ meets P i x d)
  skip-sound O P x0 hx0 hmet hno = hno x0 hx0 hmet

  skip-reading : (O : Ord α) (W : Ord β) (f' : Point α → β) {B : Box α} (lo b : β) → ((x : Point α) → InBox O B x → le W lo (f' x)) →
                 (x0 : Point α) → InBox O B x0 → le W (f' x0) b → le W lo b
  skip-reading O W f' lo b hlo x0 hx0 hmet = le-trans W (hlo x0 hx0) hmet

record Sys (G Θ X Y : Set) : Set₁ where
  field
    feed : ℕ → G → (ℕ → Y) → X
    law : ℕ → X → Θ → Y
    adm : ℕ → Θ → Set
open Sys

module _ {G Θ X Y : Set} where
  run : Sys G Θ X Y → G → (ℕ → Θ) → (ℕ → Y) → ℕ → (ℕ → Y)
  run s g θ y0 zero = y0
  run s g θ y0 (suc k) j = if eqb j k then law s k (feed s k g (run s g θ y0 k)) (θ k) else run s g θ y0 k j

  Real : Sys G Θ X Y → (G → Set) → ℕ → (ℕ → Y) → G → (ℕ → Y) → Set
  Real s inG n y0 g ys = inG g × Σ (ℕ → Θ) (λ θ → ((k : ℕ) → suc k ≤ℕ n → adm s k (θ k)) × (ys ≡ run s g θ y0 n))

  enclosure-earned : (s : Sys G Θ X Y) (inG : G → Set) (n : ℕ) (y0 : ℕ → Y) (inRanges : (ℕ → Y) → Set) (R : G → (ℕ → Y) → Set) →
    ((g : G) (ys : ℕ → Y) → Real s inG n y0 g ys → inRanges ys) → ((g : G) (ys : ℕ → Y) → inG g → inRanges ys → R g ys) →
    (g : G) (ys : ℕ → Y) → Real s inG n y0 g ys → R g ys
  enclosure-earned s inG n y0 inRanges R encl holds g ys hr = holds g ys (fst hr) (encl g ys hr)

  lift-sound : (s : Sys G Θ X Y) (inG : G → Set) (n : ℕ) (y0 : ℕ → Y) (R : G → (ℕ → Y) → Set) (g : G) (θ : ℕ → Θ) → inG g →
    ((k : ℕ) → suc k ≤ℕ n → adm s k (θ k)) → ¬ R g (run s g θ y0 n) →
    Σ G (λ g' → Σ (ℕ → Y) (λ ys → Real s inG n y0 g' ys × ¬ R g' ys))
  lift-sound s inG n y0 R g θ hg hθ hfail = g , run s g θ y0 n , (hg , θ , hθ , refl) , hfail

  lift-vs-enclosure : (s : Sys G Θ X Y) (inG : G → Set) (n : ℕ) (y0 : ℕ → Y) (inRanges : (ℕ → Y) → Set) (R : G → (ℕ → Y) → Set) →
    ((g : G) (ys : ℕ → Y) → Real s inG n y0 g ys → inRanges ys) → ((g : G) (ys : ℕ → Y) → inG g → inRanges ys → R g ys) →
    ¬ Σ G (λ g → Σ (ℕ → Y) (λ ys → Real s inG n y0 g ys × ¬ R g ys))
  lift-vs-enclosure s inG n y0 inRanges R encl holds (g , ys , hr , hn) = hn (enclosure-earned s inG n y0 inRanges R encl holds g ys hr)
