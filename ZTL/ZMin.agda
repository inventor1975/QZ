-- ZTL.ZMin — robust minimum by certificate: a tree accepted by the kernel bounds the cost of every robust mix in the
-- box; with only FAILS leaves it shows that no robust mix exists there.
-- Twin of ../ZTL/lean/ZMin.lean (Logik2, 2026-11-28). The value order is W (Lean: V; ZTL.Values's V is not imported).
module ZTL.ZMin where

open import Prelude.Base
open import ZTL.ZCertify using (Ord; Point; Box; InBox; Tree; leaf; split; Accepts; accepts-sound; cut-cover; cutLo; cutHi)

data Leaf (δ : Set) : Set where
  cost : Leaf δ
  fails : ℕ → δ → Leaf δ

record Problem (α β δ : Set) : Set₁ where
  field
    f : Point α → β
    meets : ℕ → Point α → δ → Set
    inData : ℕ → δ → Set
open Problem

open Ord using (le)

module _ {α β δ : Set} where

  Robust : Problem α β δ → Point α → Set
  Robust P x = (i : ℕ) (d : δ) → inData P i d → meets P i x d

  LeafOK : Ord α → Ord β → Problem α β δ → β → Box α → Leaf δ → Set
  LeafOK O W P L B cost = (x : Point α) → InBox O B x → le W L (f P x)
  LeafOK O W P L B (fails i d) = inData P i d × ((x : Point α) → InBox O B x → ¬ meets P i x d)

  fails-not-robust : (O : Ord α) (P : Problem α β δ) {B : Box α} {i : ℕ} {d : δ} → inData P i d →
                     ((x : Point α) → InBox O B x → ¬ meets P i x d) → (x : Point α) → InBox O B x → ¬ Robust P x
  fails-not-robust O P {B} {i} {d} hd hno x hx hr = hno x hx (hr i d hd)

  min-sound : (O : Ord α) (W : Ord β) (P : Problem α β δ) (L : β) (tr : Tree α (Leaf δ)) (B : Box α) →
              Accepts (LeafOK O W P L) B tr → (x : Point α) → InBox O B x → Robust P x → le W L (f P x)
  min-sound O W P L tr B hacc x hx = accepts-sound O (LeafOK O W P L) (λ y → Robust P y → le W L (f P y)) hleaf tr B hacc x hx
    where
    hleaf : (B' : Box α) (l : Leaf δ) → LeafOK O W P L B' l → (y : Point α) → InBox O B' y → Robust P y → le W L (f P y)
    hleaf B' cost hl y hy hr = hl y hy
    hleaf B' (fails i d) hl y hy hr = ⊥-elim (fails-not-robust O P {B'} {i} {d} (fst hl) (snd hl) y hy hr)

  AllFails : Tree α (Leaf δ) → Set
  AllFails (leaf cost) = ⊥
  AllFails (leaf (fails _ _)) = ⊤
  AllFails (split _ _ lo hi) = AllFails lo × AllFails hi

  no-mix : (O : Ord α) (W : Ord β) (P : Problem α β δ) (L : β) (tr : Tree α (Leaf δ)) (B : Box α) → AllFails tr →
           Accepts (LeafOK O W P L) B tr → (x : Point α) → InBox O B x → ¬ Robust P x
  no-mix O W P L (leaf cost) B () hacc x hx
  no-mix O W P L (leaf (fails i d)) B _ hacc x hx = fails-not-robust O P {B} {i} {d} (fst hacc) (snd hacc) x hx
  no-mix O W P L (split i c lo hi) B hall hacc x hx with cut-cover O {B} {x} i c hx
  ... | inl h1 = no-mix O W P L lo (cutLo B i c) (fst hall) (fst hacc) x h1
  ... | inr h2 = no-mix O W P L hi (cutHi B i c) (snd hall) (snd hacc) x h2
