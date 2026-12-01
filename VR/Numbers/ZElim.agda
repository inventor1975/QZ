-- VR.Numbers.ZElim — what znumsolve derives is a consequence: eliminated rows and disjunctions. Twin of
-- ../ZTL/lean/ZElim.lean (2026-11-27). Over VR's commutative ring up to an equivalence (CSR); lives under VR/
-- because ZTL/ may not import VR (the layer rule). --safe --without-K, no postulates.
module VR.Numbers.ZElim where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm

module _ {A : Set} (S : CSR A) where
  open CSR S
  open Norm S using (mul-zero)

  comb : List (A × A) → A
  comb [] = zer
  comb ((l , v) ∷ rest) = add (mul l v) (comb rest)

  -- every row 0 at the point ⇒ every linear combination 0 there
  row-comb-zero : (rows : List (A × A)) → ((lv : A × A) → lv ∈ rows → r (snd lv) zer) → r (comb rows) zer
  row-comb-zero [] _ = r-refl zer
  row-comb-zero ((l , v) ∷ rest) h =
    r-trans (add-congr (r-trans (mul-congr (r-refl l) (h (l , v) here)) (mul-zero l))
                       (row-comb-zero rest (λ lv m → h lv (there m))))
            (zero-add zer)

  -- a refutation by elimination is sound: a combination that is a nonzero constant leaves no common zero
  refutation-sound : (rows : List (A × A)) (c : A) → r (comb rows) c → ¬ (r c zer) →
    ¬ ((lv : A × A) → lv ∈ rows → r (snd lv) zer)
  refutation-sound rows c hc hnz h = hnz (r-trans (r-symm hc) (row-comb-zero rows h))

-- the union of pieces contains the solutions of a disjunction
union-sound : {B : Set} (mem : B → List (B × B) → Set)
  (mem-l : (x : B) (P Q : List (B × B)) → mem x P → mem x (P ++ Q))
  (mem-r : (x : B) (P Q : List (B × B)) → mem x Q → mem x (P ++ Q))
  (A' B' : B → Set) (PA PB : List (B × B)) → ((x : B) → A' x → mem x PA) → ((x : B) → B' x → mem x PB) →
  (x : B) → (A' x ⊎ B' x) → mem x (PA ++ PB)
union-sound mem mem-l mem-r A' B' PA PB hA hB x (inl h) = mem-l x PA PB (hA x h)
union-sound mem mem-l mem-r A' B' PA PB hA hB x (inr h) = mem-r x PA PB (hB x h)
