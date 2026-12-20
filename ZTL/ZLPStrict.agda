-- ZTL.ZLPStrict — the strict case of "no point exists" (Farkas with a strict sign), over any ordered ring by its laws.
-- Twin of ../ZTL/lean/ZLPStrict.lean (Logik1's, 2026-12-17; landed by Logik2) — used by znumjoint.py, where
-- comparisons that share quantities are read together and a way they cannot fall is struck out by multipliers.
--   * M < 0 is ZLP.infeasible-sound.
--   * M ≤ 0 with a strict row among those used: here. A point meeting every row makes the strict row's product
--     positive and every other one non-negative, so the sum is positive — above M.
-- "Positive" is ¬ le p zr: no new law, no decidability; the conclusion is a negation. --safe --without-K.
module ZTL.ZLPStrict where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.ZLP

module _ {α : Set} (R : ORing α) where
  open ORing R

  -- every product non-negative: the sum is non-negative
  prods-nonneg : (l : List (α × α)) → ((z : α × α) → z ∈ l → le zr (mul (fst z) (snd z))) → le zr (wsum R l)
  prods-nonneg [] _ = le-refl zr
  prods-nonneg ((y , g) ∷ zs) hz = le-trans s1 s2
    where
    hp : le zr (mul y g)
    hp = hz (y , g) here
    s1 : le zr (add (mul y g) zr)
    s1 = transp (λ q → le q (add (mul y g) zr)) zero-add-zero
           (transp (λ q → le (add zr zr) q) (add-comm zr (mul y g)) (add-le-add-left zr hp))
    s2 : le (add (mul y g) zr) (add (mul y g) (wsum R zs))
    s2 = add-le-add-left (mul y g) (prods-nonneg zs (λ w hw → hz w (there hw)))

  -- non-negative products, one of them positive: the sum is positive (not ≤ 0)
  wsum-pos : (l : List (α × α)) → ((yh : α × α) → yh ∈ l → le zr (mul (fst yh) (snd yh))) →
    (s : α × α) → s ∈ l → ¬ le (mul (fst s) (snd s)) zr → ¬ le (wsum R l) zr
  wsum-pos ((y , g) ∷ rest) hall .(y , g) here hpos hle = hpos (le-trans h1' hle)
    where
    h1 : le (add (mul y g) zr) (add (mul y g) (wsum R rest))
    h1 = add-le-add-left (mul y g) (prods-nonneg rest (λ z hz → hall z (there hz)))
    h1' : le (mul y g) (add (mul y g) (wsum R rest))
    h1' = transp (λ q → le q (add (mul y g) (wsum R rest))) (add-zero (mul y g)) h1
  wsum-pos ((y , g) ∷ rest) hall s (there hmem) hpos hle =
    wsum-pos rest (λ z hz → hall z (there hz)) s hmem hpos (le-trans h1' hle)
    where
    h1 : le (add (wsum R rest) zr) (add (wsum R rest) (mul y g))
    h1 = add-le-add-left (wsum R rest) (hall (y , g) here)
    h1' : le (wsum R rest) (add (mul y g) (wsum R rest))
    h1' = transp (λ q → le (wsum R rest) q) (add-comm (wsum R rest) (mul y g))
            (transp (λ q → le q (add (wsum R rest) (mul y g))) (add-zero (wsum R rest)) h1)

  -- NO POINT EXISTS, THE STRICT CASE
  infeasible-strict-sound : (M : α) (l : List (α × α)) (s : α × α) → s ∈ l → le (wsum R l) M → le M zr →
    ¬ (((yh : α × α) → yh ∈ l → le zr (mul (fst yh) (snd yh))) × ¬ le (mul (fst s) (snd s)) zr)
  infeasible-strict-sound M l s hs max-sound hM (g1 , g2) = wsum-pos l g1 s hs g2 (le-trans max-sound hM)
