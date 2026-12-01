-- ZTL.ZSuperpose — superposition for a linear operator (the response to a combination is the combination of the
-- responses; unique when the operator is injective), and the affine bounds attained at the ends by the sign of each
-- coefficient, over any ordered ring given by its laws (ZTL.ZLP's OMul).
-- Twin of ../ZTL/lean/ZSuperpose.lean (Logik2, 2026-11-28). Lean's α × β × β is α × (β × β) (t.1, t.2.1, t.2.2).
module ZTL.ZSuperpose where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there; map)
open import ZTL.ZLP using (ORing; OMul; add-le-add)

record Lin (α β : Set) : Set where
  field
    vzero : β
    vadd : β → β → β
    smul : α → β → β
    A : β → β
    A-add : (u v : β) → A (vadd u v) ≡ vadd (A u) (A v)
    A-smul : (c : α) (u : β) → A (smul c u) ≡ smul c (A u)

module _ {α β : Set} (L : Lin α β) where
  open Lin L

  comb : β → List (α × β) → β
  comb x0 [] = x0
  comb x0 ((p , x) ∷ rest) = vadd (comb x0 rest) (smul p x)

  inputs outputs : List (α × (β × β)) → List (α × β)
  inputs ts = map (λ t → fst t , fst (snd t)) ts
  outputs ts = map (λ t → fst t , snd (snd t)) ts

  superpose : (x0 b0 : β) → A x0 ≡ b0 → (ts : List (α × (β × β))) → ((t : α × (β × β)) → t ∈ ts → A (fst (snd t)) ≡ snd (snd t)) →
              A (comb x0 (inputs ts)) ≡ comb b0 (outputs ts)
  superpose x0 b0 h0 [] _ = h0
  superpose x0 b0 h0 (t ∷ rest) h =
    trans (A-add (comb x0 (inputs rest)) (smul (fst t) (fst (snd t))))
          (cong₂ vadd (superpose x0 b0 h0 rest (λ z hz → h z (there hz)))
                      (trans (A-smul (fst t) (fst (snd t))) (cong (smul (fst t)) (h t here))))

  superpose-unique : ((u v : β) → A u ≡ A v → u ≡ v) → (x0 b0 x : β) → A x0 ≡ b0 → (ts : List (α × (β × β))) →
                     ((t : α × (β × β)) → t ∈ ts → A (fst (snd t)) ≡ snd (snd t)) → A x ≡ comb b0 (outputs ts) → x ≡ comb x0 (inputs ts)
  superpose-unique inj x0 b0 x h0 ts hts hx = inj x (comb x0 (inputs ts)) (trans hx (sym (superpose x0 b0 h0 ts hts)))

record STerm (α : Set) : Set where
  field
    c lo hi p : α
    pos : Bool
open STerm

lowEnd highEnd : {α : Set} → STerm α → α
lowEnd t = if pos t then lo t else hi t
highEnd t = if pos t then hi t else lo t

atLow atHigh : {α : Set} → STerm α → STerm α
atLow t = record t { p = lowEnd t }
atHigh t = record t { p = highEnd t }

module _ {α : Set} (R : OMul α) where
  open OMul R
  open ORing ring

  STermOK : STerm α → Set
  STermOK t = le (lo t) (p t) × le (p t) (hi t) × ((pos t ≡ true) → le zr (c t)) × ((pos t ≡ false) → le (c t) zr)

  sumWith : (STerm α → α) → List (STerm α) → α
  sumWith e [] = zr
  sumWith e (t ∷ rest) = add (mul (c t) (e t)) (sumWith e rest)

  term-low : (t : STerm α) → STermOK t → le (mul (c t) (lowEnd t)) (mul (c t) (p t))
  term-low t h = go (pos t) refl
    where
    go : (b : Bool) → pos t ≡ b → le (mul (c t) (if b then lo t else hi t)) (mul (c t) (p t))
    go true e = mul-le-mul-nonneg (fst (snd (snd h)) e) (fst h)
    go false e = mul-le-mul-nonpos (snd (snd (snd h)) e) (fst (snd h))

  term-high : (t : STerm α) → STermOK t → le (mul (c t) (p t)) (mul (c t) (highEnd t))
  term-high t h = go (pos t) refl
    where
    go : (b : Bool) → pos t ≡ b → le (mul (c t) (p t)) (mul (c t) (if b then hi t else lo t))
    go true e = mul-le-mul-nonneg (fst (snd (snd h)) e) (fst (snd h))
    go false e = mul-le-mul-nonpos (snd (snd (snd h)) e) (fst h)

  affine-low-le : (c0 : α) (l : List (STerm α)) → ((t : STerm α) → t ∈ l → STermOK t) →
                  le (add c0 (sumWith lowEnd l)) (add c0 (sumWith p l))
  affine-low-le c0 l hl = add-le-add-left c0 (go l hl)
    where
    go : (l : List (STerm α)) → ((t : STerm α) → t ∈ l → STermOK t) → le (sumWith lowEnd l) (sumWith p l)
    go [] _ = le-refl zr
    go (t ∷ rest) hl' = add-le-add R (term-low t (hl' t here)) (go rest (λ z hz → hl' z (there hz)))

  affine-high-ge : (c0 : α) (l : List (STerm α)) → ((t : STerm α) → t ∈ l → STermOK t) →
                   le (add c0 (sumWith p l)) (add c0 (sumWith highEnd l))
  affine-high-ge c0 l hl = add-le-add-left c0 (go l hl)
    where
    go : (l : List (STerm α)) → ((t : STerm α) → t ∈ l → STermOK t) → le (sumWith p l) (sumWith highEnd l)
    go [] _ = le-refl zr
    go (t ∷ rest) hl' = add-le-add R (term-high t (hl' t here)) (go rest (λ z hz → hl' z (there hz)))

  sum-atLow : (l : List (STerm α)) → sumWith p (map atLow l) ≡ sumWith lowEnd l
  sum-atLow [] = refl
  sum-atLow (t ∷ rest) = cong (add (mul (c t) (lowEnd t))) (sum-atLow rest)

  sum-atHigh : (l : List (STerm α)) → sumWith p (map atHigh l) ≡ sumWith highEnd l
  sum-atHigh [] = refl
  sum-atHigh (t ∷ rest) = cong (add (mul (c t) (highEnd t))) (sum-atHigh rest)

  affine-attained : (c0 : α) (l : List (STerm α)) →
    (add c0 (sumWith p (map atLow l)) ≡ add c0 (sumWith lowEnd l)) × (add c0 (sumWith p (map atHigh l)) ≡ add c0 (sumWith highEnd l))
  affine-attained c0 l = cong (add c0) (sum-atLow l) , cong (add c0) (sum-atHigh l)

  ends-in-box : (t : STerm α) → le (lo t) (hi t) →
    (le (lo t) (lowEnd t) × le (lowEnd t) (hi t)) × (le (lo t) (highEnd t) × le (highEnd t) (hi t))
  ends-in-box t h = go (pos t)
    where
    go : (b : Bool) → (le (lo t) (if b then lo t else hi t) × le (if b then lo t else hi t) (hi t))
                    × (le (lo t) (if b then hi t else lo t) × le (if b then hi t else lo t) (hi t))
    go true = (le-refl (lo t) , h) , (h , le-refl (hi t))
    go false = (h , le-refl (hi t)) , (le-refl (lo t) , h)
