-- VR.Numbers.ZField — what check_none needs of the continuum, constructively, and the two covers. Twin of
-- ../ZTL/lean/ZField.lean (2026-11-27), module 2 of the Lean-checked check_none. The laws of a constructive ordered
-- field (Bridges' axioms, the ones used) over VR's ordered ring with a half: strict positivity pos, apartness
-- ap x := pos x ⊎ pos (−x) splitting over sums and products, inverses of apart elements, and COTRANSITIVITY in place
-- of the undecidable x ≤ t ⊎ t ≤ x. Nothing decides ≤ on the target. Proved from the laws alone: split-cover (the cut
-- the kernel's bisection uses, with overlap) and chart-cover (the two blow-up charts cover a neighbourhood of a
-- centre, with no ≤-decision). Each linear step is one `lin` certificate. --safe --without-K, no postulates.
-- Written with AI.
module VR.Numbers.ZField where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  -- a constructive ordered field: the laws check_none uses
  record CFLaws : Set₁ where
    field
      pos : A → Set
      pos-congr : {a b : A} → r a b → pos a → pos b
      pos-nonneg : {a : A} → pos a → le zer a
      pos-not-le : {a : A} → pos a → le a zer → ⊥
      pos-mono : {a b : A} → pos a → le a b → pos b
      pos-mul : {a b : A} → pos a → pos b → pos (mul a b)
      pos-half : pos half
      ap-add : {a b : A} → (pos (add a b) ⊎ pos (neg (add a b))) → (pos a ⊎ pos (neg a)) ⊎ (pos b ⊎ pos (neg b))
      ap-mul : {a b : A} → (pos (mul a b) ⊎ pos (neg (mul a b))) → (pos a ⊎ pos (neg a))
      inv : {a : A} → (pos a ⊎ pos (neg a)) → Σ A (λ b → r (mul a b) one)
      cotrans : {a b : A} → pos (add b (neg a)) → (x : A) → le x b ⊎ le a x
      le-of-not-pos : {a b : A} → ¬ pos (add a (neg b)) → le a b
      ap-tight : {a : A} → ¬ (pos a ⊎ pos (neg a)) → r a zer

  module Field (half-spec : r (add half half) one) (L : CFLaws) where
    open CFLaws L

    E : List A → ℕ → A
    E = envOf zer

    -- apartness from zero
    ap : A → Set
    ap x = pos x ⊎ pos (neg x)

    ap-ne : {x : A} → ap x → r x zer → ⊥
    ap-ne {x} (inl p) e = pos-not-le p (le-respects (r-refl x) e (le-refl x))
    ap-ne {x} (inr p) e = pos-not-le p (le-respects (r-refl (neg x)) (r-trans (neg-congr e) (eq-of-normC (E []) (pneg pzero) pzero refl)) (le-refl (neg x)))

    pos-add : {a b : A} → pos a → pos b → pos (add a b)
    pos-add {a} {b} ha hb = pos-mono ha (lin (envOf zer (a ∷ b ∷ [])) ((pzero , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (padd (atom 0) (atom 1)) (h0 , tt) refl)
      where
      h0 = pos-nonneg hb

    pos-one : pos one
    pos-one = pos-congr half-spec (pos-add pos-half pos-half)

    -- a square of an apart element is positive
    sq-pos : {x : A} → ap x → pos (mul x x)
    sq-pos (inl p) = pos-mul p p
    sq-pos {x} (inr p) = pos-congr (eq-of-normC (E (x ∷ [])) (pmul (pneg (atom 0)) (pneg (atom 0))) (pmul (atom 0) (atom 0)) refl) (pos-mul p p)

    sq-nonneg : (x : A) → le zer (mul x x)
    sq-nonneg x = le-of-not-pos {zer} {mul x x} λ hp →
      pos-not-le (pos-add (sq-pos (ap-mul {x} {x} (inr (hp' hp)))) (hp' hp))
        (le-respects (eq-of-normC (E (x ∷ [])) pzero (padd (pmul (atom 0) (atom 0)) (pneg (pmul (atom 0) (atom 0)))) refl) (r-refl zer) (le-refl zer))
      where
      hp' : pos (add zer (neg (mul x x))) → pos (neg (mul x x))
      hp' = pos-congr (eq-of-normC (E (x ∷ [])) (padd pzero (pneg (pmul (atom 0) (atom 0)))) (pneg (pmul (atom 0) (atom 0))) refl)

    -- THE NEGATIVE CASE SPLIT: a proof of ⊥ may split on ANY proposition (¬P → ⊥ with P → ⊥)
    nn-case : (P : Set) → (P → ⊥) → (¬ P → ⊥) → ⊥
    nn-case P k1 k2 = k2 k1

    -- inside a proof of ⊥, a sign: x ≥ 0 or x ≤ 0
    sign-case : (x : A) → (le zer x → ⊥) → (le x zer → ⊥) → ⊥
    sign-case x k1 k2 = nn-case (pos x) (λ h → k1 (pos-nonneg h))
      (λ h → k2 (le-of-not-pos {x} {zer} (λ h' → h (pos-congr (eq-of-normC (E (x ∷ [])) (padd (atom 0) (pneg pzero)) (atom 0) refl) h'))))

    -- ── the cut, with overlap ──
    split-cover : {lo hi t d x : A} → pos d → le lo x → le x hi →
      (le lo x × le x (add t d)) ⊎ (le (add t (neg d)) x × le x hi)
    split-cover {lo} {hi} {t} {d} {x} hd h1 h2 = pick (cotrans {add t (neg d)} {add t d} g x)
      where
      g : pos (add (add t d) (neg (add t (neg d))))
      g = pos-congr (eq-of-normC (E (t ∷ d ∷ [])) (padd (atom 1) (atom 1)) (padd (padd (atom 0) (atom 1)) (pneg (padd (atom 0) (pneg (atom 1))))) refl) (pos-add hd hd)
      pick : (le x (add t d) ⊎ le (add t (neg d)) x) → (le lo x × le x (add t d)) ⊎ (le (add t (neg d)) x × le x hi)
      pick (inl h) = inl (h1 , h)
      pick (inr h) = inr (h , h2)

    -- ── the two charts cover a neighbourhood of a centre ──
    four : A → A
    four u = add u (add u (add u u))

    ap-of-four : {u : A} → ap (four u) → ap u
    ap-of-four {u} h with ap-add {u} {add u (add u u)} h
    ... | inl h1 = h1
    ... | inr h1 with ap-add {u} {add u u} h1
    ...   | inl h2 = h2
    ...   | inr h2 with ap-add {u} {u} h2
    ...     | inl h3 = h3
    ...     | inr h3 = h3

    pos-four-one : pos (four one)
    pos-four-one = pos-add pos-one (pos-add pos-one (pos-add pos-one pos-one))

    -- with d·i = 1: (e·i)·(e·i)·(d·d) = e·e
    sq-ratio : {d e i : A} → r (mul d i) one → r (mul (mul (mul e i) (mul e i)) (mul d d)) (mul e e)
    sq-ratio {d} {e} {i} hi = r-trans
      (eq-of-normC (E (d ∷ e ∷ i ∷ [])) (pmul (pmul (pmul (atom 1) (atom 2)) (pmul (atom 1) (atom 2))) (pmul (atom 0) (atom 0)))
        (pmul (pmul (atom 1) (atom 1)) (pmul (pmul (atom 0) (atom 2)) (pmul (atom 0) (atom 2)))) refl)
      (r-trans (mul-congr (r-refl (mul e e)) (mul-congr hi hi)) (eq-of-normC (E (e ∷ [])) (pmul (pmul (atom 0) (atom 0)) (pmul pone pone)) (pmul (atom 0) (atom 0)) refl))

    -- s²·u = v, v ≤ 3u, u > 0: then −2 ≤ s ≤ 2
    s-bound : {s u v : A} → pos u → r (mul (mul s s) u) v → le v (add u (add u u)) →
      le (neg (add one one)) s × le s (add one one)
    s-bound {s} {u} {v} hu hsv hv = low , high
      where
      hu0 = pos-nonneg hu
      key : (t : A) → pos t → pos (add t (four one)) → r (mul (mul t (add t (four one))) u) (add v (neg (four u))) → ⊥
      key t ht ht4 e = pos-not-le (pos-congr e (pos-mul (pos-mul ht ht4) hu)) (lin (envOf zer (u ∷ v ∷ [])) (((atom 1) , (padd (atom 0) (padd (atom 0) (atom 0)))) ∷ (pzero , (atom 0)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (padd (atom 1) (pneg (padd (atom 0) (padd (atom 0) (padd (atom 0) (atom 0)))))) pzero (hv , hu0 , tt) refl)
      low : le (neg (add one one)) s
      low = le-of-not-pos {neg (add one one)} {s} λ hp → key _ hp (pos-add hp pos-four-one)
        (r-trans (eq-of-normC (E (s ∷ u ∷ [])) (pmul (pmul (padd (pneg (padd pone pone)) (pneg (atom 0))) (padd (padd (pneg (padd pone pone)) (pneg (atom 0))) (padd pone (padd pone (padd pone pone))))) (atom 1))
                   (padd (pmul (pmul (atom 0) (atom 0)) (atom 1)) (pneg (padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1)))))) refl)
          (add-congr hsv (r-refl _)))
      high : le s (add one one)
      high = le-of-not-pos {s} {add one one} λ hp → key _ hp (pos-add hp pos-four-one)
        (r-trans (eq-of-normC (E (s ∷ u ∷ [])) (pmul (pmul (padd (atom 0) (pneg (padd pone pone))) (padd (padd (atom 0) (pneg (padd pone pone))) (padd pone (padd pone (padd pone pone))))) (atom 1))
                   (padd (pmul (pmul (atom 0) (atom 0)) (atom 1)) (pneg (padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1)))))) refl)
          (add-congr hsv (r-refl _)))

    Chart : A → A → A → A → A → Set
    Chart x y a b ρ =
      Σ A (λ rr → Σ A (λ s → ap rr × (le (neg ρ) rr × (le rr ρ × (le (neg (add one one)) s × (le s (add one one) ×
        (r x (add a rr) × r y (add b (mul rr s)))))))))
    ChartY : A → A → A → A → A → Set
    ChartY x y a b ρ =
      Σ A (λ rr → Σ A (λ s → ap rr × (le (neg ρ) rr × (le rr ρ × (le (neg (add one one)) s × (le s (add one one) ×
        (r x (add a (mul rr s)) × r y (add b rr))))))))

    -- THE CHART COVER: a point within ρ of the centre (a, b) and apart from it lies in the X chart (a + r, b + r·s) or
    -- the Y chart (a + r·s, b + r), |r| ≤ ρ, |s| ≤ 2 — decided by cotransitivity on 4·dy² against 2w and 3w, never by ≤
    chart-cover : {x y a b ρ : A} → le (add a (neg ρ)) x → le x (add a ρ) → le (add b (neg ρ)) y → le y (add b ρ) →
      (ap (add x (neg a)) ⊎ ap (add y (neg b))) → Chart x y a b ρ ⊎ ChartY x y a b ρ
    chart-cover {x} {y} {a} {b} {ρ} hx1 hx2 hy1 hy2 hap = go (cotrans {add w w} {add (add w w) w} g (four v))
      where
      dx = add x (neg a) ; dy = add y (neg b)
      u = mul dx dx ; v = mul dy dy ; w = add u v
      hu0 = sq-nonneg dx ; hv0 = sq-nonneg dy
      hw : pos w
      hw = pick hap
        where
        pick : (ap dx ⊎ ap dy) → pos w
        pick (inl h) = pos-mono (sq-pos h) (lin (envOf zer (u ∷ v ∷ [])) ((pzero , (atom 1)) ∷ []) (1 ∷ []) 0 0 (atom 0) (padd (atom 0) (atom 1)) (hv0 , tt) refl)
        pick (inr h) = pos-mono (sq-pos h) (lin (envOf zer (u ∷ v ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (atom 1) (padd (atom 0) (atom 1)) (hu0 , tt) refl)
      g : pos (add (add (add w w) w) (neg (add w w)))
      g = pos-congr (eq-of-normC (E (w ∷ [])) (atom 0) (padd (padd (padd (atom 0) (atom 0)) (atom 0)) (pneg (padd (atom 0) (atom 0)))) refl) hw
      go : (le (four v) (add (add w w) w) ⊎ le (add w w) (four v)) → Chart x y a b ρ ⊎ ChartY x y a b ρ
      go (inl h) = inl (dx , (mul dy i , (hdx , ((lin (envOf zer (x ∷ a ∷ ρ ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) (hx1 , tt) refl) , ((lin (envOf zer (x ∷ a ∷ ρ ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) (hx2 , tt) refl) , (fst sb , (snd sb , (ex , ey))))))))
        where
        h4 : pos (four u)
        h4 = pos-mono hw (lin (envOf zer (u ∷ v ∷ [])) (((padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1)))) , (padd (padd (padd (atom 0) (atom 1)) (padd (atom 0) (atom 1))) (padd (atom 0) (atom 1)))) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (atom 1)) (padd (atom 0) (padd (atom 0) (padd (atom 0) (atom 0)))) (h , tt) refl)
        hdx : ap dx
        hdx = ap-mul {dx} {dx} (ap-of-four {u} (inl h4))
        i = fst (inv hdx) ; hi = snd (inv hdx)
        sb = s-bound {mul dy i} {u} {v} (sq-pos hdx) (sq-ratio {dx} {dy} {i} hi) (lin (envOf zer (u ∷ v ∷ [])) (((padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1)))) , (padd (padd (padd (atom 0) (atom 1)) (padd (atom 0) (atom 1))) (padd (atom 0) (atom 1)))) ∷ []) (1 ∷ []) 0 0 (atom 1) (padd (atom 0) (padd (atom 0) (atom 0))) (h , tt) refl)
        ex : r x (add a dx)
        ex = eq-of-normC (E (x ∷ a ∷ [])) (atom 0) (padd (atom 1) (padd (atom 0) (pneg (atom 1)))) refl
        ey : r y (add b (mul dx (mul dy i)))
        ey = r-symm (r-trans (eq-of-normC (E (b ∷ dx ∷ dy ∷ i ∷ [])) (padd (atom 0) (pmul (atom 1) (pmul (atom 2) (atom 3)))) (padd (atom 0) (pmul (atom 2) (pmul (atom 1) (atom 3)))) refl)
          (r-trans (add-congr (r-refl b) (mul-congr (r-refl dy) hi)) (eq-of-normC (E (y ∷ b ∷ [])) (padd (atom 1) (pmul (padd (atom 0) (pneg (atom 1))) pone)) (atom 0) refl)))
      go (inr h) = inr (dy , (mul dx j , (hdy , ((lin (envOf zer (y ∷ b ∷ ρ ∷ [])) (((padd (atom 1) (pneg (atom 2))) , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 2)) (padd (atom 0) (pneg (atom 1))) (hy1 , tt) refl) , ((lin (envOf zer (y ∷ b ∷ ρ ∷ [])) (((atom 0) , (padd (atom 1) (atom 2))) ∷ []) (1 ∷ []) 0 0 (padd (atom 0) (pneg (atom 1))) (atom 2) (hy2 , tt) refl) , (fst sb , (snd sb , (ex , ey))))))))
        where
        h4 : pos (four v)
        h4 = pos-mono hw (lin (envOf zer (u ∷ v ∷ [])) (((padd (padd (atom 0) (atom 1)) (padd (atom 0) (atom 1))) , (padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1))))) ∷ (pzero , (atom 0)) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 0 ∷ 4 ∷ []) 1 0 (padd (atom 0) (atom 1)) (padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1)))) (h , hu0 , hv0 , tt) refl)
        hdy : ap dy
        hdy = ap-mul {dy} {dy} (ap-of-four {v} (inl h4))
        j = fst (inv hdy) ; hj = snd (inv hdy)
        sb = s-bound {mul dx j} {v} {u} (sq-pos hdy) (sq-ratio {dy} {dx} {j} hj) (lin (envOf zer (u ∷ v ∷ [])) (((padd (padd (atom 0) (atom 1)) (padd (atom 0) (atom 1))) , (padd (atom 1) (padd (atom 1) (padd (atom 1) (atom 1))))) ∷ (pzero , (atom 1)) ∷ []) (1 ∷ 4 ∷ []) 1 0 (atom 0) (padd (atom 1) (padd (atom 1) (atom 1))) (h , hv0 , tt) refl)
        ey : r y (add b dy)
        ey = eq-of-normC (E (y ∷ b ∷ [])) (atom 0) (padd (atom 1) (padd (atom 0) (pneg (atom 1)))) refl
        ex : r x (add a (mul dy (mul dx j)))
        ex = r-symm (r-trans (eq-of-normC (E (a ∷ dy ∷ dx ∷ j ∷ [])) (padd (atom 0) (pmul (atom 1) (pmul (atom 2) (atom 3)))) (padd (atom 0) (pmul (atom 2) (pmul (atom 1) (atom 3)))) refl)
          (r-trans (add-congr (r-refl a) (mul-congr (r-refl dx) hj)) (eq-of-normC (E (x ∷ a ∷ [])) (padd (atom 1) (pmul (padd (atom 0) (pneg (atom 1))) pone)) (atom 0) refl)))
