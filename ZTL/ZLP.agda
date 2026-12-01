-- ZTL.ZLP — weak duality for the kernel's linear bounds, over any ordered ring given by its laws: the lower bound is
-- sound, an infeasibility certificate is sound (Farkas, constructive), and the box-minimum of an affine form read from
-- the corners bounds every value.
-- Twin of ../ZTL/lean/ZLP.lean (Logik2, 2026-11-28). Field zero → zr (ℕ's constructor is in scope). OMul carries its ring
-- as the field `ring` (Lean: extends). NOT PORTED: intOMul, the ℤ instance (nonvacuity only; in Lean built from core
-- Int lemmas, which carry propext, so it is not a zero-axiom object there either) and its example.
module ZTL.ZLP where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)

record ORing (α : Set) : Set₁ where
  field
    zr : α
    add : α → α → α
    neg : α → α
    mul : α → α → α
    le : α → α → Set
    le-refl : (a : α) → le a a
    le-trans : {a b c : α} → le a b → le b c → le a c
    add-comm : (a b : α) → add a b ≡ add b a
    add-assoc : (a b c : α) → add (add a b) c ≡ add a (add b c)
    add-zero : (a : α) → add a zr ≡ a
    add-neg : (a : α) → add a (neg a) ≡ zr
    add-le-add-left : {a b : α} (c : α) → le a b → le (add c a) (add c b)
    mul-nonneg : {a b : α} → le zr a → le zr b → le zr (mul a b)
    zero-add-zero : add zr zr ≡ zr

transp : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
transp P refl p = p

module _ {α : Set} (R : ORing α) where
  open ORing R

  wsum : List (α × α) → α
  wsum [] = zr
  wsum ((y , g) ∷ rest) = add (mul y g) (wsum rest)

  wsum-nonneg : (l : List (α × α)) → ((yh : α × α) → yh ∈ l → le zr (fst yh) × le zr (snd yh)) → le zr (wsum l)
  wsum-nonneg [] _ = le-refl zr
  wsum-nonneg ((y , g) ∷ rest) h =
    le-trans (transp (λ q → le q (add (mul y g) zr)) zero-add-zero
               (transp (λ q → le (add zr zr) q) (add-comm zr (mul y g)) (add-le-add-left zr hp)))
             (add-le-add-left (mul y g) hr)
    where
    hp : le zr (mul y g)
    hp = mul-nonneg (fst (h (y , g) here)) (snd (h (y , g) here))
    hr : le zr (wsum rest)
    hr = wsum-nonneg rest (λ z hz → h z (there hz))

  sub-le : (c s : α) → le zr s → le (add c (neg s)) c
  sub-le c s hs = transp (λ q → le (add c (neg s)) q) rhs (transp (λ q → le q (add (add c (neg s)) s)) (add-zero (add c (neg s))) h)
    where
    h : le (add (add c (neg s)) zr) (add (add c (neg s)) s)
    h = add-le-add-left (add c (neg s)) hs
    rhs : add (add c (neg s)) s ≡ c
    rhs = trans (add-assoc c (neg s) s) (trans (cong (add c) (add-comm (neg s) s)) (trans (cong (add c) (add-neg s)) (add-zero c)))

  lower-bound-sound : (cost L : α) (l : List (α × α)) → ((yh : α × α) → yh ∈ l → le zr (fst yh) × le zr (snd yh)) →
                      le L (add cost (neg (wsum l))) → le L cost
  lower-bound-sound cost L l feasible min-sound = le-trans min-sound (sub-le cost (wsum l) (wsum-nonneg l feasible))

  infeasible-sound : (M : α) (l : List (α × α)) → le (wsum l) M → ¬ (le zr M) →
                     ¬ ((yh : α × α) → yh ∈ l → le zr (fst yh) × le zr (snd yh))
  infeasible-sound M l max-sound ng feasible = ng (le-trans (wsum-nonneg l feasible) max-sound)

record OMul (α : Set) : Set₁ where
  field
    ring : ORing α
    mul-comm : (a b : α) → ORing.mul ring a b ≡ ORing.mul ring b a
    le-total : (a b : α) → ORing.le ring a b ⊎ ORing.le ring b a
    mul-le-mul-nonneg : {c a b : α} → ORing.le ring (ORing.zr ring) c → ORing.le ring a b →
                        ORing.le ring (ORing.mul ring c a) (ORing.mul ring c b)
    mul-le-mul-nonpos : {c a b : α} → ORing.le ring c (ORing.zr ring) → ORing.le ring a b →
                        ORing.le ring (ORing.mul ring c b) (ORing.mul ring c a)
    add-le-add-right : {a b : α} (c : α) → ORing.le ring a b → ORing.le ring (ORing.add ring a c) (ORing.add ring b c)

record Term (α : Set) : Set where
  constructor term
  field
    c1 c2 c x1 x2 x m : α

module _ {α : Set} (R : OMul α) where
  open OMul R
  open ORing ring

  transp2 : (P : α → α → Set) {a b c d : α} → a ≡ b → c ≡ d → P a c → P b d
  transp2 P refl refl p = p

  corner-below : {a1 a2 x1 x2 a x C : α} → le a1 a → le a a2 → le x1 x → le x x2 →
                 le C (mul a1 x1) → le C (mul a1 x2) → le C (mul a2 x1) → le C (mul a2 x2) → le C (mul a x)
  corner-below {a1} {a2} {x1} {x2} {a} {x} {C} ha1 ha2 hx1 hx2 c11 c12 c21 c22 with le-total zr x
  ... | inl hx with le-total zr a1
  ...   | inl hp = le-trans c11 (le-trans (mul-le-mul-nonneg hp hx1) h1)
    where h1 = transp2 le (mul-comm x a1) (mul-comm x a) (mul-le-mul-nonneg hx ha1)
  ...   | inr hn = le-trans c12 (le-trans (mul-le-mul-nonpos hn hx2) h1)
    where h1 = transp2 le (mul-comm x a1) (mul-comm x a) (mul-le-mul-nonneg hx ha1)
  corner-below {a1} {a2} {x1} {x2} {a} {x} {C} ha1 ha2 hx1 hx2 c11 c12 c21 c22 | inr hx with le-total zr a2
  ...   | inl hp = le-trans c21 (le-trans (mul-le-mul-nonneg hp hx1) h2)
    where h2 = transp2 le (mul-comm x a2) (mul-comm x a) (mul-le-mul-nonpos hx ha2)
  ...   | inr hn = le-trans c22 (le-trans (mul-le-mul-nonpos hn hx2) h2)
    where h2 = transp2 le (mul-comm x a2) (mul-comm x a) (mul-le-mul-nonpos hx ha2)

  add-le-add : {a b c d : α} → le a b → le c d → le (add a c) (add b d)
  add-le-add {a} {b} {c} {d} h1 h2 = le-trans (add-le-add-right c h1) (add-le-add-left b h2)

  TermOK : Term α → Set
  TermOK t = le (Term.c1 t) (Term.c t) × le (Term.c t) (Term.c2 t) × le (Term.x1 t) (Term.x t) × le (Term.x t) (Term.x2 t) ×
             le (Term.m t) (mul (Term.c1 t) (Term.x1 t)) × le (Term.m t) (mul (Term.c1 t) (Term.x2 t)) ×
             le (Term.m t) (mul (Term.c2 t) (Term.x1 t)) × le (Term.m t) (mul (Term.c2 t) (Term.x2 t))

  sumM sumV : List (Term α) → α
  sumM [] = zr
  sumM (t ∷ rest) = add (Term.m t) (sumM rest)
  sumV [] = zr
  sumV (t ∷ rest) = add (mul (Term.c t) (Term.x t)) (sumV rest)

  sums : (l : List (Term α)) → ((t : Term α) → t ∈ l → TermOK t) → le (sumM l) (sumV l)
  sums [] _ = le-refl zr
  sums (t ∷ rest) hl = add-le-add hm (sums rest (λ z hz → hl z (there hz)))
    where
    ht = hl t here
    hm = corner-below (fst ht) (fst (snd ht)) (fst (snd (snd ht))) (fst (snd (snd (snd ht))))
           (fst (snd (snd (snd (snd ht))))) (fst (snd (snd (snd (snd (snd ht))))))
           (fst (snd (snd (snd (snd (snd (snd ht))))))) (snd (snd (snd (snd (snd (snd (snd ht)))))))

  affine-min-sound : (e0lo e0 : α) → le e0lo e0 → (l : List (Term α)) → ((t : Term α) → t ∈ l → TermOK t) →
                     le (add e0lo (sumM l)) (add e0 (sumV l))
  affine-min-sound e0lo e0 h0 l hl = add-le-add h0 (sums l hl)

  lower-bound-sound-box : (cost e0lo e0 : α) (l : List (α × α)) (ts : List (Term α)) →
    ((yh : α × α) → yh ∈ l → le zr (fst yh) × le zr (snd yh)) → add cost (neg (wsum ring l)) ≡ add e0 (sumV ts) →
    le e0lo e0 → ((t : Term α) → t ∈ ts → TermOK t) → le (add e0lo (sumM ts)) cost
  lower-bound-sound-box cost e0lo e0 l ts feasible affine h0 hts =
    lower-bound-sound ring cost (add e0lo (sumM ts)) l feasible
      (transp (λ q → le (add e0lo (sumM ts)) q) (sym affine) (affine-min-sound e0lo e0 h0 ts hts))
