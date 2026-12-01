-- ZTL.ZHull — znumsolve._hull, the solver's narrowing by a linear constraint: sound, and exact on the bound it moves.
-- Twin of ../ZTL/lean/ZHull.lean (2026-11-27), with the parts of ../ZTL/lean/ZLP.lean (OMul) and
-- ../ZTL/lean/ZSuperpose.lean (the sign-picked ends of an affine form) it rests on. --safe --without-K, no postulates.
--
-- Over any ordered ring given by its laws (OMul): for k·x + rest ⋈ 0 with the rest c0 + Σ c_j·p_j, p_j in their boxes,
-- `le`: k·x ≤ −rlo is SOUND (a satisfiable x is kept) and EXACT (the corner the signs pick satisfies it); `ge` the same
-- with rhi; `eq`: −rhi ≤ k·x ≤ −rlo, sound.
module ZTL.ZHull where

open import Prelude.Base
open import Prelude.List

record OMul (A : Set) : Set₁ where
  field
    zer : A
    add mul : A → A → A
    neg : A → A
    le : A → A → Set
    le-refl : (a : A) → le a a
    le-trans : {a b c : A} → le a b → le b c → le a c
    add-comm : (a b : A) → add a b ≡ add b a
    add-assoc : (a b c : A) → add (add a b) c ≡ add a (add b c)
    add-zero : (a : A) → add a zer ≡ a
    add-neg : (a : A) → add a (neg a) ≡ zer
    add-le-add-left : {a b : A} (c : A) → le a b → le (add c a) (add c b)
    mul-le-mul-nonneg : {c a b : A} → le zer c → le a b → le (mul c a) (mul c b)
    mul-le-mul-nonpos : {c a b : A} → le c zer → le a b → le (mul c b) (mul c a)

module _ {A : Set} (R : OMul A) where
  open OMul R

  le-≡ : {a b c d : A} → a ≡ b → c ≡ d → le a c → le b d
  le-≡ refl refl h = h

  zero-add : (a : A) → add zer a ≡ a
  zero-add a = trans (add-comm zer a) (add-zero a)

  add-le-add-right : {a b : A} (c : A) → le a b → le (add a c) (add b c)
  add-le-add-right {a} {b} c h = le-≡ (add-comm c a) (add-comm c b) (add-le-add-left c h)

  add-le-add : {a b c d : A} → le a b → le c d → le (add a c) (add b d)
  add-le-add {a} {b} {c} {d} h1 h2 = le-trans (add-le-add-right c h1) (add-le-add-left b h2)

  -- one term c·p, p ∈ [lo, hi], with the side its coefficient's sign picks
  record STerm : Set where
    constructor sterm
    field c lo hi p : A ; pos : Bool
  open STerm

  STermOK : STerm → Set
  STermOK u = le (lo u) (p u) × (le (p u) (hi u) × (((pos u ≡ true) → le zer (c u)) × ((pos u ≡ false) → le (c u) zer)))

  lowEnd highEnd : STerm → A
  lowEnd u = if pos u then lo u else hi u
  highEnd u = if pos u then hi u else lo u

  sumWith : (STerm → A) → List STerm → A
  sumWith e [] = zer
  sumWith e (u ∷ rest) = add (mul (c u) (e u)) (sumWith e rest)

  term-low : (u : STerm) → STermOK u → le (mul (c u) (lowEnd u)) (mul (c u) (p u))
  term-low (sterm c lo hi p true) (h1 , (h2 , (hp , hn))) = mul-le-mul-nonneg (hp refl) h1
  term-low (sterm c lo hi p false) (h1 , (h2 , (hp , hn))) = mul-le-mul-nonpos (hn refl) h2

  term-high : (u : STerm) → STermOK u → le (mul (c u) (p u)) (mul (c u) (highEnd u))
  term-high (sterm c lo hi p true) (h1 , (h2 , (hp , hn))) = mul-le-mul-nonneg (hp refl) h2
  term-high (sterm c lo hi p false) (h1 , (h2 , (hp , hn))) = mul-le-mul-nonpos (hn refl) h1

  sum-low : (l : List STerm) → ((u : STerm) → u ∈ l → STermOK u) → le (sumWith lowEnd l) (sumWith p l)
  sum-low [] _ = le-refl zer
  sum-low (u ∷ l) h = add-le-add (term-low u (h u here)) (sum-low l (λ v m → h v (there m)))

  sum-high : (l : List STerm) → ((u : STerm) → u ∈ l → STermOK u) → le (sumWith p l) (sumWith highEnd l)
  sum-high [] _ = le-refl zer
  sum-high (u ∷ l) h = add-le-add (term-high u (h u here)) (sum-high l (λ v m → h v (there m)))

  atLow atHigh : STerm → STerm
  atLow u = sterm (c u) (lo u) (hi u) (lowEnd u) (pos u)
  atHigh u = sterm (c u) (lo u) (hi u) (highEnd u) (pos u)

  sum-atLow : (l : List STerm) → sumWith p (map atLow l) ≡ sumWith lowEnd l
  sum-atLow [] = refl
  sum-atLow (u ∷ l) = cong (add (mul (c u) (lowEnd u))) (sum-atLow l)

  sum-atHigh : (l : List STerm) → sumWith p (map atHigh l) ≡ sumWith highEnd l
  sum-atHigh [] = refl
  sum-atHigh (u ∷ l) = cong (add (mul (c u) (highEnd u))) (sum-atHigh l)

  rest rlo rhi : A → List STerm → A
  rest c0 l = add c0 (sumWith p l)
  rlo c0 l = add c0 (sumWith lowEnd l)
  rhi c0 l = add c0 (sumWith highEnd l)

  -- a + b ≤ 0 ⇒ a ≤ −b, and back
  le-neg-of-add-le : {a b : A} → le (add a b) zer → le a (neg b)
  le-neg-of-add-le {a} {b} h = le-≡ e (zero-add (neg b)) (add-le-add-right (neg b) h)
    where
    e : add (add a b) (neg b) ≡ a
    e = trans (add-assoc a b (neg b)) (trans (cong (add a) (add-neg b)) (add-zero a))

  add-le-of-le-neg : {a b : A} → le a (neg b) → le (add a b) zer
  add-le-of-le-neg {a} {b} h = le-≡ refl (trans (add-comm (neg b) b) (add-neg b)) (add-le-add-right b h)

  neg-le-of-le-add : {a b : A} → le zer (add a b) → le (neg b) a
  neg-le-of-le-add {a} {b} h = le-≡ (zero-add (neg b)) e (add-le-add-right (neg b) h)
    where
    e : add (add a b) (neg b) ≡ a
    e = trans (add-assoc a b (neg b)) (trans (cong (add a) (add-neg b)) (add-zero a))

  le-add-of-neg-le : {a b : A} → le (neg b) a → le zer (add a b)
  le-add-of-neg-le {a} {b} h = le-≡ (trans (add-comm (neg b) b) (add-neg b)) refl (add-le-add-right b h)

  hull-le-sound : (k x c0 : A) (l : List STerm) → ((u : STerm) → u ∈ l → STermOK u) →
    le (add (mul k x) (rest c0 l)) zer → le (mul k x) (neg (rlo c0 l))
  hull-le-sound k x c0 l hl h = le-neg-of-add-le (le-trans (add-le-add-left (mul k x) (add-le-add-left c0 (sum-low l hl))) h)

  hull-le-exact : (k x c0 : A) (l : List STerm) → le (mul k x) (neg (rlo c0 l)) →
    le (add (mul k x) (rest c0 (map atLow l))) zer
  hull-le-exact k x c0 l h = le-≡ (cong (λ z → add (mul k x) (add c0 z)) (sym (sum-atLow l))) refl (add-le-of-le-neg h)

  hull-ge-sound : (k x c0 : A) (l : List STerm) → ((u : STerm) → u ∈ l → STermOK u) →
    le zer (add (mul k x) (rest c0 l)) → le (neg (rhi c0 l)) (mul k x)
  hull-ge-sound k x c0 l hl h = neg-le-of-le-add (le-trans h (add-le-add-left (mul k x) (add-le-add-left c0 (sum-high l hl))))

  hull-ge-exact : (k x c0 : A) (l : List STerm) → le (neg (rhi c0 l)) (mul k x) →
    le zer (add (mul k x) (rest c0 (map atHigh l)))
  hull-ge-exact k x c0 l h = le-≡ refl (cong (λ z → add (mul k x) (add c0 z)) (sym (sum-atHigh l))) (le-add-of-neg-le h)

  hull-eq-sound : (k x c0 : A) (l : List STerm) → ((u : STerm) → u ∈ l → STermOK u) →
    add (mul k x) (rest c0 l) ≡ zer → le (neg (rhi c0 l)) (mul k x) × le (mul k x) (neg (rlo c0 l))
  hull-eq-sound k x c0 l hl h =
    hull-ge-sound k x c0 l hl (le-≡ refl (sym h) (le-refl zer)) , hull-le-sound k x c0 l hl (le-≡ (sym h) refl (le-refl zer))
