-- Q.OF — the kernel's ordered field given by its laws (twin of ../ZTL/lean/ZNet.lean's `OF`), its sums S and the
-- quadratic forms of ZRound (qf, rtr: qf-rtr-nonneg — xᵀ(RᵀR)x ≥ 0, qf-add, qf-congr): the ground the Agda twins of
-- QZ8–QZ14 stand on. Equality is Agda's ≡ (as Lean's = in ZNet). Ring identities through VR's normaliser on the
-- ring the laws give (crOf). Ring holes filled by tools/gen/agdagen.py from tools/gen/OF.agda.in.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.OF where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm

record OF (α : Set) : Set₁ where
  field
    zer one : α
    add mul : α → α → α
    neg : α → α
    le : α → α → Set
    add-comm : (a b : α) → add a b ≡ add b a
    add-assoc : (a b c : α) → add (add a b) c ≡ add a (add b c)
    add-zero : (a : α) → add a zer ≡ a
    add-neg : (a : α) → add a (neg a) ≡ zer
    mul-comm : (a b : α) → mul a b ≡ mul b a
    mul-assoc : (a b c : α) → mul (mul a b) c ≡ mul a (mul b c)
    mul-one : (a : α) → mul a one ≡ a
    mul-zero : (a : α) → mul a zer ≡ zer
    mul-add : (a b c : α) → mul a (add b c) ≡ add (mul a b) (mul a c)
    neg-mul : (a b : α) → mul (neg a) b ≡ neg (mul a b)
    neg-neg : (a : α) → neg (neg a) ≡ a
    le-refl : (a : α) → le a a
    le-trans : {a b c : α} → le a b → le b c → le a c
    add-le-add : {a b c d : α} → le a b → le c d → le (add a c) (add b d)
    mul-le-mul-left : {a b c : α} → le zer c → le a b → le (mul c a) (mul c b)
    mul-nonneg : {a b : α} → le zer a → le zer b → le zer (mul a b)
    sq-nonneg : (a : α) → le zer (mul a a)
    nonpos-mul : {a b : α} → le a zer → le zer b → le (mul a b) zer
    le-of-double : {a b : α} → le (add a a) (add b b) → le a b
    le-total : (a b : α) → le a b ⊎ le b a
    le-antisymm : {a b : α} → le a b → le b a → a ≡ b
    mul-eq-zero : {a b : α} → mul a b ≡ zer → (a ≡ zer) ⊎ (b ≡ zer)
    abs : α → α
    abs-mul : (a b : α) → abs (mul a b) ≡ mul (abs a) (abs b)
    abs-add : (a b : α) → le (abs (add a b)) (add (abs a) (abs b))
    abs-zero : abs zer ≡ zer
    abs-nonneg : (a : α) → le zer (abs a)
    abs-of-nonneg : {a : α} → le zer a → abs a ≡ a
    abs-neg : (a : α) → abs (neg a) ≡ abs a

module OFL {α : Set} (F : OF α) where
  open OF F

  zero-add : (a : α) → add zer a ≡ a
  zero-add a = trans (add-comm zer a) (add-zero a)

  zero-mul : (a : α) → mul zer a ≡ zer
  zero-mul a = trans (mul-comm zer a) (mul-zero a)

  one-mul : (a : α) → mul one a ≡ a
  one-mul a = trans (mul-comm one a) (mul-one a)

  add-mul : (a b c : α) → mul (add a b) c ≡ add (mul a c) (mul b c)
  add-mul a b c = trans (mul-comm (add a b) c) (trans (mul-add c a b) (cong₂ add (mul-comm c a) (mul-comm c b)))

  add4 : (a b c d : α) → add (add a b) (add c d) ≡ add (add a c) (add b d)
  add4 a b c d = trans (add-assoc a b (add c d))
    (trans (cong (add a) (trans (sym (add-assoc b c d)) (trans (cong (λ t → add t d) (add-comm b c)) (add-assoc c b d))))
      (sym (add-assoc a c (add b d))))

  eq-neg-of-add : {a b : α} → add a b ≡ zer → a ≡ neg b
  eq-neg-of-add {a} {b} h = trans (sym (add-zero a)) (trans (cong (add a) (sym (add-neg b)))
    (trans (sym (add-assoc a b (neg b))) (trans (cong (λ t → add t (neg b)) h) (zero-add (neg b)))))

  neg-zero : neg zer ≡ zer
  neg-zero = trans (sym (zero-add (neg zer))) (add-neg zer)

  neg-add : (a b : α) → neg (add a b) ≡ add (neg a) (neg b)
  neg-add a b = trans (cong neg (eq-neg-of-add h)) (neg-neg _)
    where
    h : add (add a b) (add (neg a) (neg b)) ≡ zer
    h = trans (add4 a b (neg a) (neg b)) (trans (cong₂ add (add-neg a) (add-neg b)) (add-zero zer))

  mul-neg : (a b : α) → mul a (neg b) ≡ neg (mul a b)
  mul-neg a b = trans (mul-comm a (neg b)) (trans (neg-mul b a) (cong neg (mul-comm b a)))

  -- the commutative ring the laws give, for VR's normaliser (equality: ≡)
  csrOf : CSR α
  csrOf = record
    { r = _≡_ ; r-refl = λ a → refl ; r-symm = sym ; r-trans = trans
    ; add = add ; mul = mul ; neg = neg ; zer = zer ; one = one
    ; add-congr = cong₂ add ; mul-congr = cong₂ mul ; neg-congr = cong neg
    ; add-comm = add-comm ; add-assoc = add-assoc ; zero-add = zero-add
    ; mul-comm = mul-comm ; mul-assoc = mul-assoc ; one-mul = one-mul ; zero-mul = zero-mul
    ; mul-add = mul-add ; neg-add = neg-add ; neg-mul = neg-mul ; neg-neg = neg-neg ; neg-zero = neg-zero }

  crOf : CR α
  crOf = record { csr = csrOf ; add-neg = add-neg }

  open CRN crOf using (eq-of-normC)

  E : List α → ℕ → α
  E = envOf zer

  -- ── sums Σ_{i ∈ l} f i ──
  S : List ℕ → (ℕ → α) → α
  S [] f = zer
  S (i ∷ l) f = add (f i) (S l f)

  S-add : (f g : ℕ → α) (l : List ℕ) → S l (λ i → add (f i) (g i)) ≡ add (S l f) (S l g)
  S-add f g [] = sym (add-zero zer)
  S-add f g (i ∷ l) = trans (cong (add (add (f i) (g i))) (S-add f g l))
    (eq-of-normC (E ((f i) ∷ (g i) ∷ (S l f) ∷ (S l g) ∷ [])) (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)

  S-mul : (c : α) (f : ℕ → α) (l : List ℕ) → S l (λ i → mul c (f i)) ≡ mul c (S l f)
  S-mul c f [] = sym (mul-zero c)
  S-mul c f (i ∷ l) = trans (cong (add (mul c (f i))) (S-mul c f l)) (sym (mul-add c (f i) (S l f)))

  S-congr : (f g : ℕ → α) (l : List ℕ) → ((i : ℕ) → i ∈ l → f i ≡ g i) → S l f ≡ S l g
  S-congr f g [] h = refl
  S-congr f g (i ∷ l) h = cong₂ add (h i here) (S-congr f g l (λ j hj → h j (there hj)))

  S-le : (f g : ℕ → α) (l : List ℕ) → ((i : ℕ) → i ∈ l → le (f i) (g i)) → le (S l f) (S l g)
  S-le f g [] h = le-refl zer
  S-le f g (i ∷ l) h = add-le-add (h i here) (S-le f g l (λ j hj → h j (there hj)))

  S-zero : (l : List ℕ) → S l (λ _ → zer) ≡ zer
  S-zero [] = refl
  S-zero (_ ∷ m) = trans (cong (add zer) (S-zero m)) (add-zero zer)

  S-swap : (a : ℕ → ℕ → α) (m l : List ℕ) → S l (λ i → S m (λ j → a i j)) ≡ S m (λ j → S l (λ i → a i j))
  S-swap a m [] = sym (S-zero m)
  S-swap a m (i ∷ l) = trans (cong (add (S m (λ j → a i j))) (S-swap a m l))
    (sym (S-add (λ j → a i j) (λ j → S l (λ i' → a i' j)) m))

  S-nonneg : (f : ℕ → α) (l : List ℕ) → ((i : ℕ) → i ∈ l → le zer (f i)) → le zer (S l f)
  S-nonneg f l h = subst-le (S-zero l) (S-le (λ _ → zer) f l h)
    where
    subst-le : {u v : α} → u ≡ v → le u (S l f) → le v (S l f)
    subst-le refl k = k

  S-mul-right : (c : α) (f : ℕ → α) (l : List ℕ) → S l (λ i → mul (f i) c) ≡ mul (S l f) c
  S-mul-right c f l = trans (S-congr (λ i → mul (f i) c) (λ i → mul c (f i)) l (λ i _ → mul-comm (f i) c))
    (trans (S-mul c f l) (mul-comm c (S l f)))

  S-prod : (f g : ℕ → α) (l : List ℕ) → S l (λ i → S l (λ j → mul (f i) (g j))) ≡ mul (S l f) (S l g)
  S-prod f g l = trans (S-congr (λ i → S l (λ j → mul (f i) (g j))) (λ i → mul (f i) (S l g)) l (λ i _ → S-mul (f i) g l))
    (S-mul-right (S l g) f l)

  S-neg : (f : ℕ → α) (l : List ℕ) → S l (λ i → neg (f i)) ≡ neg (S l f)
  S-neg f [] = sym neg-zero
  S-neg f (i ∷ l) = trans (cong (add (neg (f i))) (S-neg f l)) (sym (neg-add (f i) (S l f)))

  -- ── the quadratic form xᵀ M x and RᵀR (ZRound) ──
  qf : List ℕ → (ℕ → ℕ → α) → (ℕ → α) → α
  qf l M x = S l (λ i → S l (λ j → mul (x i) (mul (M i j) (x j))))

  rtr : List ℕ → (ℕ → ℕ → α) → ℕ → ℕ → α
  rtr l R i j = S l (λ m → mul (R m i) (R m j))

  qf-rtr : (l : List ℕ) (R : ℕ → ℕ → α) (x : ℕ → α) →
    qf l (rtr l R) x ≡ S l (λ m → mul (S l (λ i → mul (R m i) (x i))) (S l (λ j → mul (R m j) (x j))))
  qf-rtr l R x =
    trans (S-congr _ (λ i → S l (λ j → S l (λ m → mul (mul (R m i) (x i)) (mul (R m j) (x j))))) l
             (λ i _ → S-congr _ (λ j → S l (λ m → mul (mul (R m i) (x i)) (mul (R m j) (x j)))) l (λ j _ → h1 i j)))
      (trans (S-congr _ (λ i → S l (λ m → S l (λ j → mul (mul (R m i) (x i)) (mul (R m j) (x j))))) l
                (λ i _ → S-swap (λ j m → mul (mul (R m i) (x i)) (mul (R m j) (x j))) l l))
        (trans (S-swap (λ i m → S l (λ j → mul (mul (R m i) (x i)) (mul (R m j) (x j)))) l l)
          (S-congr _ _ l (λ m _ → S-prod (λ i → mul (R m i) (x i)) (λ j → mul (R m j) (x j)) l))))
    where
    h1 : (i j : ℕ) → mul (x i) (mul (S l (λ m → mul (R m i) (R m j))) (x j)) ≡ S l (λ m → mul (mul (R m i) (x i)) (mul (R m j) (x j)))
    h1 i j = trans (cong (mul (x i)) (mul-comm (S l (λ m → mul (R m i) (R m j))) (x j)))
      (trans (cong (mul (x i)) (sym (S-mul (x j) (λ m → mul (R m i) (R m j)) l)))
        (trans (sym (S-mul (x i) (λ m → mul (x j) (mul (R m i) (R m j))) l))
          (S-congr _ _ l (λ m _ → (eq-of-normC (E ((x i) ∷ (x j) ∷ (R m i) ∷ (R m j) ∷ [])) (pmul (atom 0) (pmul (atom 1) (pmul (atom 2) (atom 3)))) (pmul (pmul (atom 2) (atom 0)) (pmul (atom 3) (atom 1))) refl)))))

  -- xᵀ(RᵀR)x ≥ 0
  qf-rtr-nonneg : (l : List ℕ) (R : ℕ → ℕ → α) (x : ℕ → α) → le zer (qf l (rtr l R) x)
  qf-rtr-nonneg l R x = go (sym (qf-rtr l R x)) (S-nonneg _ l (λ m _ → sq-nonneg _))
    where
    go : {u v : α} → u ≡ v → le zer u → le zer v
    go refl k = k

  qf-add : (l : List ℕ) (A D : ℕ → ℕ → α) (x : ℕ → α) → qf l (λ i j → add (A i j) (D i j)) x ≡ add (qf l A x) (qf l D x)
  qf-add l A D x = trans (S-congr _ (λ i → add (S l (λ j → mul (x i) (mul (A i j) (x j)))) (S l (λ j → mul (x i) (mul (D i j) (x j))))) l
      (λ i _ → trans (S-congr _ (λ j → add (mul (x i) (mul (A i j) (x j))) (mul (x i) (mul (D i j) (x j)))) l
        (λ j _ → (eq-of-normC (E ((x i) ∷ (x j) ∷ (A i j) ∷ (D i j) ∷ [])) (pmul (atom 0) (pmul (padd (atom 2) (atom 3)) (atom 1))) (padd (pmul (atom 0) (pmul (atom 2) (atom 1))) (pmul (atom 0) (pmul (atom 3) (atom 1)))) refl)))
        (S-add (λ j → mul (x i) (mul (A i j) (x j))) (λ j → mul (x i) (mul (D i j) (x j))) l)))
    (S-add (λ i → S l (λ j → mul (x i) (mul (A i j) (x j)))) (λ i → S l (λ j → mul (x i) (mul (D i j) (x j)))) l)

  qf-congr : (l : List ℕ) (M N : ℕ → ℕ → α) (x : ℕ → α) → ((i j : ℕ) → i ∈ l → j ∈ l → M i j ≡ N i j) → qf l M x ≡ qf l N x
  qf-congr l M N x h = S-congr _ _ l (λ i hi → S-congr _ _ l (λ j hj → cong (λ t → mul (x i) (mul t (x j))) (h i j hi hj)))
