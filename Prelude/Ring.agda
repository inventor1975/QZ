-- Prelude.Ring — a normaliser for ℕ as a commutative semiring: our own `ring`. An expression over n variables is
-- brought to a CANONICAL Horner form (coefficient lists with no trailing zero); `solve` proves two expressions equal
-- when their normal forms coincide — checked by refl, i.e. by computation. Soundness (`sound`) is proved once, from
-- the semiring laws in Prelude.NatRing; so a solved equation is a theorem, not a trust. Polynomials over ℕ that agree
-- as functions have equal coefficients, so the normal form is complete for equalities of polynomial expressions.
-- `solve≤` proves e₁ ≤ e₂ when every coefficient of e₂ dominates e₁'s (a hypothesis-free monotone inequality).
-- The reflection macros that build the expressions from a goal are in Prelude.RingTactic.
module Prelude.Ring where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.NatRing
open import Prelude.List using (length)

------------------------------------------------------------------------
-- Expressions

infixl 6 _:+_
infixl 7 _:*_
data Expr (n : ℕ) : Set where
  var : Fin n → Expr n
  con : ℕ → Expr n
  _:+_ _:*_ : Expr n → Expr n → Expr n

Env : ℕ → Set
Env n = Fin n → ℕ

-- An environment from a list (what the macros in Prelude.RingTactic build).
envOf : (xs : List ℕ) → Env (length xs)
envOf [] ()
envOf (x ∷ xs) fzero = x
envOf (x ∷ xs) (fsuc i) = envOf xs i

⟦_⟧ : {n : ℕ} → Expr n → Env n → ℕ
⟦ var i ⟧ ρ = ρ i
⟦ con c ⟧ ρ = c
⟦ a :+ b ⟧ ρ = ⟦ a ⟧ ρ + ⟦ b ⟧ ρ
⟦ a :* b ⟧ ρ = ⟦ a ⟧ ρ * ⟦ b ⟧ ρ

------------------------------------------------------------------------
-- Horner normal forms: H (c₀ ∷ c₁ ∷ …) = c₀ + x·(c₁ + x·(…)), x the first variable, cᵢ over the rest

data Poly : ℕ → Set where
  K : ℕ → Poly zero
  H : {n : ℕ} → List (Poly n) → Poly (suc n)

tl : {n : ℕ} → Env (suc n) → Env n
tl ρ i = ρ (fsuc i)

mutual
  ⟦_⟧P : {n : ℕ} → Poly n → Env n → ℕ
  ⟦ K c ⟧P ρ = c
  ⟦ H cs ⟧P ρ = hor cs (ρ fzero) (tl ρ)

  hor : {n : ℕ} → List (Poly n) → ℕ → Env n → ℕ
  hor [] x ρ = 0
  hor (c ∷ cs) x ρ = ⟦ c ⟧P ρ + x * hor cs x ρ

isZero : {n : ℕ} → Poly n → Bool
isZero (K zero) = true
isZero (K (suc _)) = false
isZero (H []) = true
isZero (H (_ ∷ _)) = false

isZero-sound : {n : ℕ} (p : Poly n) (ρ : Env n) → isZero p ≡ true → ⟦ p ⟧P ρ ≡ 0
isZero-sound (K zero) ρ _ = refl
isZero-sound (K (suc _)) ρ ()
isZero-sound (H []) ρ _ = refl
isZero-sound (H (_ ∷ _)) ρ ()

zeroP : (n : ℕ) → Poly n
zeroP zero = K 0
zeroP (suc n) = H []

zeroP-sound : (n : ℕ) (ρ : Env n) → ⟦ zeroP n ⟧P ρ ≡ 0
zeroP-sound zero ρ = refl
zeroP-sound (suc n) ρ = refl

-- The smart cons: no trailing zero.
private
  cons0 : {n : ℕ} → Bool → Poly n → List (Poly n)
  cons0 true c = []
  cons0 false c = c ∷ []

infixr 5 _∷'_
_∷'_ : {n : ℕ} → Poly n → List (Poly n) → List (Poly n)
c ∷' [] = cons0 (isZero c) c
c ∷' (d ∷ ds) = c ∷ d ∷ ds

∷'-sound : {n : ℕ} (c : Poly n) (cs : List (Poly n)) (x : ℕ) (ρ : Env n) →
           hor (c ∷' cs) x ρ ≡ ⟦ c ⟧P ρ + x * hor cs x ρ
∷'-sound c [] x ρ = go (isZero c) refl
  where
  go : (b : Bool) → isZero c ≡ b → hor (cons0 b c) x ρ ≡ ⟦ c ⟧P ρ + x * 0
  go true e = sym (cong₂ _+_ (isZero-sound c ρ e) (*-zero x))
  go false e = refl
∷'-sound c (d ∷ ds) x ρ = refl

constP : (n : ℕ) → ℕ → Poly n
constP zero c = K c
constP (suc n) c = H (constP n c ∷' [])

constP-sound : (n : ℕ) (c : ℕ) (ρ : Env n) → ⟦ constP n c ⟧P ρ ≡ c
constP-sound zero c ρ = refl
constP-sound (suc n) c ρ =
  trans (∷'-sound (constP n c) [] (ρ fzero) (tl ρ))
        (trans (cong₂ _+_ (constP-sound n c (tl ρ)) (*-zero (ρ fzero))) (+-zero c))

varP : (n : ℕ) → Fin n → Poly n
varP zero ()
varP (suc n) fzero = H (zeroP n ∷' (constP n 1 ∷' []))
varP (suc n) (fsuc i) = H (varP n i ∷' [])

varP-sound : (n : ℕ) (i : Fin n) (ρ : Env n) → ⟦ varP n i ⟧P ρ ≡ ρ i
varP-sound zero () ρ
varP-sound (suc n) fzero ρ =
  trans (∷'-sound (zeroP n) (constP n 1 ∷' []) x ρ')
  (trans (cong₂ _+_ (zeroP-sound n ρ') (cong (x *_) (∷'-sound (constP n 1) [] x ρ')))
  (trans (cong (λ t → x * (t + x * 0)) (constP-sound n 1 ρ'))
  (trans (cong (λ t → x * (1 + t)) (*-zero x)) (*-one x))))
  where
  x = ρ fzero
  ρ' = tl ρ
varP-sound (suc n) (fsuc i) ρ =
  trans (∷'-sound (varP n i) [] (ρ fzero) (tl ρ))
        (trans (cong₂ _+_ (varP-sound n i (tl ρ)) (*-zero (ρ fzero))) (+-zero (ρ (fsuc i))))

------------------------------------------------------------------------
-- Addition

mutual
  addP : {n : ℕ} → Poly n → Poly n → Poly n
  addP (K a) (K b) = K (a + b)
  addP (H xs) (H ys) = H (addL xs ys)

  addL : {n : ℕ} → List (Poly n) → List (Poly n) → List (Poly n)
  addL [] ys = ys
  addL (x ∷ xs) [] = x ∷ xs
  addL (x ∷ xs) (y ∷ ys) = addP x y ∷' addL xs ys

mutual
  addP-sound : {n : ℕ} (p q : Poly n) (ρ : Env n) → ⟦ addP p q ⟧P ρ ≡ ⟦ p ⟧P ρ + ⟦ q ⟧P ρ
  addP-sound (K a) (K b) ρ = refl
  addP-sound (H xs) (H ys) ρ = addL-sound xs ys (ρ fzero) (tl ρ)

  addL-sound : {n : ℕ} (xs ys : List (Poly n)) (x : ℕ) (ρ : Env n) → hor (addL xs ys) x ρ ≡ hor xs x ρ + hor ys x ρ
  addL-sound [] ys x ρ = refl
  addL-sound (a ∷ as) [] x ρ = sym (+-zero _)
  addL-sound (a ∷ as) (b ∷ bs) x ρ =
    trans (∷'-sound (addP a b) (addL as bs) x ρ)
    (trans (cong₂ _+_ (addP-sound a b ρ) (cong (x *_) (addL-sound as bs x ρ)))
    (trans (cong ((⟦ a ⟧P ρ + ⟦ b ⟧P ρ) +_) (*-distribˡ x (hor as x ρ) (hor bs x ρ)))
           (interchange (⟦ a ⟧P ρ) (⟦ b ⟧P ρ) (x * hor as x ρ) (x * hor bs x ρ))))

------------------------------------------------------------------------
-- Multiplication

mutual
  mulP : {n : ℕ} → Poly n → Poly n → Poly n
  mulP (K a) (K b) = K (a * b)
  mulP (H xs) (H ys) = H (mulL xs ys)

  -- (x₀ + X·xs)·Y = x₀·Y + X·(xs·Y)
  mulL : {n : ℕ} → List (Poly n) → List (Poly n) → List (Poly n)
  mulL [] ys = []
  mulL {n} (x ∷ xs) ys = addL (mulC x ys) (zeroP n ∷' mulL xs ys)

  -- a coefficient times a coefficient list
  mulC : {n : ℕ} → Poly n → List (Poly n) → List (Poly n)
  mulC c [] = []
  mulC c (y ∷ ys) = mulP c y ∷' mulC c ys

private
  swap-mid : (x c h : ℕ) → x * (c * h) ≡ c * (x * h)
  swap-mid x c h = trans (sym (*-assoc x c h)) (trans (cong (_* h) (*-comm x c)) (*-assoc c x h))

mutual
  mulP-sound : {n : ℕ} (p q : Poly n) (ρ : Env n) → ⟦ mulP p q ⟧P ρ ≡ ⟦ p ⟧P ρ * ⟦ q ⟧P ρ
  mulP-sound (K a) (K b) ρ = refl
  mulP-sound (H xs) (H ys) ρ = mulL-sound xs ys (ρ fzero) (tl ρ)

  mulL-sound : {n : ℕ} (xs ys : List (Poly n)) (x : ℕ) (ρ : Env n) → hor (mulL xs ys) x ρ ≡ hor xs x ρ * hor ys x ρ
  mulL-sound [] ys x ρ = refl
  mulL-sound {n} (a ∷ as) ys x ρ =
    trans (addL-sound (mulC a ys) (zeroP n ∷' mulL as ys) x ρ)
    (trans (cong₂ _+_ (mulC-sound a ys x ρ)
                      (trans (∷'-sound (zeroP n) (mulL as ys) x ρ)
                             (cong₂ _+_ (zeroP-sound n ρ) (cong (x *_) (mulL-sound as ys x ρ)))))
    (trans (cong (⟦ a ⟧P ρ * hor ys x ρ +_) (sym (*-assoc x (hor as x ρ) (hor ys x ρ))))
           (sym (*-distribʳ (⟦ a ⟧P ρ) (x * hor as x ρ) (hor ys x ρ)))))

  mulC-sound : {n : ℕ} (c : Poly n) (ys : List (Poly n)) (x : ℕ) (ρ : Env n) → hor (mulC c ys) x ρ ≡ ⟦ c ⟧P ρ * hor ys x ρ
  mulC-sound c [] x ρ = sym (*-zero (⟦ c ⟧P ρ))
  mulC-sound c (y ∷ ys) x ρ =
    trans (∷'-sound (mulP c y) (mulC c ys) x ρ)
    (trans (cong₂ _+_ (mulP-sound c y ρ) (cong (x *_) (mulC-sound c ys x ρ)))
    (trans (cong (⟦ c ⟧P ρ * ⟦ y ⟧P ρ +_) (swap-mid x (⟦ c ⟧P ρ) (hor ys x ρ)))
           (sym (*-distribˡ (⟦ c ⟧P ρ) (⟦ y ⟧P ρ) (x * hor ys x ρ)))))

------------------------------------------------------------------------
-- Normalisation and the solver

norm : {n : ℕ} → Expr n → Poly n
norm {n} (var i) = varP n i
norm {n} (con c) = constP n c
norm (a :+ b) = addP (norm a) (norm b)
norm (a :* b) = mulP (norm a) (norm b)

sound : {n : ℕ} (e : Expr n) (ρ : Env n) → ⟦ norm e ⟧P ρ ≡ ⟦ e ⟧ ρ
sound {n} (var i) ρ = varP-sound n i ρ
sound {n} (con c) ρ = constP-sound n c ρ
sound (a :+ b) ρ = trans (addP-sound (norm a) (norm b) ρ) (cong₂ _+_ (sound a ρ) (sound b ρ))
sound (a :* b) ρ = trans (mulP-sound (norm a) (norm b) ρ) (cong₂ _*_ (sound a ρ) (sound b ρ))

-- Two expressions with the same normal form are equal at every environment.
solve : {n : ℕ} (e₁ e₂ : Expr n) → norm e₁ ≡ norm e₂ → (ρ : Env n) → ⟦ e₁ ⟧ ρ ≡ ⟦ e₂ ⟧ ρ
solve e₁ e₂ eq ρ = trans (sym (sound e₁ ρ)) (trans (cong (λ p → ⟦ p ⟧P ρ) eq) (sound e₂ ρ))

------------------------------------------------------------------------
-- Monotone inequalities: e₁ ≤ e₂ when e₂ = e₁ + (a polynomial)

private
  _∸_ : ℕ → ℕ → ℕ
  m ∸ zero = m
  zero ∸ suc n = zero
  suc m ∸ suc n = m ∸ n

mutual
  subP : {n : ℕ} → Poly n → Poly n → Poly n
  subP (K a) (K b) = K (a ∸ b)
  subP (H xs) (H ys) = H (subL xs ys)

  subL : {n : ℕ} → List (Poly n) → List (Poly n) → List (Poly n)
  subL [] ys = []
  subL (x ∷ xs) [] = x ∷ xs
  subL (x ∷ xs) (y ∷ ys) = subP x y ∷' subL xs ys

-- The difference is a polynomial d with e₁ + d having e₂'s normal form; then e₁ ≤ e₂.
solve≤ : {n : ℕ} (e₁ e₂ : Expr n) → addP (norm e₁) (subP (norm e₂) (norm e₁)) ≡ norm e₂ → (ρ : Env n) →
         ⟦ e₁ ⟧ ρ ≤ ⟦ e₂ ⟧ ρ
solve≤ e₁ e₂ eq ρ =
  subst (λ t → ⟦ e₁ ⟧ ρ ≤ t)
        (trans (cong (_+ ⟦ d ⟧P ρ) (sym (sound e₁ ρ)))
        (trans (sym (addP-sound (norm e₁) d ρ)) (trans (cong (λ p → ⟦ p ⟧P ρ) eq) (sound e₂ ρ))))
        (≤-+-r (⟦ e₁ ⟧ ρ) (⟦ d ⟧P ρ))
  where
  d = subP (norm e₂) (norm e₁)
