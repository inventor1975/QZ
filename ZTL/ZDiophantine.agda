-- ZTL.ZDiophantine — "has a root" and "has no root" are earned on different grounds. A polynomial equation over ℕ:
-- "it HAS a root" is earned by one finite witness, checked by substitution (pell61-witness: x² − 61·y² = 1 at
-- x = 1 766 319 049, y = 226 153 980); "it has NO root" is never earned by a search — only by a PROOF (no-root-three:
-- x·x ≠ 3·y + 2, by the residues of squares modulo 3). MRDP (a polynomial whose rootlessness is a theory's
-- consistency) is not formalised, as in Lean. Twin of ../ZTL/lean/ZDiophantine.lean.
-- How the twin differs: the witness is computed by Agda's builtin Nat arithmetic (bignum, as Lean's kernel uses GMP),
-- and +-agree / *-agree carry it to our own + and ×. The residue proof goes through a homomorphism ℕ → ℤ/3
-- (res-+ , res-*), not through Lean's split3 / sq_form algebra.
module ZTL.ZDiophantine where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_)
open import Agda.Builtin.Nat using () renaming (_+_ to _+ᵇ_; _*_ to _*ᵇ_)

------------------------------------------------------------------------
-- A witness

+-agree : (m n : ℕ) → m + n ≡ m +ᵇ n
+-agree zero n = refl
+-agree (suc m) n = cong suc (+-agree m n)

*-agree : (m n : ℕ) → m * n ≡ m *ᵇ n
*-agree zero n = refl
*-agree (suc m) n = trans (+-agree n (m * n)) (cong (n +ᵇ_) (*-agree m n))

-- The transfer is stated over variables, so that no term of our unary arithmetic is ever normalised; only the
-- builtin side is computed, at the literals.
pell-transfer : (a b : ℕ) → a *ᵇ a ≡ 61 *ᵇ b *ᵇ b +ᵇ 1 → a * a ≡ 61 * b * b + 1
pell-transfer a b e = trans (*-agree a a) (trans e (sym rhs))
  where
  rhs : 61 * b * b + 1 ≡ 61 *ᵇ b *ᵇ b +ᵇ 1
  rhs = trans (+-agree (61 * b * b) 1)
              (cong (_+ᵇ 1) (trans (*-agree (61 * b) b) (cong (_*ᵇ b) (*-agree 61 b))))

-- Pell's equation x² − 61y² = 1 has a root; the smallest has ten digits.
pell61-witness : 1766319049 * 1766319049 ≡ 61 * 226153980 * 226153980 + 1
pell61-witness = pell-transfer 1766319049 226153980 refl

------------------------------------------------------------------------
-- A proof of "no root": the residues modulo 3

-- The residue modulo 3, by recursion (as in Lean: no `%`).
r3 : ℕ → ℕ
r3 zero = 0
r3 (suc zero) = 1
r3 (suc (suc zero)) = 2
r3 (suc (suc (suc n))) = r3 n

data Z3 : Set where
  r0 r1 r2 : Z3

nxt : Z3 → Z3
nxt r0 = r1
nxt r1 = r2
nxt r2 = r0

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ _⊗_ : Z3 → Z3 → Z3
r0 ⊕ v = v
r1 ⊕ v = nxt v
r2 ⊕ v = nxt (nxt v)
r0 ⊗ v = r0
r1 ⊗ v = v
r2 ⊗ v = v ⊕ v

toN : Z3 → ℕ
toN r0 = 0
toN r1 = 1
toN r2 = 2

res : ℕ → Z3
res zero = r0
res (suc n) = nxt (res n)

nxt3 : (u : Z3) → nxt (nxt (nxt u)) ≡ u
nxt3 r0 = refl
nxt3 r1 = refl
nxt3 r2 = refl

r3-res : (n : ℕ) → r3 n ≡ toN (res n)
r3-res zero = refl
r3-res (suc zero) = refl
r3-res (suc (suc zero)) = refl
r3-res (suc (suc (suc n))) = trans (r3-res n) (cong toN (sym (nxt3 (res n))))

nxt-⊕ : (u v : Z3) → nxt (u ⊕ v) ≡ nxt u ⊕ v
nxt-⊕ r0 v = refl
nxt-⊕ r1 v = refl
nxt-⊕ r2 v = nxt3 v

nxt-⊗ : (u v : Z3) → v ⊕ u ⊗ v ≡ nxt u ⊗ v
nxt-⊗ r0 r0 = refl
nxt-⊗ r0 r1 = refl
nxt-⊗ r0 r2 = refl
nxt-⊗ r1 r0 = refl
nxt-⊗ r1 r1 = refl
nxt-⊗ r1 r2 = refl
nxt-⊗ r2 r0 = refl
nxt-⊗ r2 r1 = refl
nxt-⊗ r2 r2 = refl

⊕-r0 : (u : Z3) → u ⊕ r0 ≡ u
⊕-r0 r0 = refl
⊕-r0 r1 = refl
⊕-r0 r2 = refl

-- The residue is a homomorphism for + and ×.
res-+ : (a b : ℕ) → res (a + b) ≡ res a ⊕ res b
res-+ zero b = refl
res-+ (suc a) b = trans (cong nxt (res-+ a b)) (nxt-⊕ (res a) (res b))

res-* : (a b : ℕ) → res (a * b) ≡ res a ⊗ res b
res-* zero b = refl
res-* (suc a) b = trans (res-+ b (a * b)) (trans (cong (res b ⊕_) (res-* a b)) (nxt-⊗ (res a) (res b)))

-- Adding a multiple of 3 does not change the residue.
r3-add : (a k : ℕ) → r3 (a + 3 * k) ≡ r3 a
r3-add a k = trans (r3-res (a + 3 * k))
  (trans (cong toN (trans (res-+ a (3 * k)) (cong (res a ⊕_) (res-* 3 k))))
         (trans (cong toN (⊕-r0 (res a))) (sym (r3-res a))))

private
  sq3 : (u : Z3) → (toN (u ⊗ u) ≡ 0) ⊎ (toN (u ⊗ u) ≡ 1)
  sq3 r0 = inl refl
  sq3 r1 = inr refl
  sq3 r2 = inr refl

  sq-not-2 : (u : Z3) → ¬ (u ⊗ u ≡ r2)
  sq-not-2 r0 ()
  sq-not-2 r1 ()
  sq-not-2 r2 ()

-- A square's residue is 0 or 1.
r3-sq : (x : ℕ) → (r3 (x * x) ≡ 0) ⊎ (r3 (x * x) ≡ 1)
r3-sq x with sq3 (res x)
... | inl e = inl (trans (r3-res (x * x)) (trans (cong toN (res-* x x)) e))
... | inr e = inr (trans (r3-res (x * x)) (trans (cong toN (res-* x x)) e))

res-target : (y : ℕ) → res (3 * y + 2) ≡ r2
res-target y = trans (res-+ (3 * y) 2) (cong (_⊕ r2) (res-* 3 y))

r3-target : (y : ℕ) → r3 (3 * y + 2) ≡ 2
r3-target y = trans (r3-res (3 * y + 2)) (cong toN (res-target y))

-- "x·x = 3·y + 2 has no root" — earned by a proof, which no search could give.
no-root-three : (x y : ℕ) → ¬ (x * x ≡ 3 * y + 2)
no-root-three x y h = sq-not-2 (res x) (trans (sym (res-* x x)) (trans (cong res h) (res-target y)))
