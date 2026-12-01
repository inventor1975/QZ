-- ZTL.Replace — where ZTL keeps propext, and where it refuses it. Twin of ../ZTL/lean/ZReplace.lean (2026-11-25).
--   replace-compound   compound formulas true exactly together are interchangeable in every context;
--   replace-atom-fails a bare atom and a compound formula equivalent to it are told apart by ¬ (all-Z valuation);
--   replace-iff        interchangeable in every context ⇔ both compound, or one formula.
-- ZTL refuses propext only between an INPUT (a bare atom, possibly Z) and a JUDGMENT.
module ZTL.Replace where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

-- A compound formula: anything but a bare atom (every constructor listed).
Compound : Fm → Set
Compound (atom n) = ⊥
Compound (neg φ) = ⊤
Compound (conj φ ψ) = ⊤
Compound (disj φ ψ) = ⊤
Compound (imp φ ψ) = ⊤
Compound (xor φ ψ) = ⊤
Compound (xnor φ ψ) = ⊤
Compound top = ⊤
Compound bot = ⊤

-- Two formulas true exactly together under every valuation.
Equiv : Fm → Fm → Set
Equiv φ ψ = (v : ℕ → V) → (evalF v φ ≡ T) ↔ (evalF v ψ ≡ T)

compound-ne-Z : (v : ℕ → V) {φ : Fm} → Compound φ → ¬ (evalF v φ ≡ Z)
compound-ne-Z v {φ} hφ hz with evalF-classical v φ
... | inl (n , refl) = hφ
... | inr (inl e) = diff T Z refl (trans (sym e) hz)
... | inr (inr e) = diff F Z refl (trans (sym e) hz)

-- Two verdicts true exactly together are the same verdict.
verdict-eq : (a b : V) → ¬ (a ≡ Z) → ¬ (b ≡ Z) → (a ≡ T) ↔ (b ≡ T) → a ≡ b
verdict-eq T T ha hb i = refl
verdict-eq T F ha hb i = sym (to i refl)
verdict-eq T Z ha hb i = ⊥-elim (hb refl)
verdict-eq F T ha hb i = from i refl
verdict-eq F F ha hb i = refl
verdict-eq F Z ha hb i = ⊥-elim (hb refl)
verdict-eq Z b ha hb i = ⊥-elim (ha refl)

-- Choose by a decision.
pick : {P : Set} → Dec P → Fm → Fm → Fm
pick (yes _) a b = a
pick (no _) a b = b

-- Put φ at the hole k of a context χ.
plug : ℕ → Fm → Fm → Fm
plug k φ χ = substF (λ n → pick (n ≟ℕ k) φ (atom n)) χ

hole-eq : (v : ℕ → V) {φ ψ : Fm} → Compound φ → Compound ψ → Equiv φ ψ → (k n : ℕ) →
          evalF v (pick (n ≟ℕ k) φ (atom n)) ≡ evalF v (pick (n ≟ℕ k) ψ (atom n))
hole-eq v {φ} {ψ} hφ hψ heq k n with n ≟ℕ k
... | yes _ = verdict-eq _ _ (compound-ne-Z v hφ) (compound-ne-Z v hψ) (heq v)
... | no _ = refl

-- Between judgments propext holds.
replace-compound : {φ ψ : Fm} → Compound φ → Compound ψ → Equiv φ ψ → (k : ℕ) (χ : Fm) (v : ℕ → V) →
                   evalF v (plug k φ χ) ≡ evalF v (plug k ψ χ)
replace-compound {φ} {ψ} hφ hψ heq k χ v =
  trans (evalF-subst _ v χ)
    (trans (evalF-congr (hole-eq v hφ hψ heq k) χ) (sym (evalF-subst _ v χ)))

allZ : ℕ → V
allZ _ = Z

-- A bare atom and any compound formula equivalent to it are told apart by ¬.
replace-atom-fails : {ψ : Fm} → Compound ψ → (n : ℕ) → Equiv (atom n) ψ →
                     ¬ (evalF allZ (neg (atom n)) ≡ evalF allZ (neg ψ))
replace-atom-fails {ψ} hψ n heq e with evalF-classical allZ ψ
... | inl (m , refl) = hψ
... | inr (inl eT) = diff Z T refl (from (heq allZ) eT)
... | inr (inr eF) = diff F T refl (trans e (cong znot eF))

-- The textbook instance: p and p ∧ p are equivalent, and ¬ separates them.
p-and-p : Equiv (atom 0) (conj (atom 0) (atom 0)) × ¬ (evalF allZ (neg (atom 0)) ≡ evalF allZ (neg (conj (atom 0) (atom 0))))
p-and-p = heq , replace-atom-fails {conj (atom 0) (atom 0)} tt 0 heq
  where
  pp : (x : V) → (x ≡ T) ↔ (zand x x ≡ T)
  pp T = mk↔ (λ _ → refl) (λ _ → refl)
  pp F = mk↔ (λ ()) (λ ())
  pp Z = mk↔ (λ ()) (λ ())
  heq : Equiv (atom 0) (conj (atom 0) (atom 0))
  heq v = pp (v 0)

atom-compound-not-interchangeable : {ψ : Fm} → Compound ψ → (n : ℕ) → Equiv (atom n) ψ →
  Σ ℕ (λ k → Σ Fm (λ χ → Σ (ℕ → V) (λ v → ¬ (evalF v (plug k (atom n) χ) ≡ evalF v (plug k ψ χ)))))
atom-compound-not-interchangeable {ψ} hψ n heq = 0 , neg (atom 0) , allZ , replace-atom-fails hψ n heq

atom-or-compound : (φ : Fm) → Σ ℕ (λ n → φ ≡ atom n) ⊎ Compound φ
atom-or-compound (atom n) = inl (n , refl)
atom-or-compound (neg φ) = inr tt
atom-or-compound (conj φ ψ) = inr tt
atom-or-compound (disj φ ψ) = inr tt
atom-or-compound (imp φ ψ) = inr tt
atom-or-compound (xor φ ψ) = inr tt
atom-or-compound (xnor φ ψ) = inr tt
atom-or-compound top = inr tt
atom-or-compound bot = inr tt

-- The valuation "n true, all else false".
only : ℕ → ℕ → V
only n i = evalF (λ _ → T) (pick (i ≟ℕ n) top bot)

only-self : (n : ℕ) → only n n ≡ T
only-self n with n ≟ℕ n
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

only-other : (n m : ℕ) → ¬ (m ≡ n) → only n m ≡ F
only-other n m ne with m ≟ℕ n
... | yes e = ⊥-elim (ne e)
... | no _ = refl

-- Two equivalent atoms are one atom.
atoms-equiv-same : {n m : ℕ} → Equiv (atom n) (atom m) → n ≡ m
atoms-equiv-same {n} {m} heq with m ≟ℕ n
... | yes e = sym e
... | no ne = ⊥-elim (diff F T refl (trans (sym (only-other n m ne)) (to (heq (only n)) (only-self n))))

-- The complete answer.
replace-iff : {φ ψ : Fm} → Equiv φ ψ →
  ((k : ℕ) (χ : Fm) (v : ℕ → V) → evalF v (plug k φ χ) ≡ evalF v (plug k ψ χ)) ↔ ((Compound φ × Compound ψ) ⊎ φ ≡ ψ)
replace-iff {φ} {ψ} heq = mk↔ fwd bwd
  where
  sym-equiv : Equiv ψ φ
  sym-equiv v = mk↔ (from (heq v)) (to (heq v))
  fwd : ((k : ℕ) (χ : Fm) (v : ℕ → V) → evalF v (plug k φ χ) ≡ evalF v (plug k ψ χ)) → (Compound φ × Compound ψ) ⊎ φ ≡ ψ
  fwd hall with atom-or-compound φ | atom-or-compound ψ
  ... | inl (n , refl) | inl (m , refl) = inr (cong atom (atoms-equiv-same heq))
  ... | inl (n , refl) | inr hψ = ⊥-elim (replace-atom-fails hψ n heq (hall 0 (neg (atom 0)) allZ))
  ... | inr hφ | inl (m , refl) = ⊥-elim (replace-atom-fails hφ m sym-equiv (sym (hall 0 (neg (atom 0)) allZ)))
  ... | inr hφ | inr hψ = inl (hφ , hψ)
  bwd : (Compound φ × Compound ψ) ⊎ φ ≡ ψ → (k : ℕ) (χ : Fm) (v : ℕ → V) → evalF v (plug k φ χ) ≡ evalF v (plug k ψ χ)
  bwd (inl (hφ , hψ)) k χ v = replace-compound hφ hψ heq k χ v
  bwd (inr refl) k χ v = refl
