-- ZTL.JunctionWitness — plugging quantum into quantum: the cover law falls at the seam. Over the integers, on
-- unnormalised vectors: the singlet |ud⟩ − |du⟩ lies in the span of the two product atoms (the pair proposition
-- "spins are opposite" is true), yet in NEITHER atom and in NO local plane of either factor. LEM as a lattice
-- identity stays (QuantumWitness.lem-holds); what falls is the COVER face of "or" — a true OR has a true disjunct —
-- in correlation form: entanglement as a lattice fact. Twin of ../ZTL/lean/JunctionWitness.lean. Lean indexes by Nat
-- to keep Fin's bound-proofs out; so do we.
module ZTL.JunctionWitness where

open import Prelude.Base
open import Prelude.Nat using (*-zero)
open import Prelude.Int

Vec : Set
Vec = ℕ → ℤ

vec : ℤ → ℤ → ℤ → ℤ → Vec
vec a b c d zero = a
vec a b c d (suc zero) = b
vec a b c d (suc (suc zero)) = c
vec a b c d (suc (suc (suc zero))) = d
vec a b c d (suc (suc (suc (suc n)))) = pos zero

-- ψ lies on the ray of u (an atom holds the state).
InRay : Vec → Vec → Set
InRay u ψ = Σ ℤ (λ a → (i : ℕ) → ψ i ≡ a *ℤ u i)

-- ψ lies in the span of u and v (a two-dimensional proposition holds).
InSpan2 : Vec → Vec → Vec → Set
InSpan2 u v ψ = Σ ℤ (λ a → Σ ℤ (λ b → (i : ℕ) → ψ i ≡ a *ℤ u i +ℤ b *ℤ v i))

-- Basis |00⟩,|01⟩,|10⟩,|11⟩ (first slot = particle 1; 0 = up).
e00 e01 e10 e11 : Vec
e00 = vec (pos 1) (pos 0) (pos 0) (pos 0)
e01 = vec (pos 0) (pos 1) (pos 0) (pos 0)     -- |ud⟩
e10 = vec (pos 0) (pos 0) (pos 1) (pos 0)     -- |du⟩
e11 = vec (pos 0) (pos 0) (pos 0) (pos 1)

-- The singlet ray (unnormalised): |ud⟩ − |du⟩.
singlet : Vec
singlet = vec (pos 0) (pos 1) (negsuc 0) (pos 0)

------------------------------------------------------------------------
-- The junction theorem, piece by piece

private
  pair-at : (i : ℕ) → singlet i ≡ pos 1 *ℤ e01 i +ℤ negsuc 0 *ℤ e10 i
  pair-at zero = refl
  pair-at (suc zero) = refl
  pair-at (suc (suc zero)) = refl
  pair-at (suc (suc (suc zero))) = refl
  pair-at (suc (suc (suc (suc n)))) = refl

-- The pair proposition holds: the singlet = 1·|ud⟩ + (−1)·|du⟩.
pair-true : InSpan2 e01 e10 singlet
pair-true = pos 1 , (negsuc 0 , pair-at)

mul-zero : (a : ℤ) → a *ℤ pos zero ≡ pos zero
mul-zero (pos m) = cong pos (*-zero m)
mul-zero (negsuc m) = cong (λ k → -ℤ pos k) (*-zero m)

add-mz : (a b : ℤ) → a *ℤ pos zero +ℤ b *ℤ pos zero ≡ pos zero
add-mz a b = cong₂ _+ℤ_ (mul-zero a) (mul-zero b)

-- …yet the singlet is in NEITHER product atom…
disjunct-ud-fails : ¬ InRay e01 singlet
disjunct-ud-fails (a , h) with trans (h 2) (mul-zero a)
... | ()

disjunct-du-fails : ¬ InRay e10 singlet
disjunct-du-fails (a , h) with trans (h 1) (mul-zero a)
... | ()

-- …and in NO local plane of particle 1 (spin1 = up: span |00⟩,|01⟩; down: span |10⟩,|11⟩)…
spin1-up-fails : ¬ InSpan2 e00 e01 singlet
spin1-up-fails (a , (b , h)) with trans (h 2) (add-mz a b)
... | ()

spin1-down-fails : ¬ InSpan2 e10 e11 singlet
spin1-down-fails (a , (b , h)) with trans (h 1) (add-mz a b)
... | ()

-- …nor of particle 2 (spin2 = up: span |00⟩,|10⟩; down: span |01⟩,|11⟩).
spin2-up-fails : ¬ InSpan2 e00 e10 singlet
spin2-up-fails (a , (b , h)) with trans (h 1) (add-mz a b)
... | ()

spin2-down-fails : ¬ InSpan2 e01 e11 singlet
spin2-down-fails (a , (b , h)) with trans (h 2) (add-mz a b)
... | ()

-- The junction theorem: true at the seam, in no atom and no local plane of either factor.
junction : InSpan2 e01 e10 singlet
         × ¬ InRay e01 singlet × ¬ InRay e10 singlet
         × ¬ InSpan2 e00 e01 singlet × ¬ InSpan2 e10 e11 singlet
         × ¬ InSpan2 e00 e10 singlet × ¬ InSpan2 e01 e11 singlet
junction = pair-true , (disjunct-ud-fails , (disjunct-du-fails ,
           (spin1-up-fails , (spin1-down-fails , (spin2-up-fails , spin2-down-fails)))))
