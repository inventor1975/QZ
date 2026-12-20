-- Q.QZCarousel — the quantum truth-carousel. Twin of ../ZTL/lean/QZCarousel.lean (2026-12-14). The carousel
-- A := B, B := ¬A on signs is the quarter turn R (a, b) = (b, −a): on classical bits period 4 and no fixed point;
-- R² = −1, R⁴ = 1; no real state rests even up to a factor; (1, i) rests with the phase i and (1, −i) with −i; the
-- phase i returns after exactly 4 steps; the states |v⟩⟨v| are fixed (the phase cancels), a real state moves.
-- The liar rests on a real superposition with a sign (period 2), the carousel needs complex amplitudes and the
-- phase i (period 4). A hint, not a claim that sentences are qubits.
module Q.QZCarousel where

open import Prelude.Base
open import Prelude.Int

-- On classical bits

stepB : Bool × Bool → Bool × Bool
stepB (a , b) = b , not a

carousel-bits-period : (a b : Bool) → stepB (stepB (stepB (stepB (a , b)))) ≡ (a , b)
carousel-bits-period true true = refl
carousel-bits-period true false = refl
carousel-bits-period false true = refl
carousel-bits-period false false = refl

carousel-bits-restless : (a b : Bool) → ¬ (stepB (a , b) ≡ (a , b)) × ¬ (stepB (stepB (a , b)) ≡ (a , b))
carousel-bits-restless true true = (λ ()) , (λ ())
carousel-bits-restless true false = (λ ()) , (λ ())
carousel-bits-restless false true = (λ ()) , (λ ())
carousel-bits-restless false false = (λ ()) , (λ ())

-- Gaussian integers

G : Set
G = ℤ × ℤ

gmul : G → G → G
gmul (x , y) (u , w) = (x *ℤ u) -ℤ (y *ℤ w) , (x *ℤ w) +ℤ (y *ℤ u)

gneg gconj : G → G
gneg (x , y) = -ℤ x , -ℤ y
gconj (x , y) = x , -ℤ y

g1 g0 gi gmi : G
g1 = pos 1 , pos 0
g0 = pos 0 , pos 0
gi = pos 0 , pos 1
gmi = pos 0 , negsuc 0

CVec : Set
CVec = G × G

R : CVec → CVec
R (a , b) = b , gneg a

csc : G → CVec → CVec
csc c (a , b) = gmul c a , gmul c b

r-twice : (R (R (g1 , g0)) ≡ (gneg g1 , gneg g0)) × (R (R (g0 , g1)) ≡ (gneg g0 , gneg g1))
r-twice = refl , refl

r-four : (v : CVec) → R (R (R (R v))) ≡ (gneg (gneg (fst v)) , gneg (gneg (snd v)))
r-four (a , b) = refl

mul-zero : (c : ℤ) → c *ℤ pos 0 ≡ pos 0
mul-zero (pos zero) = refl
mul-zero (pos (suc n)) = mul-zero (pos n)
mul-zero (negsuc zero) = refl
mul-zero (negsuc (suc n)) = mul-zero (negsuc n)

m1≢z : ¬ (negsuc 0 ≡ pos 0 -ℤ pos 0)
m1≢z ()

real-restless : (c : ℤ) → ¬ (R ((pos 1 , pos 0) , (pos 0 , pos 0)) ≡ csc (c , pos 0) ((pos 1 , pos 0) , (pos 0 , pos 0)))
real-restless c h = m1≢z (trans (cong (λ v → fst (snd v)) h) (cong (λ z → z -ℤ (pos 0 *ℤ pos 0)) (mul-zero c)))

vi vmi : CVec
vi = g1 , gi
vmi = g1 , gmi

r-vi : R vi ≡ csc gi vi
r-vi = refl
r-vmi : R vmi ≡ csc gmi vmi
r-vmi = refl

gpow : ℕ → G → G
gpow zero _ = g1
gpow (suc k) z = gmul z (gpow k z)

i-period4 : (gpow 4 gi ≡ g1) × (¬ (gpow 1 gi ≡ g1) × (¬ (gpow 2 gi ≡ g1) × ¬ (gpow 3 gi ≡ g1)))
i-period4 = refl , (λ ()) , (λ ()) , (λ ())

comp : CVec → Bool → G
comp (a , b) false = a
comp (a , b) true = b

rho : CVec → Bool → Bool → G
rho v j k = gmul (comp v j) (gconj (comp v k))

vi-state-fixed : (j k : Bool) → rho (R vi) j k ≡ rho vi j k
vi-state-fixed true true = refl
vi-state-fixed true false = refl
vi-state-fixed false true = refl
vi-state-fixed false false = refl

vmi-state-fixed : (j k : Bool) → rho (R vmi) j k ≡ rho vmi j k
vmi-state-fixed true true = refl
vmi-state-fixed true false = refl
vmi-state-fixed false true = refl
vmi-state-fixed false false = refl

real-state-moves : ¬ (rho (R (g1 , g0)) false false ≡ rho (g1 , g0) false false)
real-state-moves ()
