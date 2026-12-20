-- Q.QZLiar — the quantum liar. Twin of ../ZTL/lean/QZLiar.lean (2026-12-14). The quantum NOT X = [[0,1],[1,0]]
-- swaps the classical states |0⟩, |1⟩ (the liar's step; no classical state rests, not even up to a factor); X twice
-- is nothing; the superposition |+⟩ = |0⟩ + |1⟩ rests; |−⟩ = |0⟩ − |1⟩ rests as a state with its sign flipped, and
-- the sign returns after two steps (period 2 in the phase); as matrices |−⟩⟨−|, |+⟩⟨+| and the even mixture are fixed,
-- |0⟩⟨0| moves. A hint, not a claim that the liar IS a qubit. Integer amplitudes (no 1/√2: it changes nothing here).
module Q.QZLiar where

open import Prelude.Base
open import Prelude.Int

Vec : Set
Vec = ℤ × ℤ

X : Vec → Vec
X (a , b) = b , a

sc : ℤ → Vec → Vec
sc c (a , b) = c *ℤ a , c *ℤ b

e0 e1 plus minus : Vec
e0 = pos 1 , pos 0
e1 = pos 0 , pos 1
plus = pos 1 , pos 1
minus = pos 1 , negsuc 0

m1 : ℤ
m1 = negsuc 0

x-e0 : X e0 ≡ e1
x-e0 = refl
x-e1 : X e1 ≡ e0
x-e1 = refl

mul-zero : (c : ℤ) → c *ℤ pos 0 ≡ pos 0
mul-zero (pos zero) = refl
mul-zero (pos (suc n)) = mul-zero (pos n)
mul-zero (negsuc zero) = refl
mul-zero (negsuc (suc n)) = mul-zero (negsuc n)

one≢zero : ¬ (pos 1 ≡ pos 0)
one≢zero ()

classical-restless : ((c : ℤ) → ¬ (X e0 ≡ sc c e0)) × ((c : ℤ) → ¬ (X e1 ≡ sc c e1))
classical-restless = (λ c h → one≢zero (trans (cong snd h) (mul-zero c)))
                   , (λ c h → one≢zero (trans (cong fst h) (mul-zero c)))

x-twice : (v : Vec) → X (X v) ≡ v
x-twice (a , b) = refl

x-plus : X plus ≡ plus
x-plus = refl

x-minus : X minus ≡ sc m1 minus
x-minus = refl

minus-phase-period : (sc m1 (sc m1 minus) ≡ minus) × ¬ (sc m1 minus ≡ minus)
minus-phase-period = refl , (λ ())

comp : Vec → Bool → ℤ
comp (a , b) false = a
comp (a , b) true = b

rho : Vec → Bool → Bool → ℤ
rho v i j = comp v i *ℤ comp v j

minus-state-fixed : (i j : Bool) → rho minus (not i) (not j) ≡ rho minus i j
minus-state-fixed true true = refl
minus-state-fixed true false = refl
minus-state-fixed false true = refl
minus-state-fixed false false = refl

plus-state-fixed : (i j : Bool) → rho plus (not i) (not j) ≡ rho plus i j
plus-state-fixed true true = refl
plus-state-fixed true false = refl
plus-state-fixed false true = refl
plus-state-fixed false false = refl

mixed : Bool → Bool → ℤ
mixed true true = pos 1
mixed false false = pos 1
mixed true false = pos 0
mixed false true = pos 0

mixed-fixed : (i j : Bool) → mixed (not i) (not j) ≡ mixed i j
mixed-fixed true true = refl
mixed-fixed true false = refl
mixed-fixed false true = refl
mixed-fixed false false = refl

classical-state-moves : ¬ (rho e0 (not false) (not false) ≡ rho e0 false false)
classical-state-moves ()
