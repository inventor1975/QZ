-- VR.Numbers.Sperner3 — Sperner's lemma on the CUBE grid by parity, the tetrahedron FOUND by a search
-- (2026-12-19, Brouwer on the cube, stage S1 of ZTL addendum 52, 3e411c9). Twin of
-- ../VR/VRCycle/VR/Numbers/Sperner3.lean.
--   the xor of a tetrahedron's four door faces (labelled exactly 0,1,2) is "fully labelled"        (tetra-parity)
--   per cube the six inner faces cancel in a cycle; the cube = xor of its six squares              (Grid3.cube-eq)
--   over the grid the squares telescope in x, y, z (xor-Fubini)                                    (Grid3.total3)
--   with the boundary conditions only the bottom is left, and it IS the square grid of Sperner     (Grid3.odd-full3)
--   find3I, find3J, find3K give a cube with a fully labelled Kuhn tetrahedron                        (Grid3.sperner3)
-- The 12-variable regrouping of the cube is not a 4096-case table here: swap4 + three3 + hex (64 cases each).
-- Booleans only; every table written out. --safe --without-K, no postulates.
module VR.Numbers.Sperner3 where

open import Prelude.Base
open import Prelude.Nat
open import VR.Numbers.Sperner

data L4 : Set where
  a0 a1 a2 a3 : L4

ba : Bool → Bool → Bool
ba true b = b
ba false b = false

bo : Bool → Bool → Bool
bo true b = true
bo false b = b

cv : L4 → Lab
cv a0 = l0
cv a1 = l1
cv a2 = l2
cv a3 = l2

n3 : L4 → Bool
n3 a0 = true
n3 a1 = true
n3 a2 = true
n3 a3 = false

-- A door face: labelled exactly 0, 1, 2.
f3 : L4 → L4 → L4 → Bool
f3 x y z = ba (ba (n3 x) (n3 y)) (ba (n3 z) (full (cv x) (cv y) (cv z)))

eq4 : L4 → L4 → Bool
eq4 a0 a0 = true
eq4 a0 a1 = false
eq4 a0 a2 = false
eq4 a0 a3 = false
eq4 a1 a0 = false
eq4 a1 a1 = true
eq4 a1 a2 = false
eq4 a1 a3 = false
eq4 a2 a0 = false
eq4 a2 a1 = false
eq4 a2 a2 = true
eq4 a2 a3 = false
eq4 a3 a0 = false
eq4 a3 a1 = false
eq4 a3 a2 = false
eq4 a3 a3 = true

occ : L4 → L4 → L4 → L4 → L4 → Bool
occ t a b c d = bo (bo (eq4 t a) (eq4 t b)) (bo (eq4 t c) (eq4 t d))

-- A fully labelled tetrahedron: labels 0, 1, 2, 3.
full4 : L4 → L4 → L4 → L4 → Bool
full4 a b c d = ba (ba (occ a0 a b c d) (occ a1 a b c d)) (ba (occ a2 a b c d) (occ a3 a b c d))

tetra-parity : (a b c d : L4) → full4 a b c d ≡ bx (bx (bx (f3 a b c) (f3 a b d)) (f3 a c d)) (f3 b c d)
tetra-parity a0 a0 a0 a0 = refl
tetra-parity a0 a0 a0 a1 = refl
tetra-parity a0 a0 a0 a2 = refl
tetra-parity a0 a0 a0 a3 = refl
tetra-parity a0 a0 a1 a0 = refl
tetra-parity a0 a0 a1 a1 = refl
tetra-parity a0 a0 a1 a2 = refl
tetra-parity a0 a0 a1 a3 = refl
tetra-parity a0 a0 a2 a0 = refl
tetra-parity a0 a0 a2 a1 = refl
tetra-parity a0 a0 a2 a2 = refl
tetra-parity a0 a0 a2 a3 = refl
tetra-parity a0 a0 a3 a0 = refl
tetra-parity a0 a0 a3 a1 = refl
tetra-parity a0 a0 a3 a2 = refl
tetra-parity a0 a0 a3 a3 = refl
tetra-parity a0 a1 a0 a0 = refl
tetra-parity a0 a1 a0 a1 = refl
tetra-parity a0 a1 a0 a2 = refl
tetra-parity a0 a1 a0 a3 = refl
tetra-parity a0 a1 a1 a0 = refl
tetra-parity a0 a1 a1 a1 = refl
tetra-parity a0 a1 a1 a2 = refl
tetra-parity a0 a1 a1 a3 = refl
tetra-parity a0 a1 a2 a0 = refl
tetra-parity a0 a1 a2 a1 = refl
tetra-parity a0 a1 a2 a2 = refl
tetra-parity a0 a1 a2 a3 = refl
tetra-parity a0 a1 a3 a0 = refl
tetra-parity a0 a1 a3 a1 = refl
tetra-parity a0 a1 a3 a2 = refl
tetra-parity a0 a1 a3 a3 = refl
tetra-parity a0 a2 a0 a0 = refl
tetra-parity a0 a2 a0 a1 = refl
tetra-parity a0 a2 a0 a2 = refl
tetra-parity a0 a2 a0 a3 = refl
tetra-parity a0 a2 a1 a0 = refl
tetra-parity a0 a2 a1 a1 = refl
tetra-parity a0 a2 a1 a2 = refl
tetra-parity a0 a2 a1 a3 = refl
tetra-parity a0 a2 a2 a0 = refl
tetra-parity a0 a2 a2 a1 = refl
tetra-parity a0 a2 a2 a2 = refl
tetra-parity a0 a2 a2 a3 = refl
tetra-parity a0 a2 a3 a0 = refl
tetra-parity a0 a2 a3 a1 = refl
tetra-parity a0 a2 a3 a2 = refl
tetra-parity a0 a2 a3 a3 = refl
tetra-parity a0 a3 a0 a0 = refl
tetra-parity a0 a3 a0 a1 = refl
tetra-parity a0 a3 a0 a2 = refl
tetra-parity a0 a3 a0 a3 = refl
tetra-parity a0 a3 a1 a0 = refl
tetra-parity a0 a3 a1 a1 = refl
tetra-parity a0 a3 a1 a2 = refl
tetra-parity a0 a3 a1 a3 = refl
tetra-parity a0 a3 a2 a0 = refl
tetra-parity a0 a3 a2 a1 = refl
tetra-parity a0 a3 a2 a2 = refl
tetra-parity a0 a3 a2 a3 = refl
tetra-parity a0 a3 a3 a0 = refl
tetra-parity a0 a3 a3 a1 = refl
tetra-parity a0 a3 a3 a2 = refl
tetra-parity a0 a3 a3 a3 = refl
tetra-parity a1 a0 a0 a0 = refl
tetra-parity a1 a0 a0 a1 = refl
tetra-parity a1 a0 a0 a2 = refl
tetra-parity a1 a0 a0 a3 = refl
tetra-parity a1 a0 a1 a0 = refl
tetra-parity a1 a0 a1 a1 = refl
tetra-parity a1 a0 a1 a2 = refl
tetra-parity a1 a0 a1 a3 = refl
tetra-parity a1 a0 a2 a0 = refl
tetra-parity a1 a0 a2 a1 = refl
tetra-parity a1 a0 a2 a2 = refl
tetra-parity a1 a0 a2 a3 = refl
tetra-parity a1 a0 a3 a0 = refl
tetra-parity a1 a0 a3 a1 = refl
tetra-parity a1 a0 a3 a2 = refl
tetra-parity a1 a0 a3 a3 = refl
tetra-parity a1 a1 a0 a0 = refl
tetra-parity a1 a1 a0 a1 = refl
tetra-parity a1 a1 a0 a2 = refl
tetra-parity a1 a1 a0 a3 = refl
tetra-parity a1 a1 a1 a0 = refl
tetra-parity a1 a1 a1 a1 = refl
tetra-parity a1 a1 a1 a2 = refl
tetra-parity a1 a1 a1 a3 = refl
tetra-parity a1 a1 a2 a0 = refl
tetra-parity a1 a1 a2 a1 = refl
tetra-parity a1 a1 a2 a2 = refl
tetra-parity a1 a1 a2 a3 = refl
tetra-parity a1 a1 a3 a0 = refl
tetra-parity a1 a1 a3 a1 = refl
tetra-parity a1 a1 a3 a2 = refl
tetra-parity a1 a1 a3 a3 = refl
tetra-parity a1 a2 a0 a0 = refl
tetra-parity a1 a2 a0 a1 = refl
tetra-parity a1 a2 a0 a2 = refl
tetra-parity a1 a2 a0 a3 = refl
tetra-parity a1 a2 a1 a0 = refl
tetra-parity a1 a2 a1 a1 = refl
tetra-parity a1 a2 a1 a2 = refl
tetra-parity a1 a2 a1 a3 = refl
tetra-parity a1 a2 a2 a0 = refl
tetra-parity a1 a2 a2 a1 = refl
tetra-parity a1 a2 a2 a2 = refl
tetra-parity a1 a2 a2 a3 = refl
tetra-parity a1 a2 a3 a0 = refl
tetra-parity a1 a2 a3 a1 = refl
tetra-parity a1 a2 a3 a2 = refl
tetra-parity a1 a2 a3 a3 = refl
tetra-parity a1 a3 a0 a0 = refl
tetra-parity a1 a3 a0 a1 = refl
tetra-parity a1 a3 a0 a2 = refl
tetra-parity a1 a3 a0 a3 = refl
tetra-parity a1 a3 a1 a0 = refl
tetra-parity a1 a3 a1 a1 = refl
tetra-parity a1 a3 a1 a2 = refl
tetra-parity a1 a3 a1 a3 = refl
tetra-parity a1 a3 a2 a0 = refl
tetra-parity a1 a3 a2 a1 = refl
tetra-parity a1 a3 a2 a2 = refl
tetra-parity a1 a3 a2 a3 = refl
tetra-parity a1 a3 a3 a0 = refl
tetra-parity a1 a3 a3 a1 = refl
tetra-parity a1 a3 a3 a2 = refl
tetra-parity a1 a3 a3 a3 = refl
tetra-parity a2 a0 a0 a0 = refl
tetra-parity a2 a0 a0 a1 = refl
tetra-parity a2 a0 a0 a2 = refl
tetra-parity a2 a0 a0 a3 = refl
tetra-parity a2 a0 a1 a0 = refl
tetra-parity a2 a0 a1 a1 = refl
tetra-parity a2 a0 a1 a2 = refl
tetra-parity a2 a0 a1 a3 = refl
tetra-parity a2 a0 a2 a0 = refl
tetra-parity a2 a0 a2 a1 = refl
tetra-parity a2 a0 a2 a2 = refl
tetra-parity a2 a0 a2 a3 = refl
tetra-parity a2 a0 a3 a0 = refl
tetra-parity a2 a0 a3 a1 = refl
tetra-parity a2 a0 a3 a2 = refl
tetra-parity a2 a0 a3 a3 = refl
tetra-parity a2 a1 a0 a0 = refl
tetra-parity a2 a1 a0 a1 = refl
tetra-parity a2 a1 a0 a2 = refl
tetra-parity a2 a1 a0 a3 = refl
tetra-parity a2 a1 a1 a0 = refl
tetra-parity a2 a1 a1 a1 = refl
tetra-parity a2 a1 a1 a2 = refl
tetra-parity a2 a1 a1 a3 = refl
tetra-parity a2 a1 a2 a0 = refl
tetra-parity a2 a1 a2 a1 = refl
tetra-parity a2 a1 a2 a2 = refl
tetra-parity a2 a1 a2 a3 = refl
tetra-parity a2 a1 a3 a0 = refl
tetra-parity a2 a1 a3 a1 = refl
tetra-parity a2 a1 a3 a2 = refl
tetra-parity a2 a1 a3 a3 = refl
tetra-parity a2 a2 a0 a0 = refl
tetra-parity a2 a2 a0 a1 = refl
tetra-parity a2 a2 a0 a2 = refl
tetra-parity a2 a2 a0 a3 = refl
tetra-parity a2 a2 a1 a0 = refl
tetra-parity a2 a2 a1 a1 = refl
tetra-parity a2 a2 a1 a2 = refl
tetra-parity a2 a2 a1 a3 = refl
tetra-parity a2 a2 a2 a0 = refl
tetra-parity a2 a2 a2 a1 = refl
tetra-parity a2 a2 a2 a2 = refl
tetra-parity a2 a2 a2 a3 = refl
tetra-parity a2 a2 a3 a0 = refl
tetra-parity a2 a2 a3 a1 = refl
tetra-parity a2 a2 a3 a2 = refl
tetra-parity a2 a2 a3 a3 = refl
tetra-parity a2 a3 a0 a0 = refl
tetra-parity a2 a3 a0 a1 = refl
tetra-parity a2 a3 a0 a2 = refl
tetra-parity a2 a3 a0 a3 = refl
tetra-parity a2 a3 a1 a0 = refl
tetra-parity a2 a3 a1 a1 = refl
tetra-parity a2 a3 a1 a2 = refl
tetra-parity a2 a3 a1 a3 = refl
tetra-parity a2 a3 a2 a0 = refl
tetra-parity a2 a3 a2 a1 = refl
tetra-parity a2 a3 a2 a2 = refl
tetra-parity a2 a3 a2 a3 = refl
tetra-parity a2 a3 a3 a0 = refl
tetra-parity a2 a3 a3 a1 = refl
tetra-parity a2 a3 a3 a2 = refl
tetra-parity a2 a3 a3 a3 = refl
tetra-parity a3 a0 a0 a0 = refl
tetra-parity a3 a0 a0 a1 = refl
tetra-parity a3 a0 a0 a2 = refl
tetra-parity a3 a0 a0 a3 = refl
tetra-parity a3 a0 a1 a0 = refl
tetra-parity a3 a0 a1 a1 = refl
tetra-parity a3 a0 a1 a2 = refl
tetra-parity a3 a0 a1 a3 = refl
tetra-parity a3 a0 a2 a0 = refl
tetra-parity a3 a0 a2 a1 = refl
tetra-parity a3 a0 a2 a2 = refl
tetra-parity a3 a0 a2 a3 = refl
tetra-parity a3 a0 a3 a0 = refl
tetra-parity a3 a0 a3 a1 = refl
tetra-parity a3 a0 a3 a2 = refl
tetra-parity a3 a0 a3 a3 = refl
tetra-parity a3 a1 a0 a0 = refl
tetra-parity a3 a1 a0 a1 = refl
tetra-parity a3 a1 a0 a2 = refl
tetra-parity a3 a1 a0 a3 = refl
tetra-parity a3 a1 a1 a0 = refl
tetra-parity a3 a1 a1 a1 = refl
tetra-parity a3 a1 a1 a2 = refl
tetra-parity a3 a1 a1 a3 = refl
tetra-parity a3 a1 a2 a0 = refl
tetra-parity a3 a1 a2 a1 = refl
tetra-parity a3 a1 a2 a2 = refl
tetra-parity a3 a1 a2 a3 = refl
tetra-parity a3 a1 a3 a0 = refl
tetra-parity a3 a1 a3 a1 = refl
tetra-parity a3 a1 a3 a2 = refl
tetra-parity a3 a1 a3 a3 = refl
tetra-parity a3 a2 a0 a0 = refl
tetra-parity a3 a2 a0 a1 = refl
tetra-parity a3 a2 a0 a2 = refl
tetra-parity a3 a2 a0 a3 = refl
tetra-parity a3 a2 a1 a0 = refl
tetra-parity a3 a2 a1 a1 = refl
tetra-parity a3 a2 a1 a2 = refl
tetra-parity a3 a2 a1 a3 = refl
tetra-parity a3 a2 a2 a0 = refl
tetra-parity a3 a2 a2 a1 = refl
tetra-parity a3 a2 a2 a2 = refl
tetra-parity a3 a2 a2 a3 = refl
tetra-parity a3 a2 a3 a0 = refl
tetra-parity a3 a2 a3 a1 = refl
tetra-parity a3 a2 a3 a2 = refl
tetra-parity a3 a2 a3 a3 = refl
tetra-parity a3 a3 a0 a0 = refl
tetra-parity a3 a3 a0 a1 = refl
tetra-parity a3 a3 a0 a2 = refl
tetra-parity a3 a3 a0 a3 = refl
tetra-parity a3 a3 a1 a0 = refl
tetra-parity a3 a3 a1 a1 = refl
tetra-parity a3 a3 a1 a2 = refl
tetra-parity a3 a3 a1 a3 = refl
tetra-parity a3 a3 a2 a0 = refl
tetra-parity a3 a3 a2 a1 = refl
tetra-parity a3 a3 a2 a2 = refl
tetra-parity a3 a3 a2 a3 = refl
tetra-parity a3 a3 a3 a0 = refl
tetra-parity a3 a3 a3 a1 = refl
tetra-parity a3 a3 a3 a2 = refl
tetra-parity a3 a3 a3 a3 = refl

tet4 : (b i j b' : Bool) → bx (bx (bx b i) j) b' ≡ bx (bx b b') (bx i j)
tet4 true true true true = refl
tet4 true true true false = refl
tet4 true true false true = refl
tet4 true true false false = refl
tet4 true false true true = refl
tet4 true false true false = refl
tet4 true false false true = refl
tet4 true false false false = refl
tet4 false true true true = refl
tet4 false true true false = refl
tet4 false true false true = refl
tet4 false true false false = refl
tet4 false false true true = refl
tet4 false false true false = refl
tet4 false false false true = refl
tet4 false false false false = refl

bx-assoc : (a b c : Bool) → bx (bx a b) c ≡ bx a (bx b c)
bx-assoc true true true = refl
bx-assoc true true false = refl
bx-assoc true false true = refl
bx-assoc true false false = refl
bx-assoc false true true = refl
bx-assoc false true false = refl
bx-assoc false false true = refl
bx-assoc false false false = refl

three3 : (A P B Q C R : Bool) → bx (bx (bx A P) (bx B Q)) (bx C R) ≡ bx (bx (bx A B) C) (bx (bx P Q) R)
three3 true true true true true true = refl
three3 true true true true true false = refl
three3 true true true true false true = refl
three3 true true true true false false = refl
three3 true true true false true true = refl
three3 true true true false true false = refl
three3 true true true false false true = refl
three3 true true true false false false = refl
three3 true true false true true true = refl
three3 true true false true true false = refl
three3 true true false true false true = refl
three3 true true false true false false = refl
three3 true true false false true true = refl
three3 true true false false true false = refl
three3 true true false false false true = refl
three3 true true false false false false = refl
three3 true false true true true true = refl
three3 true false true true true false = refl
three3 true false true true false true = refl
three3 true false true true false false = refl
three3 true false true false true true = refl
three3 true false true false true false = refl
three3 true false true false false true = refl
three3 true false true false false false = refl
three3 true false false true true true = refl
three3 true false false true true false = refl
three3 true false false true false true = refl
three3 true false false true false false = refl
three3 true false false false true true = refl
three3 true false false false true false = refl
three3 true false false false false true = refl
three3 true false false false false false = refl
three3 false true true true true true = refl
three3 false true true true true false = refl
three3 false true true true false true = refl
three3 false true true true false false = refl
three3 false true true false true true = refl
three3 false true true false true false = refl
three3 false true true false false true = refl
three3 false true true false false false = refl
three3 false true false true true true = refl
three3 false true false true true false = refl
three3 false true false true false true = refl
three3 false true false true false false = refl
three3 false true false false true true = refl
three3 false true false false true false = refl
three3 false true false false false true = refl
three3 false true false false false false = refl
three3 false false true true true true = refl
three3 false false true true true false = refl
three3 false false true true false true = refl
three3 false false true true false false = refl
three3 false false true false true true = refl
three3 false false true false true false = refl
three3 false false true false false true = refl
three3 false false true false false false = refl
three3 false false false true true true = refl
three3 false false false true true false = refl
three3 false false false true false true = refl
three3 false false false true false false = refl
three3 false false false false true true = refl
three3 false false false false true false = refl
three3 false false false false false true = refl
three3 false false false false false false = refl

hex : (a c e g i k : Bool) → bx (bx (bx a c) (bx e g)) (bx i k) ≡ bx (bx (bx g k) (bx c i)) (bx a e)
hex true true true true true true = refl
hex true true true true true false = refl
hex true true true true false true = refl
hex true true true true false false = refl
hex true true true false true true = refl
hex true true true false true false = refl
hex true true true false false true = refl
hex true true true false false false = refl
hex true true false true true true = refl
hex true true false true true false = refl
hex true true false true false true = refl
hex true true false true false false = refl
hex true true false false true true = refl
hex true true false false true false = refl
hex true true false false false true = refl
hex true true false false false false = refl
hex true false true true true true = refl
hex true false true true true false = refl
hex true false true true false true = refl
hex true false true true false false = refl
hex true false true false true true = refl
hex true false true false true false = refl
hex true false true false false true = refl
hex true false true false false false = refl
hex true false false true true true = refl
hex true false false true true false = refl
hex true false false true false true = refl
hex true false false true false false = refl
hex true false false false true true = refl
hex true false false false true false = refl
hex true false false false false true = refl
hex true false false false false false = refl
hex false true true true true true = refl
hex false true true true true false = refl
hex false true true true false true = refl
hex false true true true false false = refl
hex false true true false true true = refl
hex false true true false true false = refl
hex false true true false false true = refl
hex false true true false false false = refl
hex false true false true true true = refl
hex false true false true true false = refl
hex false true false true false true = refl
hex false true false true false false = refl
hex false true false false true true = refl
hex false true false false true false = refl
hex false true false false false true = refl
hex false true false false false false = refl
hex false false true true true true = refl
hex false false true true true false = refl
hex false false true true false true = refl
hex false false true true false false = refl
hex false false true false true true = refl
hex false false true false true false = refl
hex false false true false false true = refl
hex false false true false false false = refl
hex false false false true true true = refl
hex false false false true true false = refl
hex false false false true false true = refl
hex false false false true false false = refl
hex false false false false true true = refl
hex false false false false true false = refl
hex false false false false false true = refl
hex false false false false false false = refl

-- The six inner faces, each met twice around the main diagonal, cancel.

cyc : (ix ixy ixz iy iyz iz : Bool) →
  bx (bx (bx (bx ix ixy) (bx ix ixz)) (bx (bx iy ixy) (bx iy iyz))) (bx (bx iz ixz) (bx iz iyz)) ≡ false
cyc true true true true true true = refl
cyc true true true true true false = refl
cyc true true true true false true = refl
cyc true true true true false false = refl
cyc true true true false true true = refl
cyc true true true false true false = refl
cyc true true true false false true = refl
cyc true true true false false false = refl
cyc true true false true true true = refl
cyc true true false true true false = refl
cyc true true false true false true = refl
cyc true true false true false false = refl
cyc true true false false true true = refl
cyc true true false false true false = refl
cyc true true false false false true = refl
cyc true true false false false false = refl
cyc true false true true true true = refl
cyc true false true true true false = refl
cyc true false true true false true = refl
cyc true false true true false false = refl
cyc true false true false true true = refl
cyc true false true false true false = refl
cyc true false true false false true = refl
cyc true false true false false false = refl
cyc true false false true true true = refl
cyc true false false true true false = refl
cyc true false false true false true = refl
cyc true false false true false false = refl
cyc true false false false true true = refl
cyc true false false false true false = refl
cyc true false false false false true = refl
cyc true false false false false false = refl
cyc false true true true true true = refl
cyc false true true true true false = refl
cyc false true true true false true = refl
cyc false true true true false false = refl
cyc false true true false true true = refl
cyc false true true false true false = refl
cyc false true true false false true = refl
cyc false true true false false false = refl
cyc false true false true true true = refl
cyc false true false true true false = refl
cyc false true false true false true = refl
cyc false true false true false false = refl
cyc false true false false true true = refl
cyc false true false false true false = refl
cyc false true false false false true = refl
cyc false true false false false false = refl
cyc false false true true true true = refl
cyc false false true true true false = refl
cyc false false true true false true = refl
cyc false false true true false false = refl
cyc false false true false true true = refl
cyc false false true false true false = refl
cyc false false true false false true = refl
cyc false false true false false false = refl
cyc false false false true true true = refl
cyc false false false true true false = refl
cyc false false false true false true = refl
cyc false false false true false false = refl
cyc false false false false true true = refl
cyc false false false false true false = refl
cyc false false false false false true = refl
cyc false false false false false false = refl

bx-fl : (b : Bool) → bx false b ≡ b
bx-fl true = refl
bx-fl false = refl

six : (p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 : Bool) →
  bx (bx (bx (bx p1 q1) (bx p2 q2)) (bx (bx p3 q3) (bx p4 q4))) (bx (bx p5 q5) (bx p6 q6)) ≡
  bx (bx (bx (bx p1 p2) (bx p3 p4)) (bx p5 p6)) (bx (bx (bx q1 q2) (bx q3 q4)) (bx q5 q6))
six p1 q1 p2 q2 p3 q3 p4 q4 p5 q5 p6 q6 =
  trans (cong₂ bx (cong₂ bx (bx-swap4 p1 q1 p2 q2) (bx-swap4 p3 q3 p4 q4)) (bx-swap4 p5 q5 p6 q6))
  (trans (cong (λ t → bx t (bx (bx p5 p6) (bx q5 q6))) (bx-swap4 (bx p1 p2) (bx q1 q2) (bx p3 p4) (bx q3 q4)))
    (bx-swap4 (bx (bx p1 p2) (bx p3 p4)) (bx (bx q1 q2) (bx q3 q4)) (bx p5 p6) (bx q5 q6)))

-- The 12-variable regrouping: swap4 three times, three3, hex, three3 back, assoc.
perm12 : (a b c d e f g h i j k l : Bool) →
  bx (bx (bx (bx a b) (bx c d)) (bx (bx e f) (bx g h))) (bx (bx i j) (bx k l)) ≡
  bx (bx (bx g k) (bx b d)) (bx (bx (bx c i) (bx f h)) (bx (bx a e) (bx j l)))
perm12 a b c d e f g h i j k l =
  trans (cong₂ bx (cong₂ bx (bx-swap4 a b c d) (bx-swap4 e f g h)) (bx-swap4 i j k l))
  (trans (three3 (bx a c) (bx b d) (bx e g) (bx f h) (bx i k) (bx j l))
  (trans (cong (λ t → bx t (bx (bx (bx b d) (bx f h)) (bx j l))) (hex a c e g i k))
  (trans (sym (three3 (bx g k) (bx b d) (bx c i) (bx f h) (bx a e) (bx j l)))
    (bx-assoc (bx (bx g k) (bx b d)) (bx (bx c i) (bx f h)) (bx (bx a e) (bx j l))))))

-- The cube's xor of six tetrahedra (each written by its parity) is the xor of its twelve outer faces.
cube-alg : (zl zu Xi1 Xi2 Xh1 Xh2 Y1 Y2 Yh1 Yh2 Zh1 Zh2 ix ixy ixz iy iyz iz : Bool) →
  bx (bx (bx (bx (bx (bx zl ix) ixy) Xh1) (bx (bx (bx Y1 ix) ixz) Xh2))
         (bx (bx (bx (bx zu iy) ixy) Yh1) (bx (bx (bx Xi1 iy) iyz) Yh2)))
     (bx (bx (bx (bx Y2 iz) ixz) Zh1) (bx (bx (bx Xi2 iz) iyz) Zh2)) ≡
  bx (bx (bx Xi1 Xi2) (bx Xh1 Xh2)) (bx (bx (bx Y1 Y2) (bx Yh1 Yh2)) (bx (bx zl zu) (bx Zh1 Zh2)))
cube-alg zl zu Xi1 Xi2 Xh1 Xh2 Y1 Y2 Yh1 Yh2 Zh1 Zh2 ix ixy ixz iy iyz iz =
  trans (cong₂ bx (cong₂ bx (cong₂ bx (tet4 zl ix ixy Xh1) (tet4 Y1 ix ixz Xh2))
                            (cong₂ bx (tet4 zu iy ixy Yh1) (tet4 Xi1 iy iyz Yh2)))
                  (cong₂ bx (tet4 Y2 iz ixz Zh1) (tet4 Xi2 iz iyz Zh2)))
  (trans (six (bx zl Xh1) (bx ix ixy) (bx Y1 Xh2) (bx ix ixz) (bx zu Yh1) (bx iy ixy) (bx Xi1 Yh2) (bx iy iyz)
              (bx Y2 Zh1) (bx iz ixz) (bx Xi2 Zh2) (bx iz iyz))
  (trans (cong (bx P) (cyc ix ixy ixz iy iyz iz))
  (trans (bx-false P)
    (perm12 zl Xh1 Y1 Xh2 zu Yh1 Xi1 Yh2 Y2 Zh1 Xi2 Zh2))))
  where
  P : Bool
  P = bx (bx (bx (bx zl Xh1) (bx Y1 Xh2)) (bx (bx zu Yh1) (bx Xi1 Yh2))) (bx (bx Y2 Zh1) (bx Xi2 Zh2))


f3-no0 : (x y z : L4) → ¬ (x ≡ a0) → ¬ (y ≡ a0) → ¬ (z ≡ a0) → f3 x y z ≡ false
f3-no0 a0 a0 a0 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a0 a1 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a0 a2 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a0 a3 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a1 a0 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a1 a1 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a1 a2 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a1 a3 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a2 a0 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a2 a1 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a2 a2 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a2 a3 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a3 a0 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a3 a1 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a3 a2 hx hy hz = ⊥-elim (hx refl)
f3-no0 a0 a3 a3 hx hy hz = ⊥-elim (hx refl)
f3-no0 a1 a0 a0 hx hy hz = ⊥-elim (hy refl)
f3-no0 a1 a0 a1 hx hy hz = ⊥-elim (hy refl)
f3-no0 a1 a0 a2 hx hy hz = ⊥-elim (hy refl)
f3-no0 a1 a0 a3 hx hy hz = ⊥-elim (hy refl)
f3-no0 a1 a1 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a1 a1 a1 hx hy hz = refl
f3-no0 a1 a1 a2 hx hy hz = refl
f3-no0 a1 a1 a3 hx hy hz = refl
f3-no0 a1 a2 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a1 a2 a1 hx hy hz = refl
f3-no0 a1 a2 a2 hx hy hz = refl
f3-no0 a1 a2 a3 hx hy hz = refl
f3-no0 a1 a3 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a1 a3 a1 hx hy hz = refl
f3-no0 a1 a3 a2 hx hy hz = refl
f3-no0 a1 a3 a3 hx hy hz = refl
f3-no0 a2 a0 a0 hx hy hz = ⊥-elim (hy refl)
f3-no0 a2 a0 a1 hx hy hz = ⊥-elim (hy refl)
f3-no0 a2 a0 a2 hx hy hz = ⊥-elim (hy refl)
f3-no0 a2 a0 a3 hx hy hz = ⊥-elim (hy refl)
f3-no0 a2 a1 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a2 a1 a1 hx hy hz = refl
f3-no0 a2 a1 a2 hx hy hz = refl
f3-no0 a2 a1 a3 hx hy hz = refl
f3-no0 a2 a2 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a2 a2 a1 hx hy hz = refl
f3-no0 a2 a2 a2 hx hy hz = refl
f3-no0 a2 a2 a3 hx hy hz = refl
f3-no0 a2 a3 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a2 a3 a1 hx hy hz = refl
f3-no0 a2 a3 a2 hx hy hz = refl
f3-no0 a2 a3 a3 hx hy hz = refl
f3-no0 a3 a0 a0 hx hy hz = ⊥-elim (hy refl)
f3-no0 a3 a0 a1 hx hy hz = ⊥-elim (hy refl)
f3-no0 a3 a0 a2 hx hy hz = ⊥-elim (hy refl)
f3-no0 a3 a0 a3 hx hy hz = ⊥-elim (hy refl)
f3-no0 a3 a1 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a3 a1 a1 hx hy hz = refl
f3-no0 a3 a1 a2 hx hy hz = refl
f3-no0 a3 a1 a3 hx hy hz = refl
f3-no0 a3 a2 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a3 a2 a1 hx hy hz = refl
f3-no0 a3 a2 a2 hx hy hz = refl
f3-no0 a3 a2 a3 hx hy hz = refl
f3-no0 a3 a3 a0 hx hy hz = ⊥-elim (hz refl)
f3-no0 a3 a3 a1 hx hy hz = refl
f3-no0 a3 a3 a2 hx hy hz = refl
f3-no0 a3 a3 a3 hx hy hz = refl

f3-no1 : (x y z : L4) → ¬ (x ≡ a1) → ¬ (y ≡ a1) → ¬ (z ≡ a1) → f3 x y z ≡ false
f3-no1 a0 a0 a0 hx hy hz = refl
f3-no1 a0 a0 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a0 a0 a2 hx hy hz = refl
f3-no1 a0 a0 a3 hx hy hz = refl
f3-no1 a0 a1 a0 hx hy hz = ⊥-elim (hy refl)
f3-no1 a0 a1 a1 hx hy hz = ⊥-elim (hy refl)
f3-no1 a0 a1 a2 hx hy hz = ⊥-elim (hy refl)
f3-no1 a0 a1 a3 hx hy hz = ⊥-elim (hy refl)
f3-no1 a0 a2 a0 hx hy hz = refl
f3-no1 a0 a2 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a0 a2 a2 hx hy hz = refl
f3-no1 a0 a2 a3 hx hy hz = refl
f3-no1 a0 a3 a0 hx hy hz = refl
f3-no1 a0 a3 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a0 a3 a2 hx hy hz = refl
f3-no1 a0 a3 a3 hx hy hz = refl
f3-no1 a1 a0 a0 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a0 a1 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a0 a2 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a0 a3 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a1 a0 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a1 a1 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a1 a2 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a1 a3 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a2 a0 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a2 a1 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a2 a2 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a2 a3 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a3 a0 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a3 a1 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a3 a2 hx hy hz = ⊥-elim (hx refl)
f3-no1 a1 a3 a3 hx hy hz = ⊥-elim (hx refl)
f3-no1 a2 a0 a0 hx hy hz = refl
f3-no1 a2 a0 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a2 a0 a2 hx hy hz = refl
f3-no1 a2 a0 a3 hx hy hz = refl
f3-no1 a2 a1 a0 hx hy hz = ⊥-elim (hy refl)
f3-no1 a2 a1 a1 hx hy hz = ⊥-elim (hy refl)
f3-no1 a2 a1 a2 hx hy hz = ⊥-elim (hy refl)
f3-no1 a2 a1 a3 hx hy hz = ⊥-elim (hy refl)
f3-no1 a2 a2 a0 hx hy hz = refl
f3-no1 a2 a2 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a2 a2 a2 hx hy hz = refl
f3-no1 a2 a2 a3 hx hy hz = refl
f3-no1 a2 a3 a0 hx hy hz = refl
f3-no1 a2 a3 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a2 a3 a2 hx hy hz = refl
f3-no1 a2 a3 a3 hx hy hz = refl
f3-no1 a3 a0 a0 hx hy hz = refl
f3-no1 a3 a0 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a3 a0 a2 hx hy hz = refl
f3-no1 a3 a0 a3 hx hy hz = refl
f3-no1 a3 a1 a0 hx hy hz = ⊥-elim (hy refl)
f3-no1 a3 a1 a1 hx hy hz = ⊥-elim (hy refl)
f3-no1 a3 a1 a2 hx hy hz = ⊥-elim (hy refl)
f3-no1 a3 a1 a3 hx hy hz = ⊥-elim (hy refl)
f3-no1 a3 a2 a0 hx hy hz = refl
f3-no1 a3 a2 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a3 a2 a2 hx hy hz = refl
f3-no1 a3 a2 a3 hx hy hz = refl
f3-no1 a3 a3 a0 hx hy hz = refl
f3-no1 a3 a3 a1 hx hy hz = ⊥-elim (hz refl)
f3-no1 a3 a3 a2 hx hy hz = refl
f3-no1 a3 a3 a3 hx hy hz = refl

f3-no2 : (x y z : L4) → ¬ (x ≡ a2) → ¬ (y ≡ a2) → ¬ (z ≡ a2) → f3 x y z ≡ false
f3-no2 a0 a0 a0 hx hy hz = refl
f3-no2 a0 a0 a1 hx hy hz = refl
f3-no2 a0 a0 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a0 a0 a3 hx hy hz = refl
f3-no2 a0 a1 a0 hx hy hz = refl
f3-no2 a0 a1 a1 hx hy hz = refl
f3-no2 a0 a1 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a0 a1 a3 hx hy hz = refl
f3-no2 a0 a2 a0 hx hy hz = ⊥-elim (hy refl)
f3-no2 a0 a2 a1 hx hy hz = ⊥-elim (hy refl)
f3-no2 a0 a2 a2 hx hy hz = ⊥-elim (hy refl)
f3-no2 a0 a2 a3 hx hy hz = ⊥-elim (hy refl)
f3-no2 a0 a3 a0 hx hy hz = refl
f3-no2 a0 a3 a1 hx hy hz = refl
f3-no2 a0 a3 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a0 a3 a3 hx hy hz = refl
f3-no2 a1 a0 a0 hx hy hz = refl
f3-no2 a1 a0 a1 hx hy hz = refl
f3-no2 a1 a0 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a1 a0 a3 hx hy hz = refl
f3-no2 a1 a1 a0 hx hy hz = refl
f3-no2 a1 a1 a1 hx hy hz = refl
f3-no2 a1 a1 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a1 a1 a3 hx hy hz = refl
f3-no2 a1 a2 a0 hx hy hz = ⊥-elim (hy refl)
f3-no2 a1 a2 a1 hx hy hz = ⊥-elim (hy refl)
f3-no2 a1 a2 a2 hx hy hz = ⊥-elim (hy refl)
f3-no2 a1 a2 a3 hx hy hz = ⊥-elim (hy refl)
f3-no2 a1 a3 a0 hx hy hz = refl
f3-no2 a1 a3 a1 hx hy hz = refl
f3-no2 a1 a3 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a1 a3 a3 hx hy hz = refl
f3-no2 a2 a0 a0 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a0 a1 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a0 a2 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a0 a3 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a1 a0 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a1 a1 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a1 a2 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a1 a3 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a2 a0 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a2 a1 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a2 a2 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a2 a3 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a3 a0 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a3 a1 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a3 a2 hx hy hz = ⊥-elim (hx refl)
f3-no2 a2 a3 a3 hx hy hz = ⊥-elim (hx refl)
f3-no2 a3 a0 a0 hx hy hz = refl
f3-no2 a3 a0 a1 hx hy hz = refl
f3-no2 a3 a0 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a3 a0 a3 hx hy hz = refl
f3-no2 a3 a1 a0 hx hy hz = refl
f3-no2 a3 a1 a1 hx hy hz = refl
f3-no2 a3 a1 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a3 a1 a3 hx hy hz = refl
f3-no2 a3 a2 a0 hx hy hz = ⊥-elim (hy refl)
f3-no2 a3 a2 a1 hx hy hz = ⊥-elim (hy refl)
f3-no2 a3 a2 a2 hx hy hz = ⊥-elim (hy refl)
f3-no2 a3 a2 a3 hx hy hz = ⊥-elim (hy refl)
f3-no2 a3 a3 a0 hx hy hz = refl
f3-no2 a3 a3 a1 hx hy hz = refl
f3-no2 a3 a3 a2 hx hy hz = ⊥-elim (hz refl)
f3-no2 a3 a3 a3 hx hy hz = refl

f3-full : (x y z : L4) → ¬ (x ≡ a3) → ¬ (y ≡ a3) → ¬ (z ≡ a3) → f3 x y z ≡ full (cv x) (cv y) (cv z)
f3-full a0 a0 a0 hx hy hz = refl
f3-full a0 a0 a1 hx hy hz = refl
f3-full a0 a0 a2 hx hy hz = refl
f3-full a0 a0 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a0 a1 a0 hx hy hz = refl
f3-full a0 a1 a1 hx hy hz = refl
f3-full a0 a1 a2 hx hy hz = refl
f3-full a0 a1 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a0 a2 a0 hx hy hz = refl
f3-full a0 a2 a1 hx hy hz = refl
f3-full a0 a2 a2 hx hy hz = refl
f3-full a0 a2 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a0 a3 a0 hx hy hz = ⊥-elim (hy refl)
f3-full a0 a3 a1 hx hy hz = ⊥-elim (hy refl)
f3-full a0 a3 a2 hx hy hz = ⊥-elim (hy refl)
f3-full a0 a3 a3 hx hy hz = ⊥-elim (hy refl)
f3-full a1 a0 a0 hx hy hz = refl
f3-full a1 a0 a1 hx hy hz = refl
f3-full a1 a0 a2 hx hy hz = refl
f3-full a1 a0 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a1 a1 a0 hx hy hz = refl
f3-full a1 a1 a1 hx hy hz = refl
f3-full a1 a1 a2 hx hy hz = refl
f3-full a1 a1 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a1 a2 a0 hx hy hz = refl
f3-full a1 a2 a1 hx hy hz = refl
f3-full a1 a2 a2 hx hy hz = refl
f3-full a1 a2 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a1 a3 a0 hx hy hz = ⊥-elim (hy refl)
f3-full a1 a3 a1 hx hy hz = ⊥-elim (hy refl)
f3-full a1 a3 a2 hx hy hz = ⊥-elim (hy refl)
f3-full a1 a3 a3 hx hy hz = ⊥-elim (hy refl)
f3-full a2 a0 a0 hx hy hz = refl
f3-full a2 a0 a1 hx hy hz = refl
f3-full a2 a0 a2 hx hy hz = refl
f3-full a2 a0 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a2 a1 a0 hx hy hz = refl
f3-full a2 a1 a1 hx hy hz = refl
f3-full a2 a1 a2 hx hy hz = refl
f3-full a2 a1 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a2 a2 a0 hx hy hz = refl
f3-full a2 a2 a1 hx hy hz = refl
f3-full a2 a2 a2 hx hy hz = refl
f3-full a2 a2 a3 hx hy hz = ⊥-elim (hz refl)
f3-full a2 a3 a0 hx hy hz = ⊥-elim (hy refl)
f3-full a2 a3 a1 hx hy hz = ⊥-elim (hy refl)
f3-full a2 a3 a2 hx hy hz = ⊥-elim (hy refl)
f3-full a2 a3 a3 hx hy hz = ⊥-elim (hy refl)
f3-full a3 a0 a0 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a0 a1 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a0 a2 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a0 a3 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a1 a0 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a1 a1 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a1 a2 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a1 a3 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a2 a0 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a2 a1 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a2 a2 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a2 a3 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a3 a0 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a3 a1 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a3 a2 hx hy hz = ⊥-elim (hx refl)
f3-full a3 a3 a3 hx hy hz = ⊥-elim (hx refl)

f3-a3 : (x y z : L4) → x ≡ a3 → f3 x y z ≡ false
f3-a3 x y z h = subst (λ w → f3 w y z ≡ false) (sym h) refl

cv-ne2 : (x : L4) → ¬ (x ≡ a2) → ¬ (x ≡ a3) → ¬ (cv x ≡ l2)
cv-ne2 a0 h2 h3 ()
cv-ne2 a1 h2 h3 ()
cv-ne2 a2 h2 h3 e = h2 refl
cv-ne2 a3 h2 h3 e = h3 refl

cv-ne1 : (x : L4) → ¬ (x ≡ a1) → ¬ (cv x ≡ l1)
cv-ne1 a0 h ()
cv-ne1 a1 h e = h refl
cv-ne1 a2 h ()
cv-ne1 a3 h ()

cv-ne0 : (x : L4) → ¬ (x ≡ a0) → ¬ (cv x ≡ l0)
cv-ne0 a0 h e = h refl
cv-ne0 a1 h ()
cv-ne0 a2 h ()
cv-ne0 a3 h ()

cv-is0 : (x : L4) → ¬ (x ≡ a1) → ¬ (x ≡ a2) → ¬ (x ≡ a3) → cv x ≡ l0
cv-is0 a0 h1 h2 h3 = refl
cv-is0 a1 h1 h2 h3 = ⊥-elim (h1 refl)
cv-is0 a2 h1 h2 h3 = ⊥-elim (h2 refl)
cv-is0 a3 h1 h2 h3 = ⊥-elim (h3 refl)

cv-is1 : (x : L4) → ¬ (x ≡ a0) → ¬ (x ≡ a2) → ¬ (x ≡ a3) → cv x ≡ l1
cv-is1 a0 h0 h2 h3 = ⊥-elim (h0 refl)
cv-is1 a1 h0 h2 h3 = refl
cv-is1 a2 h0 h2 h3 = ⊥-elim (h2 refl)
cv-is1 a3 h0 h2 h3 = ⊥-elim (h3 refl)

cv-is2 : (x : L4) → ¬ (x ≡ a0) → ¬ (x ≡ a1) → ¬ (x ≡ a3) → cv x ≡ l2
cv-is2 a0 h0 h1 h3 = ⊥-elim (h0 refl)
cv-is2 a1 h0 h1 h3 = ⊥-elim (h1 refl)
cv-is2 a2 h0 h1 h3 = refl
cv-is2 a3 h0 h1 h3 = ⊥-elim (h3 refl)

six-true : (t1 t2 t3 t4 t5 t6 : Bool) → bx (bx (bx t1 t2) (bx t3 t4)) (bx t5 t6) ≡ true →
  (t1 ≡ true) ⊎ ((t2 ≡ true) ⊎ ((t3 ≡ true) ⊎ ((t4 ≡ true) ⊎ ((t5 ≡ true) ⊎ (t6 ≡ true)))))
six-true true t2 t3 t4 t5 t6 h = inl refl
six-true false true t3 t4 t5 t6 h = inr (inl refl)
six-true false false true t4 t5 t6 h = inr (inr (inl refl))
six-true false false false true t5 t6 h = inr (inr (inr (inl refl)))
six-true false false false false true t6 h = inr (inr (inr (inr (inl refl))))
six-true false false false false false true h = inr (inr (inr (inr (inr refl))))
six-true false false false false false false ()

-- xor over the whole grid 0..n−1 in each axis.
xs3 : (ℕ → ℕ → ℕ → Bool) → ℕ → Bool
xs3 g n = xs (λ i → xs (λ j → xs (λ k → g i j k) n) n) n

xs3-bx : (g h : ℕ → ℕ → ℕ → Bool) (n : ℕ) → xs3 (λ i j k → bx (g i j k) (h i j k)) n ≡ bx (xs3 g n) (xs3 h n)
xs3-bx g h n =
  trans (xs-congr (λ i → xs (λ j → xs (λ k → bx (g i j k) (h i j k)) n) n)
                  (λ i → bx (xs (λ j → xs (λ k → g i j k) n) n) (xs (λ j → xs (λ k → h i j k) n) n)) n
          (λ i _ → trans (xs-congr (λ j → xs (λ k → bx (g i j k) (h i j k)) n)
                                   (λ j → bx (xs (λ k → g i j k) n) (xs (λ k → h i j k) n)) n
                           (λ j _ → xs-bx (λ k → g i j k) (λ k → h i j k) n))
                   (xs-bx (λ j → xs (λ k → g i j k) n) (λ j → xs (λ k → h i j k) n) n)))
    (xs-bx (λ i → xs (λ j → xs (λ k → g i j k) n) n) (λ i → xs (λ j → xs (λ k → h i j k) n) n) n)

module Grid3 (L : ℕ → ℕ → ℕ → L4) where

  tXYZ : ℕ → ℕ → ℕ → Bool
  tXYZ i j k = full4 (L i j k) (L (suc i) j k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k))
  tXZY : ℕ → ℕ → ℕ → Bool
  tXZY i j k = full4 (L i j k) (L (suc i) j k) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k))
  tYXZ : ℕ → ℕ → ℕ → Bool
  tYXZ i j k = full4 (L i j k) (L i (suc j) k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k))
  tYZX : ℕ → ℕ → ℕ → Bool
  tYZX i j k = full4 (L i j k) (L i (suc j) k) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k))
  tZXY : ℕ → ℕ → ℕ → Bool
  tZXY i j k = full4 (L i j k) (L i j (suc k)) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k))
  tZYX : ℕ → ℕ → ℕ → Bool
  tZYX i j k = full4 (L i j k) (L i j (suc k)) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k))

  cube : ℕ → ℕ → ℕ → Bool
  cube i j k = bx (bx (bx (tXYZ i j k) (tXZY i j k)) (bx (tYXZ i j k) (tYZX i j k))) (bx (tZXY i j k) (tZYX i j k))

  -- The squares in the planes x = i, y = j, z = k, each cut by its (0,0)→(1,1) diagonal.
  Xf : ℕ → ℕ → ℕ → Bool
  Xf i j k = bx (f3 (L i j k) (L i (suc j) k) (L i (suc j) (suc k))) (f3 (L i j k) (L i j (suc k)) (L i (suc j) (suc k)))
  Yf : ℕ → ℕ → ℕ → Bool
  Yf i j k = bx (f3 (L i j k) (L (suc i) j k) (L (suc i) j (suc k))) (f3 (L i j k) (L i j (suc k)) (L (suc i) j (suc k)))
  Zf : ℕ → ℕ → ℕ → Bool
  Zf i j k = bx (f3 (L i j k) (L (suc i) j k) (L (suc i) (suc j) k)) (f3 (L i j k) (L i (suc j) k) (L (suc i) (suc j) k))

  -- Per cube the inner faces cancel: the cube is the xor of its six squares.
  cube-eq : (i j k : ℕ) → cube i j k ≡ bx (bx (Xf i j k) (Xf (suc i) j k)) (bx (bx (Yf i j k) (Yf i (suc j) k)) (bx (Zf i j k) (Zf i j (suc k))))
  cube-eq i j k =
    trans (cong₂ bx (cong₂ bx (cong₂ bx (tetra-parity (L i j k) (L (suc i) j k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k))) (tetra-parity (L i j k) (L (suc i) j k) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k))))
                              (cong₂ bx (tetra-parity (L i j k) (L i (suc j) k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k))) (tetra-parity (L i j k) (L i (suc j) k) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k)))))
                    (cong₂ bx (tetra-parity (L i j k) (L i j (suc k)) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k))) (tetra-parity (L i j k) (L i j (suc k)) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k)))))
      (cube-alg
        (f3 (L i j k) (L (suc i) j k) (L (suc i) (suc j) k))
        (f3 (L i j k) (L i (suc j) k) (L (suc i) (suc j) k))
        (f3 (L i j k) (L i (suc j) k) (L i (suc j) (suc k)))
        (f3 (L i j k) (L i j (suc k)) (L i (suc j) (suc k)))
        (f3 (L (suc i) j k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k)))
        (f3 (L (suc i) j k) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L (suc i) j k) (L (suc i) j (suc k)))
        (f3 (L i j k) (L i j (suc k)) (L (suc i) j (suc k)))
        (f3 (L i (suc j) k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k)))
        (f3 (L i (suc j) k) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j (suc k)) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j (suc k)) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L (suc i) j k) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L (suc i) (suc j) k) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L (suc i) j (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L i (suc j) k) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L i (suc j) (suc k)) (L (suc i) (suc j) (suc k)))
        (f3 (L i j k) (L i j (suc k)) (L (suc i) (suc j) (suc k)))
      )

  -- The z-, y-, x-telescopes.
  sumZ : (n : ℕ) → xs3 (λ i j k → bx (Zf i j k) (Zf i j (suc k))) n ≡ xs (λ i → xs (λ j → bx (Zf i j 0) (Zf i j n)) n) n
  sumZ n = xs-congr (λ i → xs (λ j → xs (λ k → bx (Zf i j k) (Zf i j (suc k))) n) n) (λ i → xs (λ j → bx (Zf i j 0) (Zf i j n)) n) n
    (λ i _ → xs-congr (λ j → xs (λ k → bx (Zf i j k) (Zf i j (suc k))) n) (λ j → bx (Zf i j 0) (Zf i j n)) n
      (λ j _ → xs-tele (λ k → Zf i j k) n))

  sumY : (n : ℕ) → xs3 (λ i j k → bx (Yf i j k) (Yf i (suc j) k)) n ≡ xs (λ i → xs (λ k → bx (Yf i 0 k) (Yf i n k)) n) n
  sumY n = xs-congr (λ i → xs (λ j → xs (λ k → bx (Yf i j k) (Yf i (suc j) k)) n) n) (λ i → xs (λ k → bx (Yf i 0 k) (Yf i n k)) n) n
    (λ i _ → trans (xs-comm (λ j k → bx (Yf i j k) (Yf i (suc j) k)) n n)
      (xs-congr (λ k → xs (λ j → bx (Yf i j k) (Yf i (suc j) k)) n) (λ k → bx (Yf i 0 k) (Yf i n k)) n
        (λ k _ → xs-tele (λ j → Yf i j k) n)))

  sumX : (n : ℕ) → xs3 (λ i j k → bx (Xf i j k) (Xf (suc i) j k)) n ≡ xs (λ j → xs (λ k → bx (Xf 0 j k) (Xf n j k)) n) n
  sumX n = trans (xs-comm (λ i j → xs (λ k → bx (Xf i j k) (Xf (suc i) j k)) n) n n)
    (xs-congr (λ j → xs (λ i → xs (λ k → bx (Xf i j k) (Xf (suc i) j k)) n) n) (λ j → xs (λ k → bx (Xf 0 j k) (Xf n j k)) n) n
      (λ j _ → trans (xs-comm (λ i k → bx (Xf i j k) (Xf (suc i) j k)) n n)
        (xs-congr (λ k → xs (λ i → bx (Xf i j k) (Xf (suc i) j k)) n) (λ k → bx (Xf 0 j k) (Xf n j k)) n
          (λ k _ → xs-tele (λ i → Xf i j k) n))))

  -- Only the six faces of the big cube are left.
  total3 : (n : ℕ) → xs3 cube n ≡
    bx (xs (λ j → xs (λ k → bx (Xf 0 j k) (Xf n j k)) n) n)
       (bx (xs (λ i → xs (λ k → bx (Yf i 0 k) (Yf i n k)) n) n) (xs (λ i → xs (λ j → bx (Zf i j 0) (Zf i j n)) n) n))
  total3 n =
    trans (xs-congr (λ i → xs (λ j → xs (λ k → cube i j k) n) n)
                    (λ i → xs (λ j → xs (λ k → bx (bx (Xf i j k) (Xf (suc i) j k))
                                     (bx (bx (Yf i j k) (Yf i (suc j) k)) (bx (Zf i j k) (Zf i j (suc k))))) n) n) n
             (λ i _ → xs-congr (λ j → xs (λ k → cube i j k) n)
                               (λ j → xs (λ k → bx (bx (Xf i j k) (Xf (suc i) j k))
                                     (bx (bx (Yf i j k) (Yf i (suc j) k)) (bx (Zf i j k) (Zf i j (suc k))))) n) n
               (λ j _ → xs-congr (λ k → cube i j k)
                                 (λ k → bx (bx (Xf i j k) (Xf (suc i) j k))
                                     (bx (bx (Yf i j k) (Yf i (suc j) k)) (bx (Zf i j k) (Zf i j (suc k))))) n
                 (λ k _ → cube-eq i j k))))
    (trans (xs3-bx (λ i j k → bx (Xf i j k) (Xf (suc i) j k))
                   (λ i j k → bx (bx (Yf i j k) (Yf i (suc j) k)) (bx (Zf i j k) (Zf i j (suc k)))) n)
    (cong₂ bx (sumX n)
      (trans (xs3-bx (λ i j k → bx (Yf i j k) (Yf i (suc j) k)) (λ i j k → bx (Zf i j k) (Zf i j (suc k))) n)
        (cong₂ bx (sumY n) (sumZ n)))))

  -- The boundary conditions of Sperner's lemma on the cube.
  record Boundary3 (n : ℕ) : Set where
    field
      x0 : (j k : ℕ) → j ≤ n → k ≤ n → ¬ (L 0 j k ≡ a1)
      xn : (j k : ℕ) → j ≤ n → k ≤ n → ¬ (L n j k ≡ a0)
      y0 : (i k : ℕ) → i ≤ n → k ≤ n → ¬ (L i 0 k ≡ a2)
      yn0 : (i k : ℕ) → i ≤ n → k ≤ n → ¬ (L i n k ≡ a0)
      yn1 : (i k : ℕ) → i ≤ n → k ≤ n → ¬ (L i n k ≡ a1)
      z0 : (i j : ℕ) → i ≤ n → j ≤ n → ¬ (L i j 0 ≡ a3)
      zn : (i j : ℕ) → i ≤ n → j ≤ n → L i j n ≡ a3

  -- The bottom face, as a square grid of three labels.
  bot : ℕ → ℕ → Lab
  bot i j = cv (L i j 0)

  module _ {n : ℕ} (hB : Boundary3 n) where
    open Boundary3 hB

    faceX0 : {j k : ℕ} → suc j ≤ n → suc k ≤ n → Xf 0 j k ≡ false
    faceX0 {j} {k} hj hk = cong₂ bx
      (f3-no1 (L 0 j k) (L 0 (suc j) k) (L 0 (suc j) (suc k)) (x0 j k (≤-pred hj) (≤-pred hk)) (x0 (suc j) k hj (≤-pred hk)) (x0 (suc j) (suc k) hj hk))
      (f3-no1 (L 0 j k) (L 0 j (suc k)) (L 0 (suc j) (suc k)) (x0 j k (≤-pred hj) (≤-pred hk)) (x0 j (suc k) (≤-pred hj) hk) (x0 (suc j) (suc k) hj hk))

    faceXn : {j k : ℕ} → suc j ≤ n → suc k ≤ n → Xf n j k ≡ false
    faceXn {j} {k} hj hk = cong₂ bx
      (f3-no0 (L n j k) (L n (suc j) k) (L n (suc j) (suc k)) (xn j k (≤-pred hj) (≤-pred hk)) (xn (suc j) k hj (≤-pred hk)) (xn (suc j) (suc k) hj hk))
      (f3-no0 (L n j k) (L n j (suc k)) (L n (suc j) (suc k)) (xn j k (≤-pred hj) (≤-pred hk)) (xn j (suc k) (≤-pred hj) hk) (xn (suc j) (suc k) hj hk))

    faceY0 : {i k : ℕ} → suc i ≤ n → suc k ≤ n → Yf i 0 k ≡ false
    faceY0 {i} {k} hi hk = cong₂ bx
      (f3-no2 (L i 0 k) (L (suc i) 0 k) (L (suc i) 0 (suc k)) (y0 i k (≤-pred hi) (≤-pred hk)) (y0 (suc i) k hi (≤-pred hk)) (y0 (suc i) (suc k) hi hk))
      (f3-no2 (L i 0 k) (L i 0 (suc k)) (L (suc i) 0 (suc k)) (y0 i k (≤-pred hi) (≤-pred hk)) (y0 i (suc k) (≤-pred hi) hk) (y0 (suc i) (suc k) hi hk))

    faceYn : {i k : ℕ} → suc i ≤ n → suc k ≤ n → Yf i n k ≡ false
    faceYn {i} {k} hi hk = cong₂ bx
      (f3-no0 (L i n k) (L (suc i) n k) (L (suc i) n (suc k)) (yn0 i k (≤-pred hi) (≤-pred hk)) (yn0 (suc i) k hi (≤-pred hk)) (yn0 (suc i) (suc k) hi hk))
      (f3-no0 (L i n k) (L i n (suc k)) (L (suc i) n (suc k)) (yn0 i k (≤-pred hi) (≤-pred hk)) (yn0 i (suc k) (≤-pred hi) hk) (yn0 (suc i) (suc k) hi hk))

    faceZn : {i j : ℕ} → suc i ≤ n → suc j ≤ n → Zf i j n ≡ false
    faceZn {i} {j} hi hj = cong₂ bx
      (f3-a3 (L i j n) (L (suc i) j n) (L (suc i) (suc j) n) (zn i j (≤-pred hi) (≤-pred hj)))
      (f3-a3 (L i j n) (L i (suc j) n) (L (suc i) (suc j) n) (zn i j (≤-pred hi) (≤-pred hj)))

    faceZ0 : {i j : ℕ} → suc i ≤ n → suc j ≤ n → Zf i j 0 ≡ Grid.cell bot i j
    faceZ0 {i} {j} hi hj = cong₂ bx
      (f3-full (L i j 0) (L (suc i) j 0) (L (suc i) (suc j) 0) (z0 i j (≤-pred hi) (≤-pred hj)) (z0 (suc i) j hi (≤-pred hj)) (z0 (suc i) (suc j) hi hj))
      (f3-full (L i j 0) (L i (suc j) 0) (L (suc i) (suc j) 0) (z0 i j (≤-pred hi) (≤-pred hj)) (z0 i (suc j) (≤-pred hi) hj) (z0 (suc i) (suc j) hi hj))

    -- The bottom face satisfies the conditions of Sperner's lemma on the square.
    bot-boundary : Grid.Boundary bot n
    bot-boundary = record
      { bottom = λ i hi → cv-ne2 (L i 0 0) (y0 i 0 hi z≤n) (z0 i 0 hi z≤n)
      ; corner0 = cv-is0 (L 0 0 0) (x0 0 0 z≤n z≤n) (y0 0 0 z≤n z≤n) (z0 0 0 z≤n z≤n)
      ; corner1 = cv-is1 (L n 0 0) (xn 0 0 z≤n z≤n) (y0 n 0 ≤-refl z≤n) (z0 n 0 ≤-refl z≤n)
      ; left = λ j hj → cv-ne1 (L 0 j 0) (x0 j 0 hj z≤n)
      ; right = λ j hj → cv-ne0 (L n j 0) (xn j 0 hj z≤n)
      ; top = λ i hi → cv-is2 (L i n 0) (yn0 i 0 hi z≤n) (yn1 i 0 hi z≤n) (z0 i n hi ≤-refl)
      }

    -- The parity of fully labelled tetrahedra is odd.
    odd-full3 : xs3 cube n ≡ true
    odd-full3 =
      trans (total3 n)
      (trans (cong₂ bx hx (cong₂ bx hy hz))
      (trans (bx-fl (bx false C)) (trans (bx-fl C) (Grid.odd-full bot bot-boundary))))
      where
      C : Bool
      C = xs (λ i → xs (λ j → Grid.cell bot i j) n) n
      hx : xs (λ j → xs (λ k → bx (Xf 0 j k) (Xf n j k)) n) n ≡ false
      hx = xs-false (λ j → xs (λ k → bx (Xf 0 j k) (Xf n j k)) n) n
        (λ j hj → xs-false (λ k → bx (Xf 0 j k) (Xf n j k)) n (λ k hk → cong₂ bx (faceX0 hj hk) (faceXn hj hk)))
      hy : xs (λ i → xs (λ k → bx (Yf i 0 k) (Yf i n k)) n) n ≡ false
      hy = xs-false (λ i → xs (λ k → bx (Yf i 0 k) (Yf i n k)) n) n
        (λ i hi → xs-false (λ k → bx (Yf i 0 k) (Yf i n k)) n (λ k hk → cong₂ bx (faceY0 hi hk) (faceYn hi hk)))
      hz : xs (λ i → xs (λ j → bx (Zf i j 0) (Zf i j n)) n) n ≡ C
      hz = xs-congr (λ i → xs (λ j → bx (Zf i j 0) (Zf i j n)) n) (λ i → xs (λ j → Grid.cell bot i j) n) n
        (λ i hi → xs-congr (λ j → bx (Zf i j 0) (Zf i j n)) (λ j → Grid.cell bot i j) n
          (λ j hj → trans (cong₂ bx (faceZ0 hi hj) (faceZn hi hj)) (bx-false (Grid.cell bot i j))))

  find3I : ℕ → ℕ
  find3I n = search (λ i → xs (λ j → xs (λ k → cube i j k) n) n) n
  find3J : ℕ → ℕ
  find3J n = search (λ j → xs (λ k → cube (find3I n) j k) n) n
  find3K : ℕ → ℕ
  find3K n = search (λ k → cube (find3I n) (find3J n) k) n

  -- One of the six Kuhn tetrahedra of cube (I, J, K) is fully labelled.
  Six : ℕ → ℕ → ℕ → Set
  Six I J K = (tXYZ I J K ≡ true) ⊎ ((tXZY I J K ≡ true) ⊎ ((tYXZ I J K ≡ true) ⊎
    ((tYZX I J K ≡ true) ⊎ ((tZXY I J K ≡ true) ⊎ (tZYX I J K ≡ true)))))

  -- Sperner's lemma on the cube, with the tetrahedron computed.
  sperner3 : {n : ℕ} → Boundary3 n →
    (suc (find3I n) ≤ n) × (suc (find3J n) ≤ n) × (suc (find3K n) ≤ n) × Six (find3I n) (find3J n) (find3K n)
  sperner3 {n} hB = fst si , fst sj , fst sk ,
    six-true (tXYZ I J K) (tXZY I J K) (tYXZ I J K) (tYZX I J K) (tZXY I J K) (tZYX I J K) (snd sk)
    where
    si = search-spec (λ i → xs (λ j → xs (λ k → cube i j k) n) n) n (odd-full3 hB)
    sj = search-spec (λ j → xs (λ k → cube (find3I n) j k) n) n (snd si)
    sk = search-spec (λ k → cube (find3I n) (find3J n) k) n (snd sj)
    I = find3I n
    J = find3J n
    K = find3K n

