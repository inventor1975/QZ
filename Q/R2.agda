-- Q.R2 — Q(√2): the numbers a + b·√2 with a, b canonical rationals, as an ordered field of the kernel; CHSH computed.
-- Twin of research/qz/QZ16.lean (Logik1, 2026-11-28). r2 = Q.Ext2's extension of qOF (two has no root there:
-- Q.Sqrt2.no-sqrt2), not trivial; r2Inv, r2mm; decE2; r2Lat, r2Born: Q.GS over it — the lattice of ALL symmetric
-- projections with entries in Q(√2), every dimension, the Born weight a probability of layer 3 on it. sq2: √2·√2 = 2.
-- CHSH at its optimal directions (tan(π/8) = −1 + √2), state (1,0,0,1), ψᵀψ = 2: "the outcomes agree" weighs
-- 1 + ½√2 for three pairs of directions and 1 − ½√2 for the fourth; each event is a projection (chsh-proj: two
-- orthogonal rays, Q.Ray.frame2-isP); chsh-S: S·ψᵀψ = 4√2, S = 2√2; chsh-above: 4 ≤ 4√2 and not 4√2 ≤ 4.
-- Computed values are checked as Booleans inside `opaque unfolding normI mk'` and read back by eqE2-sound.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.R2 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Decide using (isYes)
open import VR.Numbers.RationalsOp using (qle-dec)
open import Q.Bridge using (NLat)
import Q.Range
open import Q.OF using (OF; module OFL)
open import Q.Canon using (QC; normI; mk'; val)
open import Q.RatQ using (qOF; czero; cone; cadd; cmul; frac; decEqC; qOF-nontrivial; _≼_; w≼)
open _≼_
open import Q.Born using (MinMax; NoDup; matAdd; matOne; matAlg; scale; module WithL)
open import Q.Proj using (module Theory)
open import Q.Ray using (ray; ip; frame2-isP)
open import Q.GS using (Inv; module Steps)
open import Q.QLat using (qInv)
open import Q.Qubit using (eqQ; eqQ-sound)
open import Q.Sqrt2 using (no-sqrt2)
open import Q.Ext2

-- the order of the rationals is decidable
dleQ : (x y : QC) → Dec (OF.le qOF x y)
dleQ x y = go (qle-dec (val x) (val y))
  where
  go : Dec _ → Dec (OF.le qOF x y)
  go (yes h) = yes (w≼ h)
  go (no n) = no (λ h → n (u≼ h))

-- two has no root among the rationals (Logik2)
-- (stated through equalities whose two sides have the same head: comparing `two qOF` with `cadd cone cone`
-- directly makes the conversion checker unfold VR's rationals — MEASURED 125 s against 0.2 s)
nrQ : NoRoot2 qOF
nrQ x y h = no-sqrt2 x y (trans h e3)
  where
  e1 : OF.one qOF ≡ cone
  e1 = refl
  e2 : two qOF ≡ cadd cone cone
  e2 = cong₂ cadd {OF.one qOF} {cone} {OF.one qOF} {cone} e1 e1
  e3 : cmul (two qOF) (OF.mul qOF y y) ≡ cmul (cadd cone cone) (cmul y y)
  e3 = cong₂ cmul {two qOF} {cadd cone cone} {OF.mul qOF y y} {cmul y y} e2 refl

module W = WithDec qOF dleQ

-- Q(√2)
r2 : OF (E2 QC)
r2 = W.ext2OF nrQ

decE2 : (p q : E2 QC) → Dec (p ≡ q)
decE2 p q = go (decEqC (fst p) (fst q)) (decEqC (snd p) (snd q))
  where
  go : Dec (fst p ≡ fst q) → Dec (snd p ≡ snd q) → Dec (p ≡ q)
  go (no h) _ = no (λ e → h (cong fst e))
  go (yes ha) (no h) = no (λ e → h (cong snd e))
  go (yes ha) (yes hb) = yes (ext2 qOF ha hb)

r2-nontrivial : ¬ (OF.zer r2 ≡ OF.one r2)
r2-nontrivial e = qOF-nontrivial (cong fst e)

r2Inv : Inv r2
r2Inv = W.WithInv.ext2Inv qInv nrQ

r2mm : MinMax r2
r2mm = W.ext2MinMax nrQ

-- the lattice of all symmetric projections over Q(√2)
r2Lat : (l : List ℕ) (hn : NoDup r2 l) → NLat (Steps.Proj r2 r2Inv l hn)
r2Lat l hn = Steps.projLat r2 r2Inv l hn

-- THE BORN WEIGHT OVER Q(√2) IS A PROBABILITY OF LAYER 3, in every dimension
r2Born : (l : List ℕ) (hn : NoDup r2 l) (ψ : ℕ → E2 QC) → Q.Range.Range.Prob (r2Lat l hn) (scale r2 r2mm (WithL.N r2 l hn r2mm ψ))
r2Born l hn ψ = Steps.born-prob-all r2 r2Inv l hn r2mm ψ

-- ── numbers ──
-- a rational as a number of Q(√2)
rat : QC → E2 QC
rat x = x , czero

root2 two2 : E2 QC
root2 = czero , cone
two2 = rat (frac 2 false 0)

eqE2 : E2 QC → E2 QC → Bool
eqE2 p q = eqQ (fst p) (fst q) && eqQ (snd p) (snd q)

and-l : (a b : Bool) → (a && b) ≡ true → a ≡ true
and-l true b h = refl
and-l false b ()

and-r : (a b : Bool) → (a && b) ≡ true → b ≡ true
and-r true b h = h
and-r false b ()

eqE2-sound : (p q : E2 QC) → eqE2 p q ≡ true → p ≡ q
eqE2-sound p q h = cong₂ _,_ (eqQ-sound (fst p) (fst q) (and-l _ _ h)) (eqQ-sound (snd p) (snd q) (and-r _ _ h))

yes-of : {A : Set} (d : Dec A) → isYes d ≡ true → A
yes-of (yes a) _ = a
yes-of (no _) ()

no-of : {A : Set} (d : Dec A) → isYes d ≡ false → ¬ A
no-of (yes _) ()
no-of (no n) _ = n

-- ── CHSH ──
l4 : List ℕ
l4 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

nd4 : NoDup r2 l4
nd4 = (λ { (there (there (there ()))) }) , (λ { (there (there ())) }) , (λ { (there ()) }) , (λ ()) , tt

v4 : E2 QC → E2 QC → E2 QC → E2 QC → ℕ → E2 QC
v4 a b c d zero = a
v4 a b c d (suc zero) = b
v4 a b c d (suc (suc zero)) = c
v4 a b c d (suc (suc (suc _))) = d

z u t8 nt8 : E2 QC
z = OF.zer r2
u = OF.one r2
-- tan(π/8) = −1 + √2
t8 = frac 1 true 0 , cone
nt8 = OF.neg r2 t8

-- the state |00⟩ + |11⟩, not normalised
phi : ℕ → E2 QC
phi = v4 u z z u

-- "the outcomes agree", as the sum of the rays of two orthogonal vectors with the inverses of their squared lengths
agree : E2 QC → (ℕ → E2 QC) → E2 QC → (ℕ → E2 QC) → ℕ → ℕ → E2 QC
agree c1 w1 c2 w2 = matAdd r2 (ray r2 c1 w1) (ray r2 c2 w2)

-- 1/(1 + t²) = ½ + ¼√2
c8 chalf cquarter c2 : E2 QC
c8 = frac 1 false 1 , frac 1 false 3
chalf = rat (frac 1 false 1)
cquarter = rat (frac 1 false 3)
c2 = OF.mul r2 chalf c8

-- the four events: Alice at 0 or π/2, Bob at π/4 or −π/4 (half-angle vectors, as in the judge's test)
w-ab1 w-ab2 w-ab'1 w-ab'2 w-a'b1 w-a'b2 w-a'b'1 w-a'b'2 : ℕ → E2 QC
w-ab1 = v4 u t8 z z
w-ab2 = v4 z z nt8 u
w-ab'1 = v4 u nt8 z z
w-ab'2 = v4 z z t8 u
w-a'b1 = v4 u t8 u t8
w-a'b2 = v4 t8 (OF.neg r2 u) nt8 u
w-a'b'1 = v4 u nt8 u nt8
w-a'b'2 = v4 nt8 (OF.neg r2 u) t8 u

Pab Pab' Pa'b Pa'b' : ℕ → ℕ → E2 QC
Pab = agree c8 w-ab1 c8 w-ab2
Pab' = agree c8 w-ab'1 c8 w-ab'2
Pa'b = agree c2 w-a'b1 c2 w-a'b2
Pa'b' = agree c2 w-a'b'1 c2 w-a'b'2

-- 1 + ½√2 and 1 − ½√2
wHi wLo four r4 : E2 QC
wHi = cone , frac 1 false 1
wLo = cone , frac 1 true 1
four = rat (frac 4 false 0)
r4 = czero , frac 4 false 0

-- the correlation times ψᵀψ: (agree) − (differ) = 2w − ψᵀψ
corr : E2 QC → E2 QC
corr w = OF.add r2 (OF.add r2 w w) (OF.neg r2 two2)

sS : E2 QC
sS = OF.add r2 (OF.add r2 (corr wHi) (corr wHi)) (OF.add r2 (corr wHi) (OF.neg r2 (corr wLo)))

-- THE VALUES, COMPUTED (the canonical representatives evaluated here only)
opaque
  unfolding normI mk'

  b-sq2 : eqE2 (OF.mul r2 root2 root2) two2 ≡ true
  b-sq2 = refl

  b-norm : eqE2 (OFL.qf r2 l4 (matOne r2) phi) two2 ≡ true
  b-norm = refl

  b-ab : eqE2 (OFL.qf r2 l4 Pab phi) wHi ≡ true
  b-ab = refl

  b-ab' : eqE2 (OFL.qf r2 l4 Pab' phi) wHi ≡ true
  b-ab' = refl

  b-a'b : eqE2 (OFL.qf r2 l4 Pa'b phi) wHi ≡ true
  b-a'b = refl

  b-a'b' : eqE2 (OFL.qf r2 l4 Pa'b' phi) wLo ≡ true
  b-a'b' = refl

  b-u1 : eqE2 (OF.mul r2 c8 (ip r2 l4 w-ab1 w-ab1)) (OF.one r2) ≡ true
  b-u1 = refl
  b-u2 : eqE2 (OF.mul r2 c8 (ip r2 l4 w-ab2 w-ab2)) (OF.one r2) ≡ true
  b-u2 = refl
  b-u3 : eqE2 (OF.mul r2 c8 (ip r2 l4 w-ab'1 w-ab'1)) (OF.one r2) ≡ true
  b-u3 = refl
  b-u4 : eqE2 (OF.mul r2 c8 (ip r2 l4 w-ab'2 w-ab'2)) (OF.one r2) ≡ true
  b-u4 = refl
  b-u5 : eqE2 (OF.mul r2 c2 (ip r2 l4 w-a'b1 w-a'b1)) (OF.one r2) ≡ true
  b-u5 = refl
  b-u6 : eqE2 (OF.mul r2 c2 (ip r2 l4 w-a'b2 w-a'b2)) (OF.one r2) ≡ true
  b-u6 = refl
  b-u7 : eqE2 (OF.mul r2 c2 (ip r2 l4 w-a'b'1 w-a'b'1)) (OF.one r2) ≡ true
  b-u7 = refl
  b-u8 : eqE2 (OF.mul r2 c2 (ip r2 l4 w-a'b'2 w-a'b'2)) (OF.one r2) ≡ true
  b-u8 = refl

  b-o1 : eqE2 (ip r2 l4 w-ab1 w-ab2) (OF.zer r2) ≡ true
  b-o1 = refl
  b-o2 : eqE2 (ip r2 l4 w-ab'1 w-ab'2) (OF.zer r2) ≡ true
  b-o2 = refl
  b-o3 : eqE2 (ip r2 l4 w-a'b1 w-a'b2) (OF.zer r2) ≡ true
  b-o3 = refl
  b-o4 : eqE2 (ip r2 l4 w-a'b'1 w-a'b'2) (OF.zer r2) ≡ true
  b-o4 = refl

  b-S : eqE2 sS r4 ≡ true
  b-S = refl

  b-above : isYes (W.posDec (eadd qOF r4 (eneg qOF four))) ≡ true
  b-above = refl

  b-not-below : isYes (W.posDec (eadd qOF four (eneg qOF r4))) ≡ false
  b-not-below = refl

  -- the bound is passed: inside the block too (outside it, with mk' closed, the checker tries to reduce
  -- `yes-of (posDec …) …` — MEASURED > 600 s against seconds)
  -- above the classical bound: 2·ψᵀψ = 4 ≤ 4√2, and not 4√2 ≤ 4
  pos-yes : (p : E2 QC) → isYes (W.posDec p) ≡ true → Pos qOF p
  pos-yes p h = yes-of (W.posDec p) h

  pos-no : (p : E2 QC) → isYes (W.posDec p) ≡ false → ¬ Pos qOF p
  pos-no p h = no-of (W.posDec p) h

  chsh-above : OF.le r2 four r4 × ¬ OF.le r2 r4 four
  chsh-above = pos-yes (eadd qOF r4 (eneg qOF four)) b-above , pos-no (eadd qOF four (eneg qOF r4)) b-not-below


-- √2·√2 = 2
sq2 : OF.mul r2 root2 root2 ≡ two2
sq2 = eqE2-sound (OF.mul r2 root2 root2) two2 b-sq2

chsh-norm : OFL.qf r2 l4 (matOne r2) phi ≡ two2
chsh-norm = eqE2-sound (OFL.qf r2 l4 (matOne r2) phi) two2 b-norm

chsh-ab : OFL.qf r2 l4 Pab phi ≡ wHi
chsh-ab = eqE2-sound (OFL.qf r2 l4 Pab phi) wHi b-ab

chsh-ab' : OFL.qf r2 l4 Pab' phi ≡ wHi
chsh-ab' = eqE2-sound (OFL.qf r2 l4 Pab' phi) wHi b-ab'

chsh-a'b : OFL.qf r2 l4 Pa'b phi ≡ wHi
chsh-a'b = eqE2-sound (OFL.qf r2 l4 Pa'b phi) wHi b-a'b

chsh-a'b' : OFL.qf r2 l4 Pa'b' phi ≡ wLo
chsh-a'b' = eqE2-sound (OFL.qf r2 l4 Pa'b' phi) wLo b-a'b'

-- S·ψᵀψ = 4√2: S = 2√2
chsh-S : sS ≡ r4
chsh-S = eqE2-sound sS r4 b-S

un : (c : E2 QC) (w : ℕ → E2 QC) → eqE2 (OF.mul r2 c (ip r2 l4 w w)) (OF.one r2) ≡ true → OF.mul r2 c (ip r2 l4 w w) ≡ OF.one r2
un c w h = eqE2-sound (OF.mul r2 c (ip r2 l4 w w)) (OF.one r2) h

orth : (w w' : ℕ → E2 QC) → eqE2 (ip r2 l4 w w') (OF.zer r2) ≡ true → ip r2 l4 w w' ≡ OF.zer r2
orth w w' h = eqE2-sound (ip r2 l4 w w') (OF.zer r2) h

-- SO THE FOUR EVENTS ARE PROJECTIONS (Q.Ray: the sum of the rays of two orthogonal vectors). Stated in
-- frame2-isP's own form, which is Pab, Pab', Pa'b, Pa'b' by definition (`agree`); a subst to the names costs
-- > 600 s outside the opaque block and > 8 GB inside it — MEASURED — so the statement keeps the unfolded form.
chsh-proj : Theory.IsP (matAlg r2 l4 nd4) (matAdd r2 (ray r2 c8 w-ab1) (ray r2 c8 w-ab2)) ×
  Theory.IsP (matAlg r2 l4 nd4) (matAdd r2 (ray r2 c8 w-ab'1) (ray r2 c8 w-ab'2)) ×
  Theory.IsP (matAlg r2 l4 nd4) (matAdd r2 (ray r2 c2 w-a'b1) (ray r2 c2 w-a'b2)) ×
  Theory.IsP (matAlg r2 l4 nd4) (matAdd r2 (ray r2 c2 w-a'b'1) (ray r2 c2 w-a'b'2))
chsh-proj =
  frame2-isP r2 l4 nd4 c8 c8 w-ab1 w-ab2 (un c8 w-ab1 b-u1) (un c8 w-ab2 b-u2) (orth w-ab1 w-ab2 b-o1) ,
  frame2-isP r2 l4 nd4 c8 c8 w-ab'1 w-ab'2 (un c8 w-ab'1 b-u3) (un c8 w-ab'2 b-u4) (orth w-ab'1 w-ab'2 b-o2) ,
  frame2-isP r2 l4 nd4 c2 c2 w-a'b1 w-a'b2 (un c2 w-a'b1 b-u5) (un c2 w-a'b2 b-u6) (orth w-a'b1 w-a'b2 b-o3) ,
  frame2-isP r2 l4 nd4 c2 c2 w-a'b'1 w-a'b'2 (un c2 w-a'b'1 b-u7) (un c2 w-a'b'2 b-u8) (orth w-a'b'1 w-a'b'2 b-o4)
