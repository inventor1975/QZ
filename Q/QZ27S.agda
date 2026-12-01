-- Q.QZ27S — the stabilizer verdict in the kernel's own lattice, from checks on bit-rows. Twin of
-- ../ZTL/lean/QZ27S.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
-- The glue of Q.QZ27A (the algebra), Q.QZ27P (Pauli strings as matrices) and the kernel's lattice of all symmetric
-- projections (Q.GS.Steps.projLat) in dimension 2·2^n:
--   mem, has-mem        every Hermitian string is a member: the projection (1 + M)/2 of its matrix
--   fix-of-le, fix-mul', le-of-has    below a member ↔ fixed by its matrix; products of fixing matrices fix
--   Cells.same-has, same-reads        the member "these answers agree" has the product for its matrix, and reads as parity
--   mul-str, neg-str, comm-str        strings on the index list l
--   Cells.verdict-true / verdict-false   s ≤ the lattice value of the kernel's formula, from a Boolean check impOn
-- Nothing of size 2^n is computed. Differences from Lean, said: implicit arguments that sit only under meq / IsOp are
-- explicit; `subst hl` (Lean) is `subst` on the statement (l is a module parameter); the parts that need the questions
-- of a context are in the module Cells (ps, hq). Written with AI (Logik2).
module Q.QZ27S where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import ZTL.Formula using (Fm)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra; mat-assoc)
open import Q.Bridge using (NLat)
import Q.Bridge
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27B using (dbl; dbl-nodup)
open import Q.QZ27A using (IsOp; fix-l; fix-r; fix-mul; fix-mul-r; Qs; W; W-comm; W-le-chk; impOn; tv; module Lat)
open import Q.QZ27P using (Ltr; idx; fstS; sndS; mulS; sgnS; swapS; yS; Rf; R-neg; R-mul; R-comm; R-sym; R-sq; module Proj2)

-- [0, 1] has no repeats
nd01 : {α : Set} (F : OF α) → NoDup F (0 ∷ 1 ∷ [])
nd01 F = (λ { (there ()) }) , ((λ ()) , tt)

-- the index list of a string has no repeats
idx-nodup : {α : Set} (F : OF α) (Ls : List Ltr) → NoDup F (idx Ls)
idx-nodup F [] = nd01 F
idx-nodup F (_ ∷ Ls) = dbl-nodup F (idx Ls) (idx-nodup F Ls)

module St {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  open OF F renaming (neg to fneg)
  open Steps F I l hn using (Proj; projLat; projRep; proj-closed)
  open Proj2 F I l hn h1 using (Pm; P-good; P-double; dbl-ng; isOp-double; le-of-fix; same-double; dbl-cancel)

  R : Alg (Mat F)
  R = matAlg F l hn
  hA : Algebra.Assoc R
  hA = mat-assoc F l hn
  open Theory R using (Le; le-congr)
  open Algebra R using (Cm; cm-congr)
  open NLat projLat public using () renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng; le-trans to lle-trans)
  open Q.Bridge.Bridge projLat public using (qe)
  module LA = Lat R projLat

  -- the member z is the projection of the ±1 matrix G: z + z = 1 + G
  Has : Proj → Mat F → Set
  Has z G = meq F l (matAdd F (fst z) (fst z)) (matAdd F (matOne F) G)

  -- v is fixed by G from both sides
  Fix : Mat F → Mat F → Set
  Fix v G = meq F l (matMul F l G v) v × meq F l (matMul F l v G) v

  negM : Mat F → Mat F
  negM G i j = fneg (G i j)

  -- THE MEMBER OF A HERMITIAN STRING: sign a, letters Ls (the phase's low bit is the parity of its Y's)
  mem : (a : Bool) (Ls : List Ltr) → idx Ls ≡ l → Proj
  mem a Ls hl = Pm M , P-good {M} (subst (λ L → symM F L M) hl (R-sym F I a Ls))
      (subst (λ L → meq F L (matMul F L M M) (matOne F)) hl (R-sq F I a Ls))
    where
    M = Rf F I a (yS Ls) Ls

  has-mem : (a : Bool) (Ls : List Ltr) (hl : idx Ls ≡ l) → Has (mem a Ls hl) (Rf F I a (yS Ls) Ls)
  has-mem a Ls hl = P-double (Rf F I a (yS Ls) Ls)

  has-neg : {z : Proj} {G : Mat F} → Has z G → Has (lng z) (negM G)
  has-neg h i j hi hj = dbl-ng (h i j hi hj)

  has-congr : {z : Proj} {G G' : Mat F} → Has z G → meq F l G G' → Has z G'
  has-congr h e i j hi hj = trans (h i j hi hj) (cong (add (matOne F i j)) (e i j hi hj))

  -- below a member → fixed by its matrix
  fix-of-le : {s z : Proj} {G : Mat F} → Has z G → s ≤L z → Fix (fst s) G
  fix-of-le {s} {z} {G} h hs = fix-l R {G} {fst z} {fst s} (isOp-double {fst z} {G} h) hs ,
    fix-r R {G} {fst z} {fst s} (isOp-double {fst z} {G} h) hs

  fix-mul' : {v G H : Mat F} → Fix v G → Fix v H → Fix v (matMul F l G H)
  fix-mul' {v} {G} {H} a b = fix-mul R hA {G} {H} {v} (fst a) (fst b) , fix-mul-r R hA {G} {H} {v} (snd a) (snd b)

  fix-congr : {v G G' : Mat F} → Fix v G → meq F l G G' → Fix v G'
  fix-congr {v} a e =
    Alg.≈-trans R (Alg.mul-congr R (Alg.≈-sym R e) (Alg.≈-refl R v)) (fst a) ,
    Alg.≈-trans R (Alg.mul-congr R (Alg.≈-refl R v) (Alg.≈-sym R e)) (snd a)

  -- fixed by a member's matrix → below the member
  le-of-has : {s z : Proj} {G : Mat F} → Has z G → Fix (fst s) G → s ≤L z
  le-of-has {s} {z} {G} h f = le-of-fix {fst s} {fst z} {G} h (fst f) (snd f)

  -- two members with the same matrix are the same projection
  has-unique : {z z' : Proj} {G : Mat F} → Has z G → Has z' G → meq F l (fst z) (fst z')
  has-unique {z} {z'} h h' i j hi hj = dbl-cancel {fst z i j} {fst z' i j} (trans (h i j hi hj) (sym (h' i j hi hj)))

  -- ═══ strings: products, signs, commutation - on the index list l ═══

  mul-str : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) → idx (fstS Zs) ≡ l →
    meq F l (matMul F l (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs)))
      (Rf F I (Q.QZ27A.bx (Q.QZ27A.bx (Q.QZ27A.bx a a') (b && b')) (sgnS Zs)) (Q.QZ27A.bx b b') (mulS Zs))
  mul-str a b a' b' Zs hl = subst (λ L → meq F L (matMul F L (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs)))
      (Rf F I (Q.QZ27A.bx (Q.QZ27A.bx (Q.QZ27A.bx a a') (b && b')) (sgnS Zs)) (Q.QZ27A.bx b b') (mulS Zs))) hl
    (λ i j hi hj → R-mul F I a b a' b' Zs i j hi hj)

  neg-str : (a b : Bool) (Ls : List Ltr) → idx Ls ≡ l → meq F l (negM (Rf F I a b Ls)) (Rf F I (not a) b Ls)
  neg-str a b Ls hl = subst (λ L → meq F L (negM (Rf F I a b Ls)) (Rf F I (not a) b Ls)) hl
    (λ i j hi hj → R-neg F I a b Ls i j hi hj)

  comm-str : (a b a' b' : Bool) (Zs : List (Ltr × Ltr)) → idx (fstS Zs) ≡ l → sgnS Zs ≡ sgnS (swapS Zs) →
    meq F l (matMul F l (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs))) (matMul F l (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs)))
  comm-str a b a' b' Zs hl hc = subst (λ L → meq F L (matMul F L (Rf F I a b (fstS Zs)) (Rf F I a' b' (sndS Zs)))
      (matMul F L (Rf F I a' b' (sndS Zs)) (Rf F I a b (fstS Zs)))) hl
    (λ i j hi hj → R-comm F I a b a' b' Zs hc i j hi hj)

  -- ═══ the questions of one context ═══
  module Cells (ps : List (Mat F)) (hq : Qs R ps) where
    open LA.Cells hA projRep proj-closed ps hq public

    -- THE MEMBER "x AND y AGREE" IS THE PROJECTION OF THE PRODUCT OF THEIR MATRICES
    same-has : (x y : Proj) {G H : Mat F} (f g : List Bool → Bool) → Has x G → Reads x f → Has y H → Reads y g →
      Has (LA.same x y) (matMul F l G H)
    same-has x y {G} {H} f g hx rx hy ry i j hi hj =
      trans (cong₂ add (e i j hi hj) (e i j hi hj)) (same-double {fst x} {fst y} {G} {H} hx hy i j hi hj)
      where
      c : Cm (fst x) (fst y)
      c = cm-congr (Alg.≈-sym R rx) (Alg.≈-sym R ry) (W-comm R hA ps f g hq)
      e = LA.e-same hA projRep proj-closed x y c

    -- … and it reads as "the two signs agree"
    same-reads : (x y : Proj) (f g : List Bool → Bool) → Reads x f → Reads y g →
      Reads (LA.same x y) (λ bs → (f bs && g bs) || (not (f bs) && not (g bs)))
    same-reads x y f g rx ry = reads-join (lmeet x y) (lmeet (lng x) (lng y)) (λ bs → f bs && g bs)
      (λ bs → not (f bs) && not (g bs)) (reads-meet x y f g rx ry)
      (reads-meet (lng x) (lng y) (λ bs → not (f bs)) (λ bs → not (g bs)) (reads-neg x f rx) (reads-neg y g ry))

    -- a member whose matrix is MINUS the matrix of a member that reads as f, reads as "not f"
    reads-flip : (x y : Proj) {G : Mat F} (f : List Bool → Bool) → Has x G → Reads x f → Has y (negM G) →
      Reads y (λ bs → not (f bs))
    reads-flip x y {G} f hx rx hy = Alg.≈-trans R (has-unique {y} {lng x} {negM G} hy (has-neg {x} {G} hx)) (reads-neg x f rx)

    -- TRUE IN THE LATTICE. s below a member z that reads as χ, and on every row of signs χ → the claim
    verdict-true : (val : ℕ → Proj) (ix : ℕ → ℕ × Bool) (φ : Fm) → Tied val ix φ → (s z : Proj) (χ : List Bool → Bool) →
      s ≤L z → Reads z χ → impOn R ps χ (tv R ix φ) ≡ true → s ≤L qe val φ
    verdict-true val ix φ ht s z χ hz rz hc = lle-trans {s} {z} {qe val φ} hz
      (le-congr (Alg.≈-sym R rz) (Alg.≈-sym R (reads-fm val ix φ ht)) (W-le-chk R hA ps χ (tv R ix φ) hq hc))

    -- FALSE IN THE LATTICE. … and on every row of signs χ → not the claim
    verdict-false : (val : ℕ → Proj) (ix : ℕ → ℕ × Bool) (φ : Fm) → Tied val ix φ → (s z : Proj) (χ : List Bool → Bool) →
      s ≤L z → Reads z χ → impOn R ps χ (λ bs → not (tv R ix φ bs)) ≡ true → s ≤L lng (qe val φ)
    verdict-false val ix φ ht s z χ hz rz hc = lle-trans {s} {z} {lng (qe val φ)} hz
      (le-congr (Alg.≈-sym R rz) (Alg.≈-sym R (reads-neg (qe val φ) (tv R ix φ) (reads-fm val ix φ ht)))
        (W-le-chk R hA ps χ (λ bs → not (tv R ix φ bs)) hq hc))
