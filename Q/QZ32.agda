-- Q.QZ32 — the probability on the stabilizer path: exact steps of the trace. Twin of ../ZTL/lean/QZ32.lean
-- (Logik2, 2026-12-18; predicted before the code in ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 37).
--   twoPow                 h doublings: 2^h · x
--   Q32.start-eq           trc (k·⊤) = trc k
--   Q32.half-eq            D·D = 1, D commutes with k and e, anticommutes with G → trc (k·(e∧z)) + trc (k·(e∧z)) = trc (k·e)
--   Q32.keep-eq            (k·e)·G = k·e     → trc (k·(e∧z)) = trc (k·e)
--   Q32.zero-eq            (k·e)·G = −(k·e)  → trc (k·(e∧z)) = 0
--   Q32.Chain, chain-eq    a certificate with h halvings: 2^h · trc (k·e) = trc k   (the row's weight is 1/2^h)
--   Q32.Dead, dead-eq      one zero step, then any steps: trc (k·e) = 0
-- Differences from Lean, said: the lattice part is the module Q32 (F, I, l, hn, h1), as Q29; implicit arguments are
-- passed explicitly. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ32 where

open import Prelude.Base
open import Prelude.List
open import Q.OF
open import Q.Proj using (Alg)
open import Q.Comm using (module Algebra)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; module Steps)
open import Q.QZ27A using (comm-mul-r)
open import Q.QZ27P using (module Proj2)
open import Q.QZ27S using (module St)
open import Q.QZ28 using (module Q28)
open import Q.QZ29 using (trc; trc-congr; trc-zero; module Q29)

-- h doublings: twoPow h x is 2^h · x
twoPow : {α : Set} (F : OF α) → ℕ → α → α
twoPow F zero x = x
twoPow F (suc h) x = twoPow F h (OF.add F x x)

module Q32 {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  open OF F renaming (neg to fneg)
  open Steps F I l hn using (Proj; projLat)
  open St F I l hn h1 using (R; hA; Has; negM)
  open Q28 F I l hn h1 using (Anti)
  open Proj2 F I l hn h1 using (dbl-cancel)
  open Algebra R using (Cm)
  open NLat projLat using () renaming (tp to ltp)
  open Alg R using () renaming (≈-refl to Rrefl; ≈-sym to Rsym; ≈-trans to Rtrans; mul-congr to Rmul-congr;
    add-congr to Radd-congr; mul-add to Rmul-add; mul-one to Rmul-one)
  open Q29 F I l hn h1 using (pm; half-trc)

  -- the trace of k·(e·z) is the trace of (k·e)·z
  trc-assoc : (k e z : Mat F) → trc F l (matMul F l k (matMul F l e z)) ≡ trc F l (matMul F l (matMul F l k e) z)
  trc-assoc k e z = trc-congr F l {matMul F l k (matMul F l e z)} {matMul F l (matMul F l k e) z} (Rsym (hA k e z))

  -- P1: the start
  start-eq : (k : Proj) → trc F l (matMul F l (fst k) (fst ltp)) ≡ trc F l (fst k)
  start-eq k = trc-congr F l {matMul F l (fst k) (matOne F)} {fst k} (Rmul-one (fst k))

  -- P2: an independent question HALVES the weight exactly
  half-eq : {k e z : Proj} {G D : Mat F} (c : Cm (fst e) (fst z)) → Has z G → meq F l (matMul F l D D) (matOne F) →
    Cm D (fst k) → Cm D (fst e) → Anti D G →
    add (trc F l (matMul F l (fst k) (fst (pm e z c)))) (trc F l (matMul F l (fst k) (fst (pm e z c)))) ≡
      trc F l (matMul F l (fst k) (fst e))
  half-eq {k} {e} {z} {G} {D} c hz dd dk de dg =
    trans (cong₂ add a a)
      (half-trc {matMul F l (fst k) (fst e)} {G} {D} {z} hz dd (comm-mul-r R hA {D} {fst k} {fst e} dk de) dg)
    where
    a = trc-assoc (fst k) (fst e) (fst z)

  -- (k·e)·z + (k·e)·z = k·e + (k·e)·G
  dbl-z : {k e z : Proj} {G : Mat F} → Has z G →
    meq F l (matAdd F (matMul F l (matMul F l (fst k) (fst e)) (fst z)) (matMul F l (matMul F l (fst k) (fst e)) (fst z)))
      (matAdd F (matMul F l (fst k) (fst e)) (matMul F l (matMul F l (fst k) (fst e)) G))
  dbl-z {k} {e} {z} {G} hz = Rtrans (Rsym (Rmul-add KE (fst z) (fst z))) (Rtrans (Rmul-congr (Rrefl KE) hz)
      (Rtrans (Rmul-add KE (matOne F) G) (Radd-congr (Rmul-one KE) (Rrefl _))))
    where
    KE = matMul F l (fst k) (fst e)

  -- P3: a question already settled "+" KEEPS the weight
  keep-eq : {k e z : Proj} {G : Mat F} (c : Cm (fst e) (fst z)) → Has z G →
    meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e)) →
    trc F l (matMul F l (fst k) (fst (pm e z c))) ≡ trc F l (matMul F l (fst k) (fst e))
  keep-eq {k} {e} {z} {G} c hz fx =
    trans (trc-assoc (fst k) (fst e) (fst z)) (trc-congr F l {matMul F l KE (fst z)} {KE} e1)
    where
    KE = matMul F l (fst k) (fst e)
    e1 : meq F l (matMul F l KE (fst z)) KE
    e1 i j hi hj = dbl-cancel {matMul F l KE (fst z) i j} {KE i j}
      (trans (dbl-z {k} {e} {z} {G} hz i j hi hj) (cong (add (KE i j)) (fx i j hi hj)))

  -- P4: a question settled "−" KILLS the row
  zero-eq : {k e z : Proj} {G : Mat F} (c : Cm (fst e) (fst z)) → Has z G →
    meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (negM (matMul F l (fst k) (fst e))) →
    trc F l (matMul F l (fst k) (fst (pm e z c))) ≡ zer
  zero-eq {k} {e} {z} {G} c hz fx =
    trans (trc-assoc (fst k) (fst e) (fst z)) (trans (trc-congr F l {matMul F l KE (fst z)} {matZero F} e1) (trc-zero F l))
    where
    KE = matMul F l (fst k) (fst e)
    e1 : meq F l (matMul F l KE (fst z)) (matZero F)
    e1 i j hi hj = dbl-cancel {matMul F l KE (fst z) i j} {zer}
      (trans (dbl-z {k} {e} {z} {G} hz i j hi hj)
        (trans (cong (add (KE i j)) (fx i j hi hj)) (trans (add-neg (KE i j)) (sym (add-zero zer)))))

  -- A CERTIFICATE of a row: start, then halving and keeping steps; the index counts the halvings
  data Chain (k : Proj) : Proj → ℕ → Set where
    start : Chain k ltp zero
    half : {e z : Proj} {G D : Mat F} {h : ℕ} (c : Cm (fst e) (fst z)) → Chain k e h → Has z G →
      meq F l (matMul F l D D) (matOne F) → Cm D (fst k) → Cm D (fst e) → Anti D G → Chain k (pm e z c) (suc h)
    keep : {e z : Proj} {G : Mat F} {h : ℕ} (c : Cm (fst e) (fst z)) → Chain k e h → Has z G →
      meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e)) → Chain k (pm e z c) h

  -- P5: along a certificate, 2^h · trc (k·e) = trc k
  chain-eq : {k e : Proj} {h : ℕ} → Chain k e h → twoPow F h (trc F l (matMul F l (fst k) (fst e))) ≡ trc F l (fst k)
  chain-eq {k} start = start-eq k
  chain-eq {k} (half {e} {z} {G} {D} {h} c ch hz dd dk de dg) =
    trans (cong (twoPow F h) (half-eq {k} {e} {z} {G} {D} c hz dd dk de dg)) (chain-eq ch)
  chain-eq {k} (keep {e} {z} {G} {h} c ch hz fx) =
    trans (cong (twoPow F h) (keep-eq {k} {e} {z} {G} c hz fx)) (chain-eq ch)

  -- A DEAD row: one zero step, then any halving or keeping steps
  data Dead (k : Proj) : Proj → Set where
    kill : {e z : Proj} {G : Mat F} (c : Cm (fst e) (fst z)) → Has z G →
      meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (negM (matMul F l (fst k) (fst e))) → Dead k (pm e z c)
    half : {e z : Proj} {G D : Mat F} (c : Cm (fst e) (fst z)) → Dead k e → Has z G →
      meq F l (matMul F l D D) (matOne F) → Cm D (fst k) → Cm D (fst e) → Anti D G → Dead k (pm e z c)
    keep : {e z : Proj} {G : Mat F} (c : Cm (fst e) (fst z)) → Dead k e → Has z G →
      meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e)) → Dead k (pm e z c)

  -- P5, the other half: a dead row has weight 0
  dead-eq : {k e : Proj} → Dead k e → trc F l (matMul F l (fst k) (fst e)) ≡ zer
  dead-eq {k} (kill {e} {z} {G} c hz fx) = zero-eq {k} {e} {z} {G} c hz fx
  dead-eq {k} (half {e} {z} {G} {D} c d hz dd dk de dg) =
    dbl-cancel {trc F l (matMul F l (fst k) (fst (pm e z c)))} {zer}
      (trans (half-eq {k} {e} {z} {G} {D} c hz dd dk de dg) (trans (dead-eq d) (sym (add-zero zer))))
  dead-eq {k} (keep {e} {z} {G} c d hz fx) = trans (keep-eq {k} {e} {z} {G} c hz fx) (dead-eq d)
