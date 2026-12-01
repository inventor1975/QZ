-- Q.QZ29 — the trace: the knowledge of a stabilizer document is NOT the zero subspace; UNDETERMINED. Twin of
-- ../ZTL/lean/QZ29.lean (Logic1's Lean, 2026-11-29/30; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
--   trc, trc-comm             the trace over the index list; trc (A·B) = trc (B·A)
--   Q29.trc-anti-zero         D·D = 1 and D·X = −(X·D) → trc X = 0
--   Q29.half-trc, step-ne     one settled string halves the trace, so a trace that is not zero stays not zero
--   trc-one-ne                trc 1 ≠ 0 on the index list of a string (by the list's own doubling)
--   Q29.consistent            k ≤ s and trc k ≠ 0 → s is not below ⊥
--   Q29.excl                  s ≤ x and s ≤ ¬x → s ≤ ⊥  (on the matrices: s = s·x = s·(1 − x) = s − s)
--   Q29.not-opposite(-neg)    s not below ⊥, s ≤ c → s is not below ¬c (and the other way round)
--   Q29.witness-not-le(-neg), start-w, step-w, keep-w, fixr-*   UNDETERMINED across contexts: the trace of k·e
-- Differences from Lean, said: the lattice part is the module Q29 (F, I, l, hn, h1) (Q.QZ27S.St takes h1);
-- implicit arguments that sit only under meq / the lattice's order are explicit. Written with AI (Logik2).
module Q.QZ29 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.Bridge using (NLat)
open import Q.Born
open import Q.GS using (Inv; Good; module Steps)
open import Q.QZ27B using (tw; dbl; S-dbl)
open import Q.QZ27A using (mn-mul; mul-mn; comm-add; comm-one; comm-mul-r)
import Q.QZ27A
open import Q.QZ27P using (Ltr; idx; yS; Rf; R-sq; module Proj2)
open import Q.QZ27S using (module St)
open import Q.QZ28 using (module Q28)

module _ {α : Set} (F : OF α) where
  open OF F renaming (neg to fneg)
  open OFL F using (S; S-congr; S-add; S-neg; S-zero; S-swap; zero-add)

  -- THE TRACE over the index list
  trc : List ℕ → Mat F → α
  trc l A = S l (λ i → A i i)

  trc-congr : (l : List ℕ) {A B : Mat F} → meq F l A B → trc l A ≡ trc l B
  trc-congr l {A} {B} h = S-congr (λ i → A i i) (λ i → B i i) l (λ i hi → h i i hi hi)

  trc-add : (l : List ℕ) (A B : Mat F) → trc l (matAdd F A B) ≡ add (trc l A) (trc l B)
  trc-add l A B = S-add (λ i → A i i) (λ i → B i i) l

  trc-negM : (l : List ℕ) (A : Mat F) → trc l (λ i j → fneg (A i j)) ≡ fneg (trc l A)
  trc-negM l A = S-neg (λ i → A i i) l

  trc-zero : (l : List ℕ) → trc l (matZero F) ≡ zer
  trc-zero l = S-zero l

  -- trc (A·B) = trc (B·A)
  trc-comm : (l : List ℕ) (A B : Mat F) → trc l (matMul F l A B) ≡ trc l (matMul F l B A)
  trc-comm l A B = trans (S-swap (λ i k → mul (A i k) (B k i)) l l)
    (S-congr _ _ l (λ j _ → S-congr _ _ l (λ i _ → mul-comm (A i j) (B j i))))

  dbl0 : {x y : α} → add x x ≡ add y y → x ≡ y
  dbl0 {x} {y} h = le-antisymm (le-of-double (subst (λ t → le (add x x) t) h (le-refl _)))
    (le-of-double (subst (λ t → le t (add x x)) h (le-refl _)))

  -- only zero is its own minus
  self-neg-zero : {x : α} → x ≡ fneg x → x ≡ zer
  self-neg-zero {x} h = dbl0 (trans (cong (add x) h) (trans (add-neg x) (sym (add-zero zer))))

  -- the sum of ones over the index list of a string is not zero
  ones-ne : ¬ (one ≡ zer) → (Ls : List Ltr) → ¬ (S (idx Ls) (λ _ → one) ≡ zer)
  ones-ne h1 [] e = h1 (dbl0 (trans (cong (add one) (sym (add-zero one))) (trans e (sym (add-zero zer)))))
  ones-ne h1 (_ ∷ Ls) e = ones-ne h1 Ls (dbl0 (trans e3 (sym (add-zero zer))))
    where
    e2 : S (idx Ls) (λ _ → add one one) ≡ zer
    e2 = trans (sym (S-dbl F (λ _ → one) (idx Ls))) e
    e3 : add (S (idx Ls) (λ _ → one)) (S (idx Ls) (λ _ → one)) ≡ zer
    e3 = trans (sym (S-add (λ _ → one) (λ _ → one) (idx Ls))) e2

  -- TRC 1 ≠ 0 on the index list of a string
  trc-one-ne : ¬ (one ≡ zer) → (Ls : List Ltr) → ¬ (trc (idx Ls) (matOne F) ≡ zer)
  trc-one-ne h1 Ls e = ones-ne h1 Ls (trans e0 e)
    where
    e0 : S (idx Ls) (λ _ → one) ≡ trc (idx Ls) (matOne F)
    e0 = S-congr _ _ (idx Ls) (λ i _ → sym (δ-eq F {i} {i} refl))

module Q29 {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) (h1 : ¬ (OF.one F ≡ OF.zer F)) where
  open OF F renaming (neg to fneg)
  open Steps F I l hn using (Proj; projLat; good-mul)
  open St F I l hn h1 using (R; hA; Has; Fix; negM; _≤L_; lng; lle-trans)
  open Q28 F I l hn h1 using (Anti; negM-neg; le-bot-of-zero)
  open Proj2 F I l hn h1 using (dbl-cancel)
  open Theory R using (Le)
  open Algebra R using (Cm; cm-congr; cm-symm)
  open NLat projLat using (le-nn) renaming (tp to ltp; bt to lbt)
  open Alg R using () renaming (≈-refl to Rrefl; ≈-sym to Rsym; ≈-trans to Rtrans; mul-congr to Rmul-congr; add-congr to Radd-congr;
    mul-add to Rmul-add; add-mul to Radd-mul; mul-one to Rmul-one; one-mul to Rone-mul; mul-sub to Rmul-sub; sub-mul to Rsub-mul;
    sub-congr to Rsub-congr; sub-self to Rsub-self; sub-eq-self to Rsub-eq-self)

  ngc : {G G' : Mat F} → meq F l G G' → meq F l (negM G) (negM G')
  ngc e i j hi hj = cong fneg (e i j hi hj)

  negM-mul : (A B : Mat F) → meq F l (matMul F l (negM A) B) (negM (matMul F l A B))
  negM-mul A B = Rtrans (Rmul-congr (negM-neg A) (Rrefl B)) (Rtrans (mn-mul R A B) (Rsym (negM-neg (matMul F l A B))))

  mul-negM : (A B : Mat F) → meq F l (matMul F l A (negM B)) (negM (matMul F l A B))
  mul-negM A B = Rtrans (Rmul-congr (Rrefl A) (negM-neg B)) (Rtrans (mul-mn R A B) (Rsym (negM-neg (matMul F l A B))))

  -- D·D = 1 AND D·X = −(X·D): THE TRACE OF X IS ZERO.  trc X = trc (X·D·D) = trc (D·X·D) = −trc (X·D·D) = −trc X
  trc-anti-zero : {D X : Mat F} → meq F l (matMul F l D D) (matOne F) → Anti D X → trc F l X ≡ zer
  trc-anti-zero {D} {X} dd ha = self-neg-zero F
      (trans (sym (trc-congr F l {matMul F l (matMul F l X D) D} {X} e1)) (trans (trc-comm F l (matMul F l X D) D)
        (trans (trc-congr F l {matMul F l D (matMul F l X D)} {negM (matMul F l (matMul F l X D) D)} e2) (trans (trc-negM F l (matMul F l (matMul F l X D) D)) (cong fneg (trc-congr F l {matMul F l (matMul F l X D) D} {X} e1))))))
    where
    e1 : meq F l (matMul F l (matMul F l X D) D) X
    e1 = Rtrans (hA X D D) (Rtrans (Rmul-congr (Rrefl X) dd) (Rmul-one X))
    e2 : meq F l (matMul F l D (matMul F l X D)) (negM (matMul F l (matMul F l X D) D))
    e2 = Rtrans (Rsym (hA D X D)) (Rtrans (Rmul-congr ha (Rrefl D)) (negM-mul (matMul F l X D) D))

  -- D commutes with C and anticommutes with G: it anticommutes with C·G
  anti-mul : {D C G : Mat F} → Cm D C → Anti D G → Anti D (matMul F l C G)
  anti-mul {D} {C} {G} dc dg =
    Rtrans (Rsym (hA D C G)) (Rtrans (Rmul-congr dc (Rrefl G)) (Rtrans (hA C D G)
      (Rtrans (Rmul-congr (Rrefl C) dg) (Rtrans (mul-negM C (matMul F l G D)) (ngc {matMul F l C (matMul F l G D)} {matMul F l (matMul F l C G) D} (Rsym (hA C G D)))))))

  -- ONE SETTLED STRING HALVES THE TRACE
  half-trc : {C G D : Mat F} {z : Proj} → Has z G → meq F l (matMul F l D D) (matOne F) → Cm D C → Anti D G →
    add (trc F l (matMul F l C (fst z))) (trc F l (matMul F l C (fst z))) ≡ trc F l C
  half-trc {C} {G} {D} {z} hz dd dc dg =
    trans (sym (trc-add F l (matMul F l C (fst z)) (matMul F l C (fst z)))) (trans (trc-congr F l {matAdd F (matMul F l C (fst z)) (matMul F l C (fst z))} {matAdd F C (matMul F l C G)} e) (trans (trc-add F l C (matMul F l C G))
      (trans (cong (add (trc F l C)) (trc-anti-zero {D} {matMul F l C G} dd (anti-mul {D} {C} {G} dc dg))) (add-zero _))))
    where
    e : meq F l (matAdd F (matMul F l C (fst z)) (matMul F l C (fst z))) (matAdd F C (matMul F l C G))
    e = Rtrans (Rsym (Rmul-add C (fst z) (fst z))) (Rtrans (Rmul-congr (Rrefl C) hz)
      (Rtrans (Rmul-add C (matOne F) G) (Radd-congr (Rmul-one C) (Rrefl _))))

  -- … so a trace that is not zero stays not zero
  step-ne : {C G D : Mat F} {z : Proj} → Has z G → meq F l (matMul F l D D) (matOne F) → Cm D C → Anti D G →
    ¬ (trc F l C ≡ zer) → ¬ (trc F l (matMul F l C (fst z)) ≡ zer)
  step-ne {C} {G} {D} {z} hz dd dc dg h e = h (trans (sym (half-trc {C} {G} {D} {z} hz dd dc dg)) (trans (cong₂ add e e) (add-zero zer)))

  -- D commutes with G → with the member whose matrix is G
  comm-has : {D G : Mat F} {z : Proj} → Has z G → Cm D G → Cm D (fst z)
  comm-has {D} {G} {z} hz c i j hi hj =
    dbl-cancel {matMul F l D (fst z) i j} {matMul F l (fst z) D i j}
      (trans (sym (Rmul-add D (fst z) (fst z) i j hi hj)) (trans (c2 i j hi hj) (Radd-mul (fst z) (fst z) D i j hi hj)))
    where
    c2 : Cm D (matAdd F (fst z) (fst z))
    c2 = cm-congr {D} {D} {matAdd F (matOne F) G} {matAdd F (fst z) (fst z)} (Rrefl D) (Rsym hz)
      (comm-add R {D} {matOne F} {G} (comm-one R D) c)

  -- two members whose matrices commute, commute
  comm-mem : {x y : Proj} {G H : Mat F} → Has x G → Has y H → Cm G H → Cm (fst x) (fst y)
  comm-mem {x} {y} {G} {H} hx hy c = comm-has {fst x} {H} {y} hy (cm-symm (comm-has {H} {G} {x} hx (cm-symm c)))

  -- THE PRODUCT OF TWO COMMUTING MEMBERS, as a member
  pm : (x y : Proj) → Cm (fst x) (fst y) → Proj
  pm x y c = matMul F l (fst x) (fst y) , good-mul (snd x) (snd y) c

  pm-le-l : (x y : Proj) (c : Cm (fst x) (fst y)) → pm x y c ≤L x
  pm-le-l x y c = Algebra.mul-le-l R hA (Good.pr (snd x)) c

  pm-le-r : (x y : Proj) (c : Cm (fst x) (fst y)) → pm x y c ≤L y
  pm-le-r x y c = Algebra.mul-le-r R hA (Good.pr (snd y)) c

  -- the whole space has a trace that is not zero
  top-ne : (Ls : List Ltr) → idx Ls ≡ l → ¬ (trc F l (fst ltp) ≡ zer)
  top-ne Ls hl = subst (λ L → ¬ (trc F L (matOne F) ≡ zer)) hl (trc-one-ne F h1 Ls)

  -- a Hermitian string squares to 1, on the index list l
  sq-str : (a : Bool) (Ls : List Ltr) → idx Ls ≡ l → meq F l (matMul F l (Rf F I a (yS Ls) Ls) (Rf F I a (yS Ls) Ls)) (matOne F)
  sq-str a Ls hl = subst (λ L → meq F L (matMul F L (Rf F I a (yS Ls) Ls) (Rf F I a (yS Ls) Ls)) (matOne F)) hl (R-sq F I a Ls)

  -- a member whose trace is not zero is not below ⊥
  ne-bot : {s : Proj} → ¬ (trc F l (fst s) ≡ zer) → ¬ (s ≤L lbt)
  ne-bot {s} h d = h (trans (trc-congr F l {fst s} {matZero F} (Rtrans (Rsym (fst d)) (Q.QZ27A.mul-zero R (fst s)))) (trc-zero F l))

  -- THE KNOWLEDGE IS NOT THE ZERO SUBSPACE: something with a trace lies below it
  consistent : {k s : Proj} → ¬ (trc F l (fst k) ≡ zer) → k ≤L s → ¬ (s ≤L lbt)
  consistent {k} {s} hk ks d = ne-bot {k} hk (lle-trans {k} {s} {lbt} ks d)

  -- IN THE LATTICE OF PROJECTIONS: below x and below ¬x → below ⊥
  excl : {s x : Proj} → s ≤L x → s ≤L lng x → s ≤L lbt
  excl {s} {x} a b = le-bot-of-zero {s}
    (Rtrans (Rsym (fst b)) (Rtrans (Rmul-sub (fst s) (matOne F) (fst x)) (Rtrans (Rsub-congr (Rmul-one (fst s)) (fst a)) (Rsub-self (fst s)))))

  -- what is known is not zero and lies below the claim: it does NOT lie below the claim's negation
  not-opposite : {s c : Proj} → ¬ (s ≤L lbt) → s ≤L c → ¬ (s ≤L lng c)
  not-opposite {s} {c} hs hc h = hs (excl {s} {c} hc h)

  -- … and when it lies below the negation, it does not lie below the claim
  not-opposite-neg : {s c : Proj} → ¬ (s ≤L lbt) → s ≤L lng c → ¬ (s ≤L c)
  not-opposite-neg {s} {c} hs hc h = hs (excl {s} {c} h hc)

  -- ═══ UNDETERMINED ACROSS CONTEXTS: the trace of k·e ═══

  -- THE WITNESS: a matrix k·e with a trace, k below s and e below ¬c - then s is NOT below c
  witness-not-le : {k e s c : Proj} → ¬ (trc F l (matMul F l (fst k) (fst e)) ≡ zer) → k ≤L s → e ≤L lng c → ¬ (s ≤L c)
  witness-not-le {k} {e} {s} {c} ht ks ec h = ht (trans (trc-congr F l {matMul F l (fst k) (fst e)} {matZero F} z) (trc-zero F l))
    where
    kc : Le (fst k) (fst c)
    kc = lle-trans {k} {s} {c} ks h
    ce : meq F l (matMul F l (fst c) (fst e)) (matZero F)
    ce = Rsub-eq-self (fst e) (matMul F l (fst c) (fst e))
      (Rtrans (Rsym (Rtrans (Rsub-mul (matOne F) (fst c) (fst e)) (Rsub-congr (Rone-mul (fst e)) (Rrefl _)))) (snd ec))
    z : meq F l (matMul F l (fst k) (fst e)) (matZero F)
    z = Rtrans (Rmul-congr (Rsym (fst kc)) (Rrefl (fst e)))
      (Rtrans (hA (fst k) (fst c) (fst e)) (Rtrans (Rmul-congr (Rrefl (fst k)) ce) (Q.QZ27A.mul-zero R (fst k))))

  -- … and with e below c, s is not below ¬c
  witness-not-le-neg : {k e s c : Proj} → ¬ (trc F l (matMul F l (fst k) (fst e)) ≡ zer) → k ≤L s → e ≤L c → ¬ (s ≤L lng c)
  witness-not-le-neg {k} {e} {s} {c} ht ks ec = witness-not-le {k} {e} {s} {lng c} ht ks (lle-trans {e} {c} {lng (lng c)} ec (le-nn c))

  -- the start: with no question asked, k·⊤ has the trace of k
  start-w : {k : Proj} → ¬ (trc F l (fst k) ≡ zer) → ¬ (trc F l (matMul F l (fst k) (fst ltp)) ≡ zer)
  start-w {k} h e0 = h (trans (sym (trc-congr F l {matMul F l (fst k) (matOne F)} {fst k} (Rmul-one (fst k)))) e0)

  -- ONE MORE QUESTION HALVES THE TRACE OF k·e
  step-w : {k e z : Proj} {G D : Mat F} (c : Cm (fst e) (fst z)) → Has z G → meq F l (matMul F l D D) (matOne F) →
    Cm D (fst k) → Cm D (fst e) → Anti D G → ¬ (trc F l (matMul F l (fst k) (fst e)) ≡ zer) →
    ¬ (trc F l (matMul F l (fst k) (fst (pm e z c))) ≡ zer)
  step-w {k} {e} {z} {G} {D} c hz dd dk de dg h e0 =
    step-ne {matMul F l (fst k) (fst e)} {G} {D} {z} hz dd (comm-mul-r R hA {D} {fst k} {fst e} dk de) dg h
      (trans (trc-congr F l {matMul F l (matMul F l (fst k) (fst e)) (fst z)} {matMul F l (fst k) (matMul F l (fst e) (fst z))} (hA (fst k) (fst e) (fst z))) e0)

  -- A QUESTION WHOSE MATRIX FIXES k·e FROM THE RIGHT changes nothing: k·e·z = k·e
  keep-w : {k e z : Proj} {G : Mat F} (c : Cm (fst e) (fst z)) → Has z G →
    meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e)) →
    ¬ (trc F l (matMul F l (fst k) (fst e)) ≡ zer) → ¬ (trc F l (matMul F l (fst k) (fst (pm e z c))) ≡ zer)
  keep-w {k} {e} {z} {G} c hz fx h e0 = h (trans (sym (trc-congr F l {matMul F l KE (fst z)} {KE} e1)) (trans (trc-congr F l {matMul F l KE (fst z)} {matMul F l (fst k) (matMul F l (fst e) (fst z))} (hA (fst k) (fst e) (fst z))) e0))
    where
    KE = matMul F l (fst k) (fst e)
    e2 : meq F l (matAdd F (matMul F l KE (fst z)) (matMul F l KE (fst z))) (matAdd F KE KE)
    e2 = Rtrans (Rsym (Rmul-add KE (fst z) (fst z))) (Rtrans (Rmul-congr (Rrefl KE) hz)
      (Rtrans (Rmul-add KE (matOne F) G) (Radd-congr (Rmul-one KE) fx)))
    e1 : meq F l (matMul F l KE (fst z)) KE
    e1 i j hi hj = dbl-cancel {matMul F l KE (fst z) i j} {KE i j} (e2 i j hi hj)

  -- ═══ "k·e is fixed from the right" ═══

  -- by a matrix that fixes k and commutes with e
  fixr-k : {k e : Proj} {G : Mat F} → Fix (fst k) G → Cm (fst e) G →
    meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e))
  fixr-k {k} {e} {G} fk ce = Rtrans (hA (fst k) (fst e) G) (Rtrans (Rmul-congr (Rrefl (fst k)) ce)
    (Rtrans (Rsym (hA (fst k) G (fst e))) (Rmul-congr (snd fk) (Rrefl (fst e)))))

  -- by a matrix that fixes e
  fixr-e : {k e : Proj} {G : Mat F} → Fix (fst e) G →
    meq F l (matMul F l (matMul F l (fst k) (fst e)) G) (matMul F l (fst k) (fst e))
  fixr-e {k} {e} {G} fe = Rtrans (hA (fst k) (fst e) G) (Rmul-congr (Rrefl (fst k)) (snd fe))

  -- by a product of two that do
  fixr-mul : {X G H : Mat F} → meq F l (matMul F l X G) X → meq F l (matMul F l X H) X → meq F l (matMul F l X (matMul F l G H)) X
  fixr-mul {X} {G} {H} a b = Rtrans (Rsym (hA X G H)) (Rtrans (Rmul-congr a (Rrefl H)) b)

  -- by an equal matrix
  fixr-congr : {X G G' : Mat F} → meq F l (matMul F l X G) X → meq F l G G' → meq F l (matMul F l X G') X
  fixr-congr {X} a e = Rtrans (Rmul-congr (Rrefl X) (Rsym e)) a
