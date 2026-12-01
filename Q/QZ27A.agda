-- Q.QZ27A — the stabilizer argument without matrices: what signs and anticommutation force. Twin of
-- ../ZTL/lean/QZ27A.lean (Logic1's Lean, 2026-11-29; Agda twin by Logik2, 2026-11-30). --safe --without-K, no postulates.
-- Everything in the abstract algebra Q.Proj.Alg (associativity where needed, Q.Comm.Algebra.Assoc) plus NoTwo: only
-- zero is its own minus.
--   fix-l / fix-r     a part of p is fixed by p's ±1 operator g = p − (1 − p)
--   sign-zero         fixed by g and by −g → zero;   anti-zero  fixed by anticommuting g, h → zero
--   W ps f            the sum of the cells of commuting questions on which f is true (Shannon's expansion)
--   W-mul, W-ng, W-at product = "both", complement = "not", question k = "sign k is yes"
--   Lat.Cells.reads-fm  in a lattice of projections closed under commuting products, the value of a formula whose
--                     atoms are tied to the questions IS W ps (tv φ)
--   Lat.e-same        the member "x and y agree" of commuting x, y is x·y + (1 − x)(1 − y)
--   impOn, W-le-chk   a check on the 2^r rows of signs, and its soundness
--   mat-noTwo         the kernel's matrices over any ordered field meet NoTwo
--   bool2-not-noTwo, sign-zero-needs-noTwo   NEGATIVE CONTROL over the two-element field.
-- Differences from Lean, said: implicit arguments that sit only under a defined function (W, Qs, Rep.e) are explicit
-- here (Agda cannot invert a non-injective function); the lattice part is a module over (hA, E, hcl, ps, hq);
-- QZ12.ng_anti (Lean, any algebra) is proved here as ng-anti (Agda's twin Q.GS has it only for matrices);
-- the two-element field is `bool2` (Q.Proj's f2 is the 2×2 matrices over it).
-- Written with AI (Logik2).
module Q.QZ27A where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import ZTL.Formula
open import Q.Bridge using (NLat)
import Q.Bridge
open import Q.Proj using (Alg; module Theory)
open import Q.Comm using (module Algebra)
open import Q.OF
open import Q.Born using (Mat; meq; matSub; matZero; matAlg; NoDup)

-- the Boolean xor (Lean's `xor`), named apart from the formula constructor
bx : Bool → Bool → Bool
bx true b = not b
bx false b = b

module _ {A : Set} (R : Alg A) where
  open Alg R
  open Theory R
  open Algebra R

  ≈-of-≡ : {x y : A} → x ≡ y → x ≈ y
  ≈-of-≡ refl = ≈-refl _

  -- minus x
  mn : A → A
  mn x = sub zer x

  -- only zero is its own minus
  NoTwo : Set
  NoTwo = (x : A) → x ≈ mn x → x ≈ zer

  mul-zero : (a : A) → mul a zer ≈ zer
  mul-zero a = ≈-trans (mul-congr (≈-refl a) (≈-sym (sub-self zer))) (≈-trans (mul-sub a zer zer) (sub-self _))

  zero-mul : (a : A) → mul zer a ≈ zer
  zero-mul a = ≈-trans (mul-congr (≈-sym (sub-self zer)) (≈-refl a)) (≈-trans (sub-mul zer zer a) (sub-self _))

  mn-congr : {x y : A} → x ≈ y → mn x ≈ mn y
  mn-congr h = sub-congr (≈-refl _) h

  mul-mn : (a x : A) → mul a (mn x) ≈ mn (mul a x)
  mul-mn a x = ≈-trans (mul-sub a zer x) (sub-congr (mul-zero a) (≈-refl _))

  mn-mul : (x a : A) → mul (mn x) a ≈ mn (mul x a)
  mn-mul x a = ≈-trans (sub-mul zer x a) (sub-congr (zero-mul a) (≈-refl _))

  -- g is the ±1 operator of the question whose projection is p
  IsOp : A → A → Set
  IsOp g p = g ≈ sub p (sub one p)

  fix-l : {g p v : A} → IsOp g p → Le v p → mul g v ≈ v
  fix-l {g} {p} {v} hg h = ≈-trans (mul-congr hg (≈-refl v))
    (≈-trans (sub-mul p (sub one p) v)
      (≈-trans (sub-congr (snd h)
          (≈-trans (sub-mul one p v) (≈-trans (sub-congr (one-mul v) (snd h)) (sub-self v))))
        (sub-zero v)))

  fix-r : {g p v : A} → IsOp g p → Le v p → mul v g ≈ v
  fix-r {g} {p} {v} hg h = ≈-trans (mul-congr (≈-refl v) hg)
    (≈-trans (mul-sub v p (sub one p))
      (≈-trans (sub-congr (fst h)
          (≈-trans (mul-sub v one p) (≈-trans (sub-congr (mul-one v) (fst h)) (sub-self v))))
        (sub-zero v)))

  fix-mul : Assoc → {g h v : A} → mul g v ≈ v → mul h v ≈ v → mul (mul g h) v ≈ v
  fix-mul hA {g} {h} {v} hg hh = ≈-trans (hA g h v) (≈-trans (mul-congr (≈-refl g) hh) hg)

  fix-mul-r : Assoc → {g h v : A} → mul v g ≈ v → mul v h ≈ v → mul v (mul g h) ≈ v
  fix-mul-r hA {g} {h} {v} hg hh = ≈-trans (≈-sym (hA v g h)) (≈-trans (mul-congr hg (≈-refl h)) hh)

  -- 1 = (p + p')(q + q') written out, p' = 1 − p
  one-exp : (p q : A) → one ≈ add (add (mul p q) (mul (ng p) q)) (add (mul p (ng q)) (mul (ng p) (ng q)))
  one-exp p q = ≈-trans (≈-sym (mul-one one))
    (≈-trans (mul-congr (≈-sym (add-ng p)) (≈-sym (add-ng q)))
      (≈-trans (mul-add _ q (ng q)) (add-congr (add-mul p (ng p) q) (add-mul p (ng p) (ng q)))))

  -- the product of two operators written out: (p − p')(q − q')
  op-mul-exp : {g h p q : A} → IsOp g p → IsOp h q →
    mul g h ≈ sub (sub (mul p q) (mul (ng p) q)) (sub (mul p (ng q)) (mul (ng p) (ng q)))
  op-mul-exp {g} {h} {p} {q} hg hh = ≈-trans (mul-congr hg hh)
    (≈-trans (mul-sub _ q (ng q)) (sub-congr (sub-mul p (ng p) q) (sub-mul p (ng p) (ng q))))

  -- FIXED BY g AND BY −g → ZERO
  sign-zero : NoTwo → {g v : A} → mul g v ≈ v → mul (mn g) v ≈ v → v ≈ zer
  sign-zero h2 {g} {v} hg hn = h2 v (≈-trans (≈-sym hn) (≈-trans (mn-mul g v) (mn-congr hg)))

  -- TWO ANTICOMMUTING QUESTIONS SHARE NOTHING
  anti-zero : Assoc → NoTwo → {g h v : A} → mul g v ≈ v → mul h v ≈ v → mul g h ≈ mn (mul h g) → v ≈ zer
  anti-zero hA h2 {g} {h} {v} hg hh ha =
    sign-zero h2 {mul h g} {v} (fix-mul hA hh hg) (≈-trans (mul-congr (≈-sym ha) (≈-refl v)) (fix-mul hA hg hh))

  -- ¬ is antitone in any algebra (Lean: QZ12.ng_anti)
  ng-anti : {p q : A} → Le p q → Le (ng q) (ng p)
  ng-anti {p} {q} h =
    ≈-trans (mul-sub (sub one q) one p)
      (≈-trans (sub-congr (mul-one _) (≈-trans (sub-mul one q p) (≈-trans (sub-congr (one-mul p) (snd h)) (sub-self p))))
        (sub-zero _)) ,
    ≈-trans (sub-mul one p (sub one q))
      (≈-trans (sub-congr (one-mul _) (≈-trans (mul-sub p one q) (≈-trans (sub-congr (mul-one p) (fst h)) (sub-self p))))
        (sub-zero _))

  ng-congr : {p q : A} → p ≈ q → ng p ≈ ng q
  ng-congr h = sub-congr (≈-refl _) h

  orth-congr2 : {p p' q q' : A} → p ≈ p' → q ≈ q' → Orth p q → Orth p' q'
  orth-congr2 hp hq o = ≈-trans (mul-congr (≈-sym hp) (≈-sym hq)) (fst o) , ≈-trans (mul-congr (≈-sym hq) (≈-sym hp)) (snd o)

  -- ═══ the cells of commuting questions ═══

  CommWith : A → List A → Set
  CommWith q [] = ⊤
  CommWith q (p ∷ ps) = Cm q p × CommWith q ps

  Qs : List A → Set
  Qs [] = ⊤
  Qs (p ∷ ps) = IsP p × (CommWith p ps × Qs ps)

  cnd : Bool → A
  cnd true = one
  cnd false = zer

  W : List A → (List Bool → Bool) → A
  W [] f = cnd (f [])
  W (p ∷ ps) f = add (mul p (W ps (λ bs → f (true ∷ bs)))) (mul (ng p) (W ps (λ bs → f (false ∷ bs))))

  W-congr : (ps : List A) (f g : List Bool → Bool) → ((bs : List Bool) → f bs ≡ g bs) → W ps f ≡ W ps g
  W-congr [] f g h = cong cnd (h [])
  W-congr (p ∷ ps) f g h = cong₂ (λ u v → add (mul p u) (mul (ng p) v))
    (W-congr ps (λ bs → f (true ∷ bs)) (λ bs → g (true ∷ bs)) (λ bs → h (true ∷ bs)))
    (W-congr ps (λ bs → f (false ∷ bs)) (λ bs → g (false ∷ bs)) (λ bs → h (false ∷ bs)))

  comm-one : (q : A) → Cm q one
  comm-one q = ≈-trans (mul-one q) (≈-sym (one-mul q))

  comm-zero : (q : A) → Cm q zer
  comm-zero q = ≈-trans (mul-zero q) (≈-sym (zero-mul q))

  comm-add : {q a b : A} → Cm q a → Cm q b → Cm q (add a b)
  comm-add {q} {a} {b} ha hb = ≈-trans (mul-add q a b) (≈-trans (add-congr ha hb) (≈-sym (add-mul a b q)))

  comm-mul-r : Assoc → {q a b : A} → Cm q a → Cm q b → Cm q (mul a b)
  comm-mul-r hA {q} {a} {b} ha hb = cm-symm (cm-mul hA {a} {b} {q} (cm-symm ha) (cm-symm hb))

  comm-cnd : (q : A) (b : Bool) → Cm q (cnd b)
  comm-cnd q true = comm-one q
  comm-cnd q false = comm-zero q

  -- what commutes with every question commutes with every sum of their cells
  comm-W : Assoc → {q : A} (ps : List A) (f : List Bool → Bool) → CommWith q ps → Cm q (W ps f)
  comm-W hA {q} [] f _ = comm-cnd q (f [])
  comm-W hA (p ∷ ps) f (hp , hs) =
    comm-add (comm-mul-r hA hp (comm-W hA ps _ hs)) (comm-mul-r hA (cm-ng hp) (comm-W hA ps _ hs))

  -- (a·x)·(b·y) = (a·b)·(x·y) where x and b commute
  sandwich : Assoc → (a x b y : A) → Cm x b → mul (mul a x) (mul b y) ≈ mul (mul a b) (mul x y)
  sandwich hA a x b y hc = ≈-trans (hA a x (mul b y))
    (≈-trans (mul-congr (≈-refl a) (≈-trans (≈-sym (hA x b y)) (≈-trans (mul-congr hc (≈-refl y)) (hA b x y))))
      (≈-sym (hA a b (mul x y))))

  cnd-mul : (a b : Bool) → mul (cnd a) (cnd b) ≈ cnd (a && b)
  cnd-mul false b = zero-mul _
  cnd-mul true false = mul-zero _
  cnd-mul true true = mul-one _

  -- THE PRODUCT OF TWO SUMS OF CELLS IS THE SUM OVER THE ROWS WHERE BOTH ARE TRUE
  W-mul : Assoc → (ps : List A) (f g : List Bool → Bool) → Qs ps → mul (W ps f) (W ps g) ≈ W ps (λ bs → f bs && g bs)
  W-mul hA [] f g _ = cnd-mul (f []) (g [])
  W-mul hA (p ∷ ps) f g (hp , (hc , hq)) =
    ≈-trans (mul-add _ _ _)
      (add-congr
        (≈-trans (add-mul _ _ _) (≈-trans (add-congr t1 t2) (add-zero _)))
        (≈-trans (add-mul _ _ _) (≈-trans (add-congr t3 t4) (zero-add _))))
    where
    a = W ps (λ bs → f (true ∷ bs))
    b = W ps (λ bs → f (false ∷ bs))
    c = W ps (λ bs → g (true ∷ bs))
    d = W ps (λ bs → g (false ∷ bs))
    cA : Cm a p
    cA = cm-symm (comm-W hA ps _ hc)
    cB : Cm b p
    cB = cm-symm (comm-W hA ps _ hc)
    t1 : mul (mul p a) (mul p c) ≈ mul p (W ps (λ bs → f (true ∷ bs) && g (true ∷ bs)))
    t1 = ≈-trans (sandwich hA p a p c cA) (mul-congr hp (W-mul hA ps (λ bs → f (true ∷ bs)) (λ bs → g (true ∷ bs)) hq))
    t2 : mul (mul (ng p) b) (mul p c) ≈ zer
    t2 = ≈-trans (sandwich hA (ng p) b p c cB) (≈-trans (mul-congr (ng-mul hp) (≈-refl _)) (zero-mul _))
    t3 : mul (mul p a) (mul (ng p) d) ≈ zer
    t3 = ≈-trans (sandwich hA p a (ng p) d (cm-ng cA)) (≈-trans (mul-congr (fst (orth-ng hp)) (≈-refl _)) (zero-mul _))
    t4 : mul (mul (ng p) b) (mul (ng p) d) ≈ mul (ng p) (W ps (λ bs → f (false ∷ bs) && g (false ∷ bs)))
    t4 = ≈-trans (sandwich hA (ng p) b (ng p) d (cm-ng cB))
      (mul-congr (isP-ng hp) (W-mul hA ps (λ bs → f (false ∷ bs)) (λ bs → g (false ∷ bs)) hq))

  b-and-self : (a : Bool) → (a && a) ≡ a
  b-and-self true = refl
  b-and-self false = refl

  b-and-comm : (a b : Bool) → (b && a) ≡ (a && b)
  b-and-comm true true = refl
  b-and-comm true false = refl
  b-and-comm false true = refl
  b-and-comm false false = refl

  b-demorgan : (a b : Bool) → not (not a && not b) ≡ (a || b)
  b-demorgan true b = refl
  b-demorgan false true = refl
  b-demorgan false false = refl

  b-or-l : {a : Bool} (b : Bool) → a ≡ true → (a || b) ≡ true
  b-or-l b refl = refl

  b-or-r : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
  b-or-r true refl = refl
  b-or-r false refl = refl

  W-isP : Assoc → (ps : List A) (f : List Bool → Bool) → Qs ps → IsP (W ps f)
  W-isP hA ps f hq = ≈-trans (W-mul hA ps f f hq) (≈-of-≡ (W-congr ps _ f (λ bs → b-and-self (f bs))))

  and-of-imp : (a b : Bool) → (a ≡ true → b ≡ true) → (a && b) ≡ a
  and-of-imp false b _ = refl
  and-of-imp true b h = h refl

  and-of-imp' : (a b : Bool) → (a ≡ true → b ≡ true) → (b && a) ≡ a
  and-of-imp' false false _ = refl
  and-of-imp' false true _ = refl
  and-of-imp' true b h = cong (λ t → t && true) (h refl)

  -- f true only where g is true → the sum of f's cells is a part of the sum of g's
  W-le : Assoc → (ps : List A) (f g : List Bool → Bool) → Qs ps → ((bs : List Bool) → f bs ≡ true → g bs ≡ true) →
    Le (W ps f) (W ps g)
  W-le hA ps f g hq h =
    ≈-trans (W-mul hA ps f g hq) (≈-of-≡ (W-congr ps _ f (λ bs → and-of-imp (f bs) (g bs) (h bs)))) ,
    ≈-trans (W-mul hA ps g f hq) (≈-of-≡ (W-congr ps _ f (λ bs → and-of-imp' (f bs) (g bs) (h bs))))

  W-comm : Assoc → (ps : List A) (f g : List Bool → Bool) → Qs ps → Cm (W ps f) (W ps g)
  W-comm hA ps f g hq = ≈-trans (W-mul hA ps f g hq)
    (≈-sym (≈-trans (W-mul hA ps g f hq) (≈-of-≡ (W-congr ps _ _ (λ bs → b-and-comm (f bs) (g bs))))))

  cnd-ng : (b : Bool) → ng (cnd b) ≈ cnd (not b)
  cnd-ng true = sub-self _
  cnd-ng false = sub-zero _

  -- THE COMPLEMENT OF A SUM OF CELLS IS THE SUM OVER THE OTHER ROWS
  W-ng : Assoc → (ps : List A) (f : List Bool → Bool) → Qs ps → ng (W ps f) ≈ W ps (λ bs → not (f bs))
  W-ng hA [] f _ = cnd-ng (f [])
  W-ng hA (p ∷ ps) f (hp , (hc , hq)) =
    ≈-trans (≈-sym (one-mul _)) (≈-trans (mul-congr (≈-sym (add-ng p)) (≈-refl _)) (≈-trans (add-mul p (ng p) _) (add-congr h1 h2)))
    where
    a = W ps (λ bs → f (true ∷ bs))
    b = W ps (λ bs → f (false ∷ bs))
    X = W (p ∷ ps) f
    pa : mul p (mul p a) ≈ mul p a
    pa = ≈-trans (≈-sym (hA p p a)) (mul-congr hp (≈-refl _))
    pb : mul p (mul (ng p) b) ≈ zer
    pb = ≈-trans (≈-sym (hA p (ng p) b)) (≈-trans (mul-congr (fst (orth-ng hp)) (≈-refl _)) (zero-mul _))
    qa : mul (ng p) (mul p a) ≈ zer
    qa = ≈-trans (≈-sym (hA (ng p) p a)) (≈-trans (mul-congr (ng-mul hp) (≈-refl _)) (zero-mul _))
    qb : mul (ng p) (mul (ng p) b) ≈ mul (ng p) b
    qb = ≈-trans (≈-sym (hA (ng p) (ng p) b)) (mul-congr (isP-ng hp) (≈-refl _))
    h1 : mul p (ng X) ≈ mul p (W ps (λ bs → not (f (true ∷ bs))))
    h1 = ≈-trans (mul-sub p one X)
      (≈-trans (sub-congr (≈-refl _) (≈-trans (mul-add p _ _) (≈-trans (add-congr pa pb) (add-zero _))))
        (≈-trans (≈-sym (mul-sub p one a)) (mul-congr (≈-refl p) (W-ng hA ps (λ bs → f (true ∷ bs)) hq))))
    h2 : mul (ng p) (ng X) ≈ mul (ng p) (W ps (λ bs → not (f (false ∷ bs))))
    h2 = ≈-trans (mul-sub (ng p) one X)
      (≈-trans (sub-congr (≈-refl _) (≈-trans (mul-add (ng p) _ _) (≈-trans (add-congr qa qb) (zero-add _))))
        (≈-trans (≈-sym (mul-sub (ng p) one b)) (mul-congr (≈-refl _) (W-ng hA ps (λ bs → f (false ∷ bs)) hq))))

  -- 1 − (1 − p) = p for a projection
  ng-ng : {p : A} → IsP p → ng (ng p) ≈ p
  ng-ng {p} hp = ≈-trans (≈-sym (one-mul _)) (≈-trans (mul-congr (≈-sym (add-ng p)) (≈-refl _))
      (≈-trans (add-mul p (ng p) _) (≈-trans (add-congr z1 z2) (add-zero p))))
    where
    z1 : mul p (ng (ng p)) ≈ p
    z1 = ≈-trans (mul-sub p one (ng p)) (≈-trans (sub-congr (mul-one p) (fst (orth-ng hp))) (sub-zero p))
    z2 : mul (ng p) (ng (ng p)) ≈ zer
    z2 = fst (orth-ng (isP-ng hp))

  W-true : (ps : List A) → W ps (λ _ → true) ≈ one
  W-true [] = ≈-refl _
  W-true (p ∷ ps) = ≈-trans (add-congr (≈-trans (mul-congr (≈-refl p) (W-true ps)) (mul-one p))
    (≈-trans (mul-congr (≈-refl _) (W-true ps)) (mul-one _))) (add-ng p)

  W-false : (ps : List A) → W ps (λ _ → false) ≈ zer
  W-false [] = ≈-refl _
  W-false (p ∷ ps) = ≈-trans (add-congr (≈-trans (mul-congr (≈-refl p) (W-false ps)) (mul-zero p))
    (≈-trans (mul-congr (≈-refl _) (W-false ps)) (mul-zero _))) (add-zero _)

  -- the sign of question k in a row
  nth : List Bool → ℕ → Bool
  nth [] _ = false
  nth (b ∷ bs) zero = b
  nth (b ∷ bs) (suc k) = nth bs k

  -- question k of the list (zero beyond its end)
  qat : List A → ℕ → A
  qat [] _ = zer
  qat (p ∷ ps) zero = p
  qat (p ∷ ps) (suc k) = qat ps k

  -- THE SUM OF THE CELLS WHERE QUESTION k IS "YES" IS QUESTION k
  W-at : (ps : List A) (k : ℕ) → W ps (λ bs → nth bs k) ≈ qat ps k
  W-at [] _ = ≈-refl _
  W-at (p ∷ ps) zero =
    ≈-trans (add-congr (≈-trans (mul-congr (≈-refl p) (W-true ps)) (mul-one p))
      (≈-trans (mul-congr (≈-refl _) (W-false ps)) (mul-zero _))) (add-zero p)
  W-at (p ∷ ps) (suc k) =
    ≈-trans (≈-sym (add-mul p (ng p) _)) (≈-trans (mul-congr (add-ng p) (≈-refl _)) (≈-trans (one-mul _) (W-at ps k)))

  -- on the rows of the questions, wherever f is true g is true: a CHECK (2^r rows)
  impOn : List A → (List Bool → Bool) → (List Bool → Bool) → Bool
  impOn [] f g = not (f []) || g []
  impOn (_ ∷ ps) f g = impOn ps (λ bs → f (true ∷ bs)) (λ bs → g (true ∷ bs)) &&
    impOn ps (λ bs → f (false ∷ bs)) (λ bs → g (false ∷ bs))

  band-l : (a b : Bool) → (a && b) ≡ true → a ≡ true
  band-l true b _ = refl
  band-l false b ()

  band-r : (a b : Bool) → (a && b) ≡ true → b ≡ true
  band-r true true _ = refl
  band-r true false ()
  band-r false b ()

  imp-and : (a b : Bool) → (not a || b) ≡ true → (a && b) ≡ a
  imp-and true true _ = refl
  imp-and true false ()
  imp-and false b _ = refl

  W-and-of-imp : (ps : List A) (f g : List Bool → Bool) → impOn ps f g ≡ true → W ps (λ bs → f bs && g bs) ≡ W ps f
  W-and-of-imp [] f g h = cong cnd (imp-and (f []) (g []) h)
  W-and-of-imp (p ∷ ps) f g h = cong₂ (λ u v → add (mul p u) (mul (ng p) v))
    (W-and-of-imp ps ft gt (band-l (impOn ps ft gt) (impOn ps ff gf) h))
    (W-and-of-imp ps ff gf (band-r (impOn ps ft gt) (impOn ps ff gf) h))
    where
    ft = λ bs → f (true ∷ bs)
    gt = λ bs → g (true ∷ bs)
    ff = λ bs → f (false ∷ bs)
    gf = λ bs → g (false ∷ bs)

  -- THE CHECK IS SOUND: the sum of f's cells is a part of the sum of g's
  W-le-chk : Assoc → (ps : List A) (f g : List Bool → Bool) → Qs ps → impOn ps f g ≡ true → Le (W ps f) (W ps g)
  W-le-chk hA ps f g hq h =
    ≈-trans (W-mul hA ps f g hq) (≈-of-≡ (W-and-of-imp ps f g h)) ,
    ≈-trans (W-mul hA ps g f hq) (≈-of-≡ (trans (W-congr ps _ _ (λ bs → b-and-comm (f bs) (g bs))) (W-and-of-imp ps f g h)))

  -- the truth function of a formula on the rows of signs; atom n asks question fst (ix n), and with snd (ix n) it
  -- asks for the answer "no"
  tv : (ℕ → ℕ × Bool) → Fm → List Bool → Bool
  tv ix (atom n) bs = bx (snd (ix n)) (nth bs (fst (ix n)))
  tv ix top bs = true
  tv ix bot bs = false
  tv ix (neg φ) bs = not (tv ix φ bs)
  tv ix (conj φ ψ) bs = tv ix φ bs && tv ix ψ bs
  tv ix (disj φ ψ) bs = tv ix φ bs || tv ix ψ bs
  tv ix (imp φ ψ) bs = not (tv ix φ bs) || tv ix ψ bs
  tv ix (xor φ ψ) bs = (tv ix φ bs && not (tv ix ψ bs)) || (not (tv ix φ bs) && tv ix ψ bs)
  tv ix (xnor φ ψ) bs = (tv ix φ bs && tv ix ψ bs) || (not (tv ix φ bs) && not (tv ix ψ bs))

  -- ═══ in a lattice of projections ═══
  module Lat {B : Set} (L : NLat B) where
    open OnLat L
    open InLat L
    open Rep renaming (neg to rneg)
    open NLat L using (le-meet; le-join-l; le-join-r; join-le; anti)
      renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng)
    open Q.Bridge.Bridge L using (qe)

    -- THE JOIN OF TWO ORTHOGONAL MEMBERS IS THEIR SUM
    e-join-orth : (E : Rep) (u v : B) → Orth (e E u) (e E v) → e E (ljoin u v) ≈ add (e E u) (e E v)
    e-join-orth E u v ho = go (sum E u v ho)
      where
      go : Σ B (λ t → e E t ≈ add (e E u) (e E v)) → e E (ljoin u v) ≈ add (e E u) (e E v)
      go (t , ht) = ≈-trans (le-antisym h1 h2) ht
        where
        hu : u ≤L t
        hu = le-of E (le-congr (≈-refl _) (≈-sym ht) (le-add-l (isP E u) ho))
        hv : v ≤L t
        hv = le-of E (le-congr (≈-refl _) (≈-sym ht) (le-add-r (isP E v) ho))
        h1 : Le (e E (ljoin u v)) (e E t)
        h1 = le-to E (join-le hu hv)
        h2 : Le (e E t) (e E (ljoin u v))
        h2 = le-congr (≈-sym ht) (≈-refl _) (add-le (le-to E (le-join-l u v)) (le-to E (le-join-r u v)))

    -- "x and y agree": (x ∧ y) ∨ (¬x ∧ ¬y)
    same : B → B → B
    same x y = ljoin (lmeet x y) (lmeet (lng x) (lng y))

    -- FOR COMMUTING x, y THE MEMBER "x AND y AGREE" IS x·y + (1 − x)·(1 − y)
    e-same : Assoc → (E : Rep) → Closed E → (x y : B) → Cm (e E x) (e E y) →
      e E (same x y) ≈ add (mul (e E x) (e E y)) (mul (ng (e E x)) (ng (e E y)))
    e-same hA E hcl x y c = ≈-trans (e-join-orth E (lmeet x y) (lmeet (lng x) (lng y)) (orth-congr2 (≈-sym m1) (≈-sym m2) o))
        (add-congr m1 m2)
      where
      ex = e E x
      ey = e E y
      c1 : Cm ey (ng ex)
      c1 = cm-ng (cm-symm c)
      c2 : Cm (ng ey) ex
      c2 = cm-symm (cm-ng c)
      cn : Cm (ng ex) (ng ey)
      cn = cm-symm (cm-ng c2)
      m1 : e E (lmeet x y) ≈ mul ex ey
      m1 = meet-of-comm hA E hcl x y c
      m2 : e E (lmeet (lng x) (lng y)) ≈ mul (ng ex) (ng ey)
      m2 = ≈-trans (meet-of-comm hA E hcl (lng x) (lng y) (cm-congr (≈-sym (rneg E x)) (≈-sym (rneg E y)) cn))
        (mul-congr (rneg E x) (rneg E y))
      o : Orth (mul ex ey) (mul (ng ex) (ng ey))
      o = ≈-trans (sandwich hA ex ey (ng ex) (ng ey) c1) (≈-trans (mul-congr (fst (orth-ng (isP E x))) (≈-refl _)) (zero-mul _)) ,
          ≈-trans (sandwich hA (ng ex) (ng ey) ex ey c2) (≈-trans (mul-congr (ng-mul (isP E x)) (≈-refl _)) (zero-mul _))

    -- the cells of one context, read in the lattice
    module Cells (hA : Assoc) (E : Rep) (hcl : Closed E) (ps : List A) (hq : Qs ps) where

      -- the lattice member x is the sum of the cells on which f is true
      Reads : B → (List Bool → Bool) → Set
      Reads x f = e E x ≈ W ps f

      reads-neg : (x : B) (f : List Bool → Bool) → Reads x f → Reads (lng x) (λ bs → not (f bs))
      reads-neg x f h = ≈-trans (rneg E x) (≈-trans (ng-congr h) (W-ng hA ps f hq))

      reads-meet : (x y : B) (f g : List Bool → Bool) → Reads x f → Reads y g → Reads (lmeet x y) (λ bs → f bs && g bs)
      reads-meet x y f g hx hy =
        ≈-trans (meet-of-comm hA E hcl x y (cm-congr (≈-sym hx) (≈-sym hy) (W-comm hA ps f g hq)))
          (≈-trans (mul-congr hx hy) (W-mul hA ps f g hq))

      -- the join, which the lattice knows only as a least upper bound: it is ¬(¬x ∧ ¬y)
      reads-join : (x y : B) (f g : List Bool → Bool) → Reads x f → Reads y g → Reads (ljoin x y) (λ bs → f bs || g bs)
      reads-join x y f g hx hy = ≈-trans (le-antisym (le-to E h1) (le-to E h2)) ht
        where
        T = lng (lmeet (lng x) (lng y))
        ht0 : Reads T (λ bs → not (not (f bs) && not (g bs)))
        ht0 = reads-neg (lmeet (lng x) (lng y)) (λ bs → not (f bs) && not (g bs))
          (reads-meet (lng x) (lng y) (λ bs → not (f bs)) (λ bs → not (g bs)) (reads-neg x f hx) (reads-neg y g hy))
        ht : Reads T (λ bs → f bs || g bs)
        ht = ≈-trans ht0 (≈-of-≡ (W-congr ps _ _ (λ bs → b-demorgan (f bs) (g bs))))
        xt : x ≤L T
        xt = le-of E (le-congr (≈-sym hx) (≈-sym ht) (W-le hA ps f _ hq (λ bs h → b-or-l (g bs) h)))
        yt : y ≤L T
        yt = le-of E (le-congr (≈-sym hy) (≈-sym ht) (W-le hA ps g _ hq (λ bs h → b-or-r (f bs) h)))
        h1 : ljoin x y ≤L T
        h1 = join-le xt yt
        h2 : T ≤L ljoin x y
        h2 = le-of E (le-congr (≈-sym (rneg E _)) (≈-trans (ng-congr (rneg E _)) (ng-ng (isP E _)))
          (ng-anti (le-to E (le-meet (anti (le-join-l x y)) (anti (le-join-r x y))))))

      -- every atom of the formula is tied to its question
      Tied : (ℕ → B) → (ℕ → ℕ × Bool) → Fm → Set
      Tied val ix (atom n) = Reads (val n) (λ bs → bx (snd (ix n)) (nth bs (fst (ix n))))
      Tied val ix top = ⊤
      Tied val ix bot = ⊤
      Tied val ix (neg φ) = Tied val ix φ
      Tied val ix (conj φ ψ) = Tied val ix φ × Tied val ix ψ
      Tied val ix (disj φ ψ) = Tied val ix φ × Tied val ix ψ
      Tied val ix (imp φ ψ) = Tied val ix φ × Tied val ix ψ
      Tied val ix (xor φ ψ) = Tied val ix φ × Tied val ix ψ
      Tied val ix (xnor φ ψ) = Tied val ix φ × Tied val ix ψ

      -- THE VALUE OF A FORMULA OVER COMMUTING QUESTIONS IS THE SUM OF THE CELLS ON WHICH IT IS TRUE
      reads-fm : (val : ℕ → B) (ix : ℕ → ℕ × Bool) (φ : Fm) → Tied val ix φ → Reads (qe val φ) (tv ix φ)
      reads-fm val ix (atom n) h = h
      reads-fm val ix top _ = ≈-trans (e-top E) (≈-sym (W-true ps))
      reads-fm val ix bot _ = ≈-trans (e-bot E) (≈-sym (W-false ps))
      reads-fm val ix (neg φ) h = reads-neg (qe val φ) (tv ix φ) (reads-fm val ix φ h)
      reads-fm val ix (conj φ ψ) (h1 , h2) =
        reads-meet (qe val φ) (qe val ψ) (tv ix φ) (tv ix ψ) (reads-fm val ix φ h1) (reads-fm val ix ψ h2)
      reads-fm val ix (disj φ ψ) (h1 , h2) =
        reads-join (qe val φ) (qe val ψ) (tv ix φ) (tv ix ψ) (reads-fm val ix φ h1) (reads-fm val ix ψ h2)
      reads-fm val ix (imp φ ψ) (h1 , h2) =
        reads-join (lng (qe val φ)) (qe val ψ) (λ bs → not (tv ix φ bs)) (tv ix ψ)
          (reads-neg (qe val φ) (tv ix φ) (reads-fm val ix φ h1)) (reads-fm val ix ψ h2)
      reads-fm val ix (xor φ ψ) (h1 , h2) =
        reads-join (lmeet a (lng b)) (lmeet (lng a) b) (λ bs → f bs && not (g bs)) (λ bs → not (f bs) && g bs)
          (reads-meet a (lng b) f (λ bs → not (g bs)) ra (reads-neg b g rb))
          (reads-meet (lng a) b (λ bs → not (f bs)) g (reads-neg a f ra) rb)
        where
        a = qe val φ
        b = qe val ψ
        f = tv ix φ
        g = tv ix ψ
        ra = reads-fm val ix φ h1
        rb = reads-fm val ix ψ h2
      reads-fm val ix (xnor φ ψ) (h1 , h2) =
        reads-join (lmeet a b) (lmeet (lng a) (lng b)) (λ bs → f bs && g bs) (λ bs → not (f bs) && not (g bs))
          (reads-meet a b f g ra rb)
          (reads-meet (lng a) (lng b) (λ bs → not (f bs)) (λ bs → not (g bs)) (reads-neg a f ra) (reads-neg b g rb))
        where
        a = qe val φ
        b = qe val ψ
        f = tv ix φ
        g = tv ix ψ
        ra = reads-fm val ix φ h1
        rb = reads-fm val ix ψ h2

-- ═══ the kernel's matrices meet NoTwo, over every ordered field and in every dimension ═══
module _ {α : Set} (F : OF α) where
  open OF F renaming (neg to fneg)

  -- in an ordered field, a = −a only for zero (by the order: a + a = 0 = 0 + 0)
  of-self-neg : {a : α} → a ≡ add zer (fneg a) → a ≡ zer
  of-self-neg {a} h = le-antisymm (le-of-double l1) (le-of-double l2)
    where
    h1 : add a (add zer (fneg a)) ≡ zer
    h1 = trans (cong (add a) (trans (add-comm zer (fneg a)) (add-zero (fneg a)))) (add-neg a)
    e : add a a ≡ add zer zer
    e = trans (cong (add a) h) (trans h1 (sym (add-zero zer)))
    l1 : le (add a a) (add zer zer)
    l1 = subst (λ t → le (add a a) t) e (le-refl _)
    l2 : le (add zer zer) (add a a)
    l2 = subst (λ t → le t (add a a)) e (le-refl _)

  -- NoTwo HOLDS FOR THE KERNEL'S MATRICES (associativity is Q.Comm.mat-assoc)
  mat-noTwo : (l : List ℕ) (hn : NoDup F l) → NoTwo (matAlg F l hn)
  mat-noTwo l hn x h i j hi hj = of-self-neg (h i j hi hj)

-- ═══ NEGATIVE CONTROL: without NoTwo the theorems are false. The two-element field, where 1 + 1 = 0. ═══
bxor : Bool → Bool → Bool
bxor true b = not b
bxor false b = b

bool2 : Alg Bool
bool2 = record
  { _≈_ = _≡_ ; add = bxor ; sub = bxor ; mul = _&&_ ; zer = false ; one = true
  ; ≈-refl = λ _ → refl ; ≈-sym = sym ; ≈-trans = trans
  ; add-congr = cong₂ bxor ; sub-congr = cong₂ bxor ; mul-congr = cong₂ _&&_
  ; mul-add = λ { true b c → refl ; false b c → refl }
  ; add-mul = λ { true true true → refl ; true true false → refl ; true false true → refl ; true false false → refl ; false true true → refl ; false true false → refl ; false false true → refl ; false false false → refl }
  ; mul-sub = λ { true b c → refl ; false b c → refl }
  ; sub-mul = λ { true true true → refl ; true true false → refl ; true false true → refl ; true false false → refl ; false true true → refl ; false true false → refl ; false false true → refl ; false false false → refl }
  ; mul-one = λ { true → refl ; false → refl }
  ; one-mul = λ _ → refl
  ; add-zero = λ { true → refl ; false → refl }
  ; zero-add = λ _ → refl
  ; sub-self = λ { true → refl ; false → refl }
  ; sub-zero = λ { true → refl ; false → refl }
  ; add-sub = λ { true true → refl ; true false → refl ; false true → refl ; false false → refl }
  ; sub-eq-self = λ { true true () ; true false _ → refl ; false true () ; false false _ → refl }
  }

-- there the element 1 is fixed by 1 and by −1 = 1, and is not zero: sign-zero needs NoTwo
sign-zero-needs-noTwo : ((true && true) ≡ true) × (((mn bool2 true) && true) ≡ true) × ¬ (true ≡ false)
sign-zero-needs-noTwo = refl , (refl , (λ ()))

bool2-not-noTwo : ¬ NoTwo bool2
bool2-not-noTwo h = t≢f (h true refl)
  where
  t≢f : ¬ (true ≡ false)
  t≢f ()
