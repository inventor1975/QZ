-- Q.GS — Gram–Schmidt as projections: the lattice of ALL symmetric projections, in every dimension, over any ordered
-- field with an inverse and a test for zero. Twin of research/qz/QZ12.lean (Logik1, 2026-11-28). step J q: the least
-- symmetric projection above J holding q (J itself if it holds q, else J plus the ray of the residual q − Jq);
-- gs over a list; join P Q = P, then the columns of Q (the LEAST upper bound); projLat (order p·q = p = q·p, 1 − P,
-- join, meet = ¬(¬P ∨ ¬Q)) satisfies Rep and Closed; born-prob-all: the Born weight is a probability on it with no
-- lattice handed over. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.GS where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Bridge using (NLat)
import Q.Range
open import Q.Born
open import Q.Ray using (ray; ip; ip-comm)
import Q.Ray
import Q.Comm
open import Prelude.Nat using (subst)

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  Vec : Set
  Vec = ℕ → α

  -- equal entry by entry on the index list
  veq : List ℕ → Vec → Vec → Set
  veq l u v = (i : ℕ) → i ∈ l → u i ≡ v i

  -- the matrix applied to the vector
  mv : List ℕ → Mat F → Vec → Vec
  mv l M v i = S l (λ k → mul (M i k) (v k))

  vsub : Vec → Vec → Vec
  vsub u v i = add (u i) (neg (v i))

  vzero : Vec
  vzero _ = zer

  -- a column of a matrix
  col : Mat F → ℕ → Vec
  col M j i = M i j

  mv-congr : (l : List ℕ) {M N : Mat F} {u v : Vec} → meq F l M N → veq l u v → veq l (mv l M u) (mv l N v)
  mv-congr l {M} {N} {u} {v} hM hv i hi = S-congr (λ k → mul (M i k) (u k)) (λ k → mul (N i k) (v k)) l
    (λ k hk → cong₂ mul (hM i k hi hk) (hv k hk))

  ip-congr : (l : List ℕ) {u u' v v' : Vec} → veq l u u' → veq l v v' → ip F l u v ≡ ip F l u' v'
  ip-congr l {u} {u'} {v} {v'} hu hv = S-congr (λ i → mul (u i) (v i)) (λ i → mul (u' i) (v' i)) l (λ i hi → cong₂ mul (hu i hi) (hv i hi))

  ip-zero-l : (l : List ℕ) {u : Vec} → veq l u vzero → (v : Vec) → ip F l u v ≡ zer
  ip-zero-l l {u} h v = S-all-zero F (λ i → mul (u i) (v i)) l (λ i hi → trans (cong (λ t → mul t (v i)) (h i hi)) (zero-mul (v i)))

  ip-add-r : (l : List ℕ) (u v w : Vec) → ip F l u (λ i → add (v i) (w i)) ≡ add (ip F l u v) (ip F l u w)
  ip-add-r l u v w = trans (S-congr _ (λ i → add (mul (u i) (v i)) (mul (u i) (w i))) l (λ i _ → mul-add (u i) (v i) (w i)))
    (S-add (λ i → mul (u i) (v i)) (λ i → mul (u i) (w i)) l)

  -- a symmetric matrix moves across the inner product: ⟨Mu, v⟩ = ⟨u, Mv⟩
  ip-mv-sym : (l : List ℕ) {M : Mat F} → symM F l M → (u v : Vec) → ip F l (mv l M u) v ≡ ip F l u (mv l M v)
  ip-mv-sym l {M} hs u v =
    trans (S-congr _ (λ i → S l (λ k → mul (mul (M i k) (u k)) (v i))) l (λ i _ → sym (S-mul-right (v i) (λ k → mul (M i k) (u k)) l)))
      (trans (S-swap (λ i k → mul (mul (M i k) (u k)) (v i)) l l)
        (S-congr _ _ l (λ k hk → trans (S-congr _ (λ i → mul (u k) (mul (M k i) (v i))) l
            (λ i hi → trans (cong (λ t → mul (mul t (u k)) (v i)) (hs i k hi hk)) (eq-of-normC (E ((M k i) ∷ (u k) ∷ (v i) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl)))
          (S-mul (u k) (λ i → mul (M k i) (v i)) l))))

  -- the product of two matrices acts as one after the other
  mv-mul : (l : List ℕ) (M N : Mat F) (v : Vec) (i : ℕ) → mv l (matMul F l M N) v i ≡ mv l M (mv l N v) i
  mv-mul l M N v i =
    trans (S-congr _ (λ k → S l (λ m → mul (mul (M i m) (N m k)) (v k))) l (λ k _ → sym (S-mul-right (v k) (λ m → mul (M i m) (N m k)) l)))
      (trans (S-swap (λ k m → mul (mul (M i m) (N m k)) (v k)) l l)
        (S-congr _ _ l (λ m _ → trans (S-congr _ (λ k → mul (M i m) (mul (N m k) (v k))) l (λ k _ → mul-assoc _ _ _))
          (S-mul (M i m) (λ k → mul (N m k) (v k)) l))))

  mv-add-mat : (l : List ℕ) (M N : Mat F) (v : Vec) (i : ℕ) → mv l (matAdd F M N) v i ≡ add (mv l M v i) (mv l N v i)
  mv-add-mat l M N v i = trans (S-congr _ (λ k → add (mul (M i k) (v k)) (mul (N i k) (v k))) l (λ k _ → add-mul _ _ _))
    (S-add (λ k → mul (M i k) (v k)) (λ k → mul (N i k) (v k)) l)

  mv-vsub : (l : List ℕ) (M : Mat F) (u v : Vec) (i : ℕ) → mv l M (vsub u v) i ≡ add (mv l M u i) (neg (mv l M v i))
  mv-vsub l M u v i = trans (S-congr _ (λ k → add (mul (M i k) (u k)) (neg (mul (M i k) (v k)))) l
      (λ k _ → trans (mul-add (M i k) (u k) (neg (v k))) (cong (add (mul (M i k) (u k))) (mul-neg (M i k) (v k)))))
    (trans (S-add (λ k → mul (M i k) (u k)) (λ k → neg (mul (M i k) (v k))) l) (cong (add (mv l M u i)) (S-neg (λ k → mul (M i k) (v k)) l)))

  -- the ray applied to a vector: (c·⟨r, v⟩)·r
  mv-ray : (l : List ℕ) (c : α) (r v : Vec) (i : ℕ) → mv l (ray F c r) v i ≡ mul (mul c (ip F l r v)) (r i)
  mv-ray l c r v i = trans (S-congr _ (λ k → mul (mul c (r i)) (mul (r k) (v k))) l
      (λ k _ → (eq-of-normC (E ((c) ∷ (r i) ∷ (r k) ∷ (v k) ∷ [])) (pmul (pmul (atom 0) (pmul (atom 1) (atom 2))) (atom 3)) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3))) refl)))
    (trans (S-mul (mul c (r i)) (λ k → mul (r k) (v k)) l) (eq-of-normC (E ((c) ∷ (r i) ∷ (ip F l r v) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (pmul (atom 0) (atom 2)) (atom 1)) refl))

  -- a matrix times a ray: (M·ray)_ij = (c·(Mr)_i)·r_j
  mat-ray : (l : List ℕ) (M : Mat F) (c : α) (r : Vec) (i j : ℕ) → matMul F l M (ray F c r) i j ≡ mul (mul c (mv l M r i)) (r j)
  mat-ray l M c r i j = trans (S-congr _ (λ k → mul (mul c (r j)) (mul (M i k) (r k))) l
      (λ k _ → (eq-of-normC (E ((M i k) ∷ (c) ∷ (r k) ∷ (r j) ∷ [])) (pmul (atom 0) (pmul (atom 1) (pmul (atom 2) (atom 3)))) (pmul (pmul (atom 1) (atom 3)) (pmul (atom 0) (atom 2))) refl)))
    (trans (S-mul (mul c (r j)) (λ k → mul (M i k) (r k)) l) (eq-of-normC (E ((c) ∷ (r j) ∷ (mv l M r i) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (pmul (atom 0) (atom 2)) (atom 1)) refl))

  -- a ray times a symmetric matrix: (ray·M)_ij = (c·r_i)·(Mr)_j
  ray-mat : (l : List ℕ) {M : Mat F} → symM F l M → (c : α) (r : Vec) (i j : ℕ) → j ∈ l →
    matMul F l (ray F c r) M i j ≡ mul (mul c (r i)) (mv l M r j)
  ray-mat l {M} hs c r i j hj = trans (S-congr _ (λ k → mul (mul c (r i)) (mul (M j k) (r k))) l
      (λ k hk → trans (cong (mul (mul c (mul (r i) (r k)))) (hs k j hk hj)) (eq-of-normC (E ((c) ∷ (r i) ∷ (r k) ∷ (M j k) ∷ [])) (pmul (pmul (atom 0) (pmul (atom 1) (atom 2))) (atom 3)) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 3) (atom 2))) refl)))
    (S-mul (mul c (r i)) (λ k → mul (M j k) (r k)) l)

  -- ── a sum of squares that is zero ──
  zero-of-sum : {a b : α} → le zer a → le zer b → add a b ≡ zer → a ≡ zer
  zero-of-sum {a} {b} ha hb h = le-antisymm (le-subst F (add-zero a) h (add-le-add (le-refl a) hb)) ha

  -- ⟨r, r⟩ = 0 → r is zero on the index list
  zero-of-ip-self : (r : Vec) (l : List ℕ) → ip F l r r ≡ zer → veq l r vzero
  zero-of-ip-self r [] _ _ ()
  zero-of-ip-self r (i ∷ l) h k hk = go hk
    where
    hs : le zer (S l (λ k → mul (r k) (r k)))
    hs = S-nonneg (λ k → mul (r k) (r k)) l (λ k _ → sq-nonneg (r k))
    h1 : mul (r i) (r i) ≡ zer
    h1 = zero-of-sum (sq-nonneg (r i)) hs h
    h2 : S l (λ k → mul (r k) (r k)) ≡ zer
    h2 = trans (sym (zero-add _)) (trans (cong (λ t → add t (S l (λ k → mul (r k) (r k)))) (sym h1)) h)
    hi0 : r i ≡ zer
    hi0 with mul-eq-zero h1
    ... | inl e = e
    ... | inr e = e
    go : k ∈ (i ∷ l) → r k ≡ zer
    go here = hi0
    go (there hk') = zero-of-ip-self r l h2 k hk'

  -- ── one step: a projection and a vector ──

  -- an inverse and a test for zero (the kernel's ordered field has neither as a law)
  record Inv : Set where
    field
      inv : α → α
      mul-inv : {a : α} → ¬ (a ≡ zer) → mul a (inv a) ≡ one
      dec : (a : α) → Dec (a ≡ zer)
  open Inv

  -- a symmetric projection
  record Good (l : List ℕ) (hn : NoDup F l) (J : Mat F) : Set where
    field
      sy : symM F l J
      pr : Theory.IsP (matAlg F l hn) J
  open Good

  -- what J does not hold of q: q − Jq
  resid : List ℕ → Mat F → Vec → Vec
  resid l J q = vsub q (mv l J q)

  pickM : {P : Set} → Dec P → Mat F → Mat F → Mat F
  pickM (yes _) A B = A
  pickM (no _) A B = B

  -- THE STEP: J when q is already held, else J plus the ray of the residual
  step : Inv → List ℕ → Mat F → Vec → Mat F
  step I l J q = pickM (dec I (ip F l (resid l J q) (resid l J q))) J
    (matAdd F J (ray F (inv I (ip F l (resid l J q) (resid l J q))) (resid l J q)))

  step-zero : (I : Inv) (l : List ℕ) (J : Mat F) (q : Vec) → ip F l (resid l J q) (resid l J q) ≡ zer → step I l J q ≡ J
  step-zero I l J q h = go (dec I (ip F l (resid l J q) (resid l J q)))
    where
    go : (d : Dec (ip F l (resid l J q) (resid l J q) ≡ zer)) → pickM d J (matAdd F J (ray F (inv I (ip F l (resid l J q) (resid l J q))) (resid l J q))) ≡ J
    go (yes _) = refl
    go (no n) = ⊥-elim (n h)

  step-pos : (I : Inv) (l : List ℕ) (J : Mat F) (q : Vec) → ¬ (ip F l (resid l J q) (resid l J q) ≡ zer) →
    step I l J q ≡ matAdd F J (ray F (inv I (ip F l (resid l J q) (resid l J q))) (resid l J q))
  step-pos I l J q h = go (dec I (ip F l (resid l J q) (resid l J q)))
    where
    go : (d : Dec (ip F l (resid l J q) (resid l J q) ≡ zer)) →
      pickM d J (matAdd F J (ray F (inv I (ip F l (resid l J q) (resid l J q))) (resid l J q))) ≡ matAdd F J (ray F (inv I (ip F l (resid l J q) (resid l J q))) (resid l J q))
    go (yes e) = ⊥-elim (h e)
    go (no _) = refl

  module Steps (I : Inv) (l : List ℕ) (hn : NoDup F l) where
    open Theory (matAlg F l hn)

    rr : Mat F → Vec → α
    rr J q = ip F l (resid l J q) (resid l J q)

    cc : Mat F → Vec → α
    cc J q = inv I (rr J q)

    -- J kills the residual: J(q − Jq) = Jq − JJq = 0
    J-resid : {J : Mat F} → Good l hn J → (q : Vec) → veq l (mv l J (resid l J q)) vzero
    J-resid {J} G q i hi = trans (mv-vsub l J q (mv l J q) i) (trans (cong (λ t → add (mv l J q i) (neg t)) e) (add-neg (mv l J q i)))
      where
      e : mv l J (mv l J q) i ≡ mv l J q i
      e = trans (sym (mv-mul l J J q i)) (mv-congr l (pr G) (λ _ _ → refl) i hi)

    -- so the ray of the residual is orthogonal to J
    resid-orth : {J : Mat F} → Good l hn J → (q : Vec) (c : α) → Orth J (ray F c (resid l J q))
    resid-orth {J} G q c =
      (λ i j hi _ → trans (mat-ray l J c (resid l J q) i j) (trans (cong (λ t → mul (mul c t) (resid l J q j)) (J-resid G q i hi))
        (eq-of-normC (E ((c) ∷ (resid l J q j) ∷ [])) (pmul (pmul (atom 0) pzero) (atom 1)) pzero refl))) ,
      (λ i j _ hj → trans (ray-mat l (sy G) c (resid l J q) i j hj) (trans (cong (mul (mul c (resid l J q i))) (J-resid G q j hj)) (mul-zero _)))

    inv-unit : {x : α} → ¬ (x ≡ zer) → mul (inv I x) x ≡ one
    inv-unit {x} h = trans (mul-comm (inv I x) x) (mul-inv I h)

    -- the step keeps a symmetric projection
    good-step : {J : Mat F} → Good l hn J → (q : Vec) → Good l hn (step I l J q)
    good-step {J} G q = go (dec I (rr J q))
      where
      go : Dec (rr J q ≡ zer) → Good l hn (step I l J q)
      go (yes h) = subst (Good l hn) (sym (step-zero I l J q h)) G
      go (no h) = subst (Good l hn) (sym (step-pos I l J q h))
        (record { sy = λ i j hi hj → cong₂ add (sy G i j hi hj) (Q.Ray.ray-sym F l (cc J q) (resid l J q) i j hi hj)
                ; pr = isP-add (pr G) (Q.Ray.ray-isP F l hn (cc J q) (resid l J q) (inv-unit h)) (resid-orth G q (cc J q)) })

    -- the step is above J
    le-step : {J : Mat F} → Good l hn J → (q : Vec) → Le J (step I l J q)
    le-step {J} G q = go (dec I (rr J q))
      where
      go : Dec (rr J q ≡ zer) → Le J (step I l J q)
      go (yes h) = subst (Le J) (sym (step-zero I l J q h)) (pr G , pr G)
      go (no h) = subst (Le J) (sym (step-pos I l J q h)) (le-add-l (pr G) (resid-orth G q (cc J q)))

    -- THE STEP HOLDS q
    step-fixes : {J : Mat F} → Good l hn J → (q : Vec) → veq l (mv l (step I l J q) q) q
    step-fixes {J} G q = go (dec I (rr J q))
      where
      go : Dec (rr J q ≡ zer) → veq l (mv l (step I l J q) q) q
      go (yes h) = subst (λ M → veq l (mv l M q) q) (sym (step-zero I l J q h))
        (λ i hi → sym (trans (eq-neg-of-add (zero-of-ip-self (resid l J q) l h i hi)) (neg-neg (mv l J q i))))
      go (no h) = subst (λ M → veq l (mv l M q) q) (sym (step-pos I l J q h)) fix
        where
        hq : veq l q (λ k → add (resid l J q k) (mv l J q k))
        hq k _ = (eq-of-normC (E ((q k) ∷ (mv l J q k) ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl)
        e0 : ip F l (resid l J q) (mv l J q) ≡ zer
        e0 = trans (sym (ip-mv-sym l (sy G) (resid l J q) q)) (ip-zero-l l (J-resid G q) q)
        e1 : ip F l (resid l J q) q ≡ rr J q
        e1 = trans (ip-congr l (λ _ _ → refl) hq) (trans (ip-add-r l (resid l J q) (resid l J q) (mv l J q)) (trans (cong (add (rr J q)) e0) (add-zero _)))
        fix : veq l (mv l (matAdd F J (ray F (cc J q) (resid l J q))) q) q
        fix i hi = trans (mv-add-mat l J (ray F (cc J q) (resid l J q)) q i)
          (trans (cong (add (mv l J q i)) (trans (mv-ray l (cc J q) (resid l J q) q i)
            (trans (cong (λ t → mul (mul (cc J q) t) (resid l J q i)) e1) (trans (cong (λ t → mul t (resid l J q i)) (inv-unit h)) (one-mul _)))))
            (eq-of-normC (E ((mv l J q i) ∷ (q i) ∷ [])) (padd (atom 0) (padd (atom 1) (pneg (atom 0)))) (atom 1) refl))

    -- …and keeps what J held
    step-keeps : {J : Mat F} → Good l hn J → (q : Vec) {u : Vec} → veq l (mv l J u) u → veq l (mv l (step I l J q) u) u
    step-keeps {J} G q {u} hu = go (dec I (rr J q))
      where
      go : Dec (rr J q ≡ zer) → veq l (mv l (step I l J q) u) u
      go (yes h) = subst (λ M → veq l (mv l M u) u) (sym (step-zero I l J q h)) hu
      go (no h) = subst (λ M → veq l (mv l M u) u) (sym (step-pos I l J q h)) keep
        where
        e0 : ip F l (resid l J q) u ≡ zer
        e0 = trans (ip-congr l (λ _ _ → refl) (λ k hk → sym (hu k hk))) (trans (sym (ip-mv-sym l (sy G) (resid l J q) u)) (ip-zero-l l (J-resid G q) u))
        keep : veq l (mv l (matAdd F J (ray F (cc J q) (resid l J q))) u) u
        keep i hi = trans (mv-add-mat l J (ray F (cc J q) (resid l J q)) u i)
          (trans (cong (add (mv l J u i)) (trans (mv-ray l (cc J q) (resid l J q) u i)
            (trans (cong (λ t → mul (mul (cc J q) t) (resid l J q i)) e0) (eq-of-normC (E ((cc J q) ∷ (resid l J q i) ∷ [])) (pmul (pmul (atom 0) pzero) (atom 1)) pzero refl))))
            (trans (add-zero _) (hu i hi)))

    -- THE STEP IS THE LEAST: a symmetric projection above J that holds q is above the step
    step-least : {J R : Mat F} → Good l hn R → (q : Vec) → Le J R → veq l (mv l R q) q → Le (step I l J q) R
    step-least {J} {R} GR q hJR hq = go (dec I (rr J q))
      where
      go : Dec (rr J q ≡ zer) → Le (step I l J q) R
      go (yes h) = subst (λ M → Le M R) (sym (step-zero I l J q h)) hJR
      go (no h) = subst (λ M → Le M R) (sym (step-pos I l J q h)) (add-le hJR (p1 , p2))
        where
        hRr : veq l (mv l R (resid l J q)) (resid l J q)
        hRr i hi = trans (mv-vsub l R q (mv l J q) i) (cong₂ (λ a b → add a (neg b)) (hq i hi) e)
          where
          e : mv l R (mv l J q) i ≡ mv l J q i
          e = trans (sym (mv-mul l R J q i)) (mv-congr l (snd hJR) (λ _ _ → refl) i hi)
        p1 : meq F l (matMul F l (ray F (cc J q) (resid l J q)) R) (ray F (cc J q) (resid l J q))
        p1 i j _ hj = trans (ray-mat l (sy GR) (cc J q) (resid l J q) i j hj) (trans (cong (mul (mul (cc J q) (resid l J q i))) (hRr j hj)) (mul-assoc _ _ _))
        p2 : meq F l (matMul F l R (ray F (cc J q) (resid l J q))) (ray F (cc J q) (resid l J q))
        p2 i j hi _ = trans (mat-ray l R (cc J q) (resid l J q) i j) (trans (cong (λ t → mul (mul (cc J q) t) (resid l J q j)) (hRr i hi)) (mul-assoc _ _ _))

    -- ── many vectors, one after another ──
    gs : Mat F → List Vec → Mat F
    gs J [] = J
    gs J (q ∷ qs) = gs (step I l J q) qs

    AllFixed : Mat F → List Vec → Set
    AllFixed M [] = ⊤
    AllFixed M (q ∷ qs) = veq l (mv l M q) q × AllFixed M qs

    le-refl-good : {J : Mat F} → Good l hn J → Le J J
    le-refl-good G = pr G , pr G

    hA : Q.Comm.Algebra.Assoc (matAlg F l hn)
    hA = Q.Comm.mat-assoc F l hn

    le-trans-m : {p q r : Mat F} → Le p q → Le q r → Le p r
    le-trans-m {p} {q} {r} h1 h2 =
      Alg.≈-trans (matAlg F l hn) (Alg.mul-congr (matAlg F l hn) (Alg.≈-sym (matAlg F l hn) (fst h1)) (Alg.≈-refl (matAlg F l hn) r))
        (Alg.≈-trans (matAlg F l hn) (hA p q r) (Alg.≈-trans (matAlg F l hn) (Alg.mul-congr (matAlg F l hn) (Alg.≈-refl (matAlg F l hn) p) (fst h2)) (fst h1))) ,
      Alg.≈-trans (matAlg F l hn) (Alg.mul-congr (matAlg F l hn) (Alg.≈-refl (matAlg F l hn) r) (Alg.≈-sym (matAlg F l hn) (snd h1)))
        (Alg.≈-trans (matAlg F l hn) (Alg.≈-sym (matAlg F l hn) (hA r q p)) (Alg.≈-trans (matAlg F l hn) (Alg.mul-congr (matAlg F l hn) (snd h2) (Alg.≈-refl (matAlg F l hn) p)) (snd h1)))

    gs-good : (qs : List Vec) {J : Mat F} → Good l hn J → Good l hn (gs J qs)
    gs-good [] G = G
    gs-good (q ∷ qs) G = gs-good qs (good-step G q)

    gs-le : (qs : List Vec) {J : Mat F} → Good l hn J → Le J (gs J qs)
    gs-le [] G = le-refl-good G
    gs-le (q ∷ qs) G = le-trans-m (le-step G q) (gs-le qs (good-step G q))

    gs-keeps : (qs : List Vec) {J : Mat F} → Good l hn J → {u : Vec} → veq l (mv l J u) u → veq l (mv l (gs J qs) u) u
    gs-keeps [] _ hu = hu
    gs-keeps (q ∷ qs) G hu = gs-keeps qs (good-step G q) (step-keeps G q hu)

    gs-fixes : (qs : List Vec) {J : Mat F} → Good l hn J → AllFixed (gs J qs) qs
    gs-fixes [] _ = tt
    gs-fixes (q ∷ qs) G = gs-keeps qs (good-step G q) (step-fixes G q) , gs-fixes qs (good-step G q)

    gs-least : {R : Mat F} → Good l hn R → (qs : List Vec) {J : Mat F} → Le J R → AllFixed R qs → Le (gs J qs) R
    gs-least GR [] h _ = h
    gs-least GR (q ∷ qs) h hf = gs-least GR qs (step-least GR q h (fst hf)) (snd hf)

    -- ── the join of two projections ──
    cols : Mat F → List ℕ → List Vec
    cols Q [] = []
    cols Q (j ∷ js) = col Q j ∷ cols Q js

    -- THE JOIN: P, then the columns of Q
    join : Mat F → Mat F → Mat F
    join P Q = gs P (cols Q l)

    allFixed-cols : {M Q : Mat F} (js : List ℕ) → AllFixed M (cols Q js) → (j : ℕ) → j ∈ js → veq l (mv l M (col Q j)) (col Q j)
    allFixed-cols [] _ _ ()
    allFixed-cols (j0 ∷ js) h .j0 here = fst h
    allFixed-cols (j0 ∷ js) h j (there hj) = allFixed-cols js (snd h) j hj

    cols-allFixed : {M Q : Mat F} (js : List ℕ) → ((j : ℕ) → j ∈ js → veq l (mv l M (col Q j)) (col Q j)) → AllFixed M (cols Q js)
    cols-allFixed [] _ = tt
    cols-allFixed (j0 ∷ js) h = h j0 here , cols-allFixed js (λ j hj → h j (there hj))

    -- a matrix that holds the columns of Q, both symmetric: Q is a part of it
    le-of-cols : {M Q : Mat F} → symM F l M → symM F l Q → ((j : ℕ) → j ∈ l → veq l (mv l M (col Q j)) (col Q j)) → Le Q M
    le-of-cols {M} {Q} sM sQ h = lq , hMQ
      where
      hMQ : meq F l (matMul F l M Q) Q
      hMQ i j hi hj = h j hj i hi
      lq : meq F l (matMul F l Q M) Q
      lq i j hi hj = trans (S-congr (λ k → mul (Q i k) (M k j)) (λ k → mul (M j k) (Q k i)) l
          (λ k hk → trans (cong₂ mul (sQ i k hi hk) (sM k j hk hj)) (mul-comm (Q k i) (M j k))))
        (trans (hMQ j i hj hi) (sQ j i hj hi))

    -- …and the other way: a part of M has its columns held by M
    cols-of-le : {M Q : Mat F} → Le Q M → (j : ℕ) → j ∈ l → veq l (mv l M (col Q j)) (col Q j)
    cols-of-le h j hj i hi = snd h i j hi hj

    join-good : {P Q : Mat F} → Good l hn P → Good l hn (join P Q)
    join-good {P} {Q} GP = gs-good (cols Q l) GP

    -- P ≤ P ∨ Q
    le-join-l : {P Q : Mat F} → Good l hn P → Le P (join P Q)
    le-join-l {P} {Q} GP = gs-le (cols Q l) GP

    -- Q ≤ P ∨ Q
    le-join-r : {P Q : Mat F} → Good l hn P → Good l hn Q → Le Q (join P Q)
    le-join-r {P} {Q} GP GQ = le-of-cols (sy (join-good {P} {Q} GP)) (sy GQ) (allFixed-cols l (gs-fixes (cols Q l) GP))

    -- THE JOIN IS THE LEAST UPPER BOUND among the symmetric projections
    join-le : {P Q R : Mat F} → Good l hn R → Le P R → Le Q R → Le (join P Q) R
    join-le {P} {Q} {R} GR hP hQ = gs-least GR (cols Q l) hP (cols-allFixed l (cols-of-le hQ))

    -- ── the lattice of ALL symmetric projections ──
    private
      R = matAlg F l hn

    -- ¬ is antitone: p ≤ q → 1 − q ≤ 1 − p
    ng-anti : {p q : Mat F} → Le p q → Le (ng q) (ng p)
    ng-anti {p} {q} h =
      Alg.≈-trans R (Alg.mul-sub R (Alg.sub R (Alg.one R) q) (Alg.one R) p)
        (Alg.≈-trans R (Alg.sub-congr R (Alg.mul-one R _) (Alg.≈-trans R (Alg.sub-mul R (Alg.one R) q p) (Alg.≈-trans R (Alg.sub-congr R (Alg.one-mul R p) (snd h)) (Alg.sub-self R p))))
          (Alg.sub-zero R _)) ,
      Alg.≈-trans R (Alg.sub-mul R (Alg.one R) p (Alg.sub R (Alg.one R) q))
        (Alg.≈-trans R (Alg.sub-congr R (Alg.one-mul R _) (Alg.≈-trans R (Alg.mul-sub R p (Alg.one R) q) (Alg.≈-trans R (Alg.sub-congr R (Alg.mul-one R p) (fst h)) (Alg.sub-self R p))))
          (Alg.sub-zero R _))

    -- every projection is a part of 1
    le-one : (p : Mat F) → Le p (matOne F)
    le-one p = Alg.mul-one R p , Alg.one-mul R p

    -- 1 − (1 − P) = P, entry by entry
    mat-ng-ng : (P : Mat F) → meq F l (matSub F (matOne F) (matSub F (matOne F) P)) P
    mat-ng-ng P i j _ _ = (eq-of-normC (E ((matOne F i j) ∷ (P i j) ∷ [])) (padd (atom 0) (pneg (padd (atom 0) (pneg (atom 1))))) (atom 1) refl)

    one-sym : symM F l (matOne F)
    one-sym i j _ _ = go (i ≟ℕ j)
      where
      go : Dec (i ≡ j) → matOne F i j ≡ matOne F j i
      go (yes e) = trans (δ-eq F e) (sym (δ-eq F (sym e)))
      go (no n) = trans (δ-ne F n) (sym (δ-ne F (λ e → n (sym e))))

    good-one : Good l hn (matOne F)
    good-one = record { sy = one-sym ; pr = Alg.mul-one R (matOne F) }

    good-zero : Good l hn (matZero F)
    good-zero = record { sy = λ _ _ _ _ → refl ; pr = Q.Ray.zero-isP F l hn }

    good-ng : {P : Mat F} → Good l hn P → Good l hn (matSub F (matOne F) P)
    good-ng {P} G = record { sy = λ i j hi hj → cong₂ (λ a b → add a (neg b)) (one-sym i j hi hj) (sy G i j hi hj) ; pr = isP-ng (pr G) }

    good-add : {P Q : Mat F} → Good l hn P → Good l hn Q → Orth P Q → Good l hn (matAdd F P Q)
    good-add {P} {Q} GP GQ h = record { sy = λ i j hi hj → cong₂ add (sy GP i j hi hj) (sy GQ i j hi hj) ; pr = isP-add (pr GP) (pr GQ) h }

    open Q.Comm.Algebra (matAlg F l hn) using (Cm; mul-le-l; mul-le-r; le-mul; module InLat)

    -- the product of two commuting symmetric projections is one
    good-mul : {P Q : Mat F} → Good l hn P → Good l hn Q → Cm P Q → Good l hn (matMul F l P Q)
    good-mul {P} {Q} GP GQ h = record
      { sy = λ i j hi hj → trans (h i j hi hj) (S-congr (λ k → mul (Q i k) (P k j)) (λ k → mul (P j k) (Q k i)) l
          (λ k hk → trans (cong₂ mul (sy GQ i k hi hk) (sy GP k j hk hj)) (mul-comm (Q k i) (P j k))))
      ; pr = fst (le-mul hA (mul-le-l hA (pr GP) h) (mul-le-r hA (pr GQ) h)) }

    -- a symmetric projection of the matrices over the index list
    Proj : Set
    Proj = Σ (Mat F) (Good l hn)

    -- THE LATTICE OF ALL SYMMETRIC PROJECTIONS
    projLat : NLat Proj
    projLat = record
      { _≤_ = λ x y → Le (fst x) (fst y)
      ; meet = λ x y → matSub F (matOne F) (join (matSub F (matOne F) (fst x)) (matSub F (matOne F) (fst y))) ,
          good-ng (join-good {matSub F (matOne F) (fst x)} {matSub F (matOne F) (fst y)} (good-ng (snd x)))
      ; join = λ x y → join (fst x) (fst y) , join-good {fst x} {fst y} (snd x)
      ; ng = λ x → matSub F (matOne F) (fst x) , good-ng (snd x)
      ; tp = matOne F , good-one
      ; bt = matZero F , good-zero
      ; le-trans = λ h1 h2 → le-trans-m h1 h2
      ; meet-le-l = λ x y → le-congr (λ _ _ _ _ → refl) (mat-ng-ng (fst x))
          (ng-anti (le-join-l {matSub F (matOne F) (fst x)} {matSub F (matOne F) (fst y)} (good-ng (snd x))))
      ; meet-le-r = λ x y → le-congr (λ _ _ _ _ → refl) (mat-ng-ng (fst y))
          (ng-anti (le-join-r {matSub F (matOne F) (fst x)} {matSub F (matOne F) (fst y)} (good-ng (snd x)) (good-ng (snd y))))
      ; le-meet = λ {s} {a} {b} h1 h2 → le-congr (mat-ng-ng (fst s)) (λ _ _ _ _ → refl)
          (ng-anti (join-le {matSub F (matOne F) (fst a)} {matSub F (matOne F) (fst b)} (good-ng (snd s)) (ng-anti h1) (ng-anti h2)))
      ; le-join-l = λ x y → le-join-l {fst x} {fst y} (snd x)
      ; le-join-r = λ x y → le-join-r {fst x} {fst y} (snd x) (snd y)
      ; join-le = λ {a} {b} {c} h1 h2 → join-le {fst a} {fst b} {fst c} (snd c) h1 h2
      ; anti = λ h → ng-anti h
      ; le-nn = λ x → le-congr (λ _ _ _ _ → refl) (λ i j hi hj → sym (mat-ng-ng (fst x) i j hi hj)) (le-refl-good (snd x))
      ; le-top = λ s → le-one (fst s)
      ; le-neg-bot = λ s → le-congr (λ _ _ _ _ → refl) (λ i j hi hj → sym (Alg.sub-zero R (matOne F) i j hi hj)) (le-one (fst s))
      }

    open OnLat projLat

    -- it is a lattice of projections in the sense of Q.Proj (it holds every sum of orthogonal members)…
    projRep : Rep
    projRep = record
      { e = fst ; isP = λ x → pr (snd x) ; le-to = λ h → h ; le-of = λ h → h
      ; neg = λ _ _ _ _ _ → refl ; e-top = λ _ _ _ _ → refl ; e-bot = λ _ _ _ _ → refl
      ; sum = λ x y h → (matAdd F (fst x) (fst y) , good-add (snd x) (snd y) h) , (λ _ _ _ _ → refl) }

    open InLat projLat using (Closed; comm-split; split-comm)

    -- …and of Q.Comm (it holds every product of commuting members)
    proj-closed : Closed projRep
    proj-closed x y h = (matMul F l (fst x) (fst y) , good-mul (snd x) (snd y) h) , (λ _ _ _ _ → refl)

    -- THE BORN WEIGHT IS A PROBABILITY OF LAYER 3 ON THE LATTICE OF ALL SYMMETRIC PROJECTIONS, in every dimension
    born-prob-all : (mm : MinMax F) (ψ : Vec) → Q.Range.Range.Prob projLat (scale F mm (WithL.N F l hn mm ψ))
    born-prob-all mm ψ = WithL.born-prob F l hn mm ψ projLat projRep (λ x → sy (snd x))

    -- A STATE SPLITS ALONG A QUESTION EXACTLY WHEN THE PROJECTIONS COMMUTE, in that lattice
    splits-iff-comm : (s a : Proj) →
      (NLat._≤_ projLat s (NLat.join projLat (NLat.meet projLat s a) (NLat.meet projLat s (NLat.ng projLat a)))) ↔ Cm (fst s) (fst a)
    splits-iff-comm s a = mk↔ (λ h → split-comm projRep s a h) (λ h → comm-split hA projRep proj-closed s a h)
