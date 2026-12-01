-- VR.Numbers.ZPoly — polynomial identities with integer coefficients, decided by the kernel. Twin of
-- ../ZTL/lean/ZPoly.lean (2026-11-27), module 3 of the Lean-checked check_none. An expression is normalised into a sorted
-- list of TERMS (a sorted list of variable indices with a dyadic coefficient), equal monomials MERGED and zero sums
-- DROPPED (cancellation); norm-sound proves, from the ring laws alone, that the normal form has the expression's value
-- in every ordered ring with a half; an identity is checked by the normal form of the difference being empty
-- (identity-sound) — a Boolean the kernel evaluates. Lean's `cond` branches are written here as functions of the
-- Booleans (insSel, merSel, …), so the proofs follow the same cases by their equations.
-- --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZPoly where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; znorm; beq; beq-sound; ble; and-split)
import VR.Numbers.ZNumBin as NB

open BZ
open D

-- polynomial expressions over variables numbered by ℕ, with dyadic constants
data PX : Set where
  xvar : ℕ → PX
  xcst : D → PX
  xadd xsub xmul : PX → PX → PX
  xpow : PX → ℕ → PX

-- substitution of expressions for variables
psubst : (ℕ → PX) → PX → PX
psubst σ (xvar i) = σ i
psubst σ (xcst c) = xcst c
psubst σ (xadd p q) = xadd (psubst σ p) (psubst σ q)
psubst σ (xsub p q) = xsub (psubst σ p) (psubst σ q)
psubst σ (xmul p q) = xmul (psubst σ p) (psubst σ q)
psubst σ (xpow p n) = xpow (psubst σ p) n

-- a term: a sorted list of variable indices (a monomial) and its dyadic coefficient
Term : Set
Term = List ℕ × D

blt : ℕ → ℕ → Bool
blt a b = ble (suc a) b

-- the monomial order: lexicographic on sorted index lists, a PREFIX counting as LARGER (kept by a common factor)
leA : List ℕ → List ℕ → Bool
leA [] [] = true
leA [] (_ ∷ _) = false
leA (_ ∷ _) [] = true
leA (i ∷ m) (j ∷ n) = if blt i j then true else (if blt j i then false else leA m n)

eqA : List ℕ → List ℕ → Bool
eqA [] [] = true
eqA [] (_ ∷ _) = false
eqA (_ ∷ _) [] = false
eqA (i ∷ m) (j ∷ n) = (beq i j) && (eqA m n)

eqA-eq : (m n : List ℕ) → eqA m n ≡ true → m ≡ n
eqA-eq [] [] _ = refl
eqA-eq [] (_ ∷ _) ()
eqA-eq (_ ∷ _) [] ()
eqA-eq (i ∷ m) (j ∷ n) h = cong₂ _∷_ (beq-sound i j (fst (and-split (beq i j) (eqA m n) h))) (eqA-eq m n (snd (and-split (beq i j) (eqA m n) h)))

-- a zero coefficient: both parts of the numerator zero
isZ : D → Bool
isZ c = beq (p (m c)) 0 && beq (n (m c)) 0

dnorm : D → D
dnorm d = dy (znorm (m d)) (e d)

one-D : D
one-D = dy (bz 1 0) 0

-- insert a term: before a larger monomial, MERGED into an equal one (zero sum dropped)
insSel : Term → Term → List Term → D → Bool → Bool → Bool → List Term → List Term
insSel t t' ps c true true l rec = ps
insSel t t' ps c true false l rec = (fst t' , c) ∷ ps
insSel t t' ps c false z true rec = t ∷ t' ∷ ps
insSel t t' ps c false z false rec = t' ∷ rec

insertT : Term → List Term → List Term
insertT t [] = t ∷ []
insertT t (t' ∷ ps) = insSel t t' ps c (eqA (fst t) (fst t')) (isZ c) (leA (fst t) (fst t')) (insertT t ps)
  where c = dnorm (dadd (snd t) (snd t'))

-- one step of the merge: t ∷ ps against q, with mp the merge of ps
merSel : Term → List Term → (List Term → List Term) → Term → List Term → D → Bool → Bool → Bool → List Term → List Term
merSel t ps mp u q c true true l rec = mp q
merSel t ps mp u q c true false l rec = (fst u , c) ∷ mp q
merSel t ps mp u q c false z true rec = t ∷ mp (u ∷ q)
merSel t ps mp u q c false z false rec = u ∷ rec

mergeAux : Term → List Term → (List Term → List Term) → List Term → List Term
mergeAux t ps mp [] = t ∷ ps
mergeAux t ps mp (u ∷ q) = merSel t ps mp u q c (eqA (fst t) (fst u)) (isZ c) (leA (fst t) (fst u)) (mergeAux t ps mp q)
  where c = dnorm (dadd (snd t) (snd u))

-- the MERGE of two sorted lists of terms
addP : List Term → List Term → List Term
addP [] q = q
addP (t ∷ ps) q = mergeAux t ps (addP ps) q

insertA : ℕ → List ℕ → List ℕ
insertA i [] = i ∷ []
insertA i (j ∷ ms) = if ble i j then i ∷ j ∷ ms else j ∷ insertA i ms

mergeA : List ℕ → List ℕ → List ℕ
mergeA [] ns = ns
mergeA (i ∷ ms) ns = insertA i (mergeA ms ns)

mulT : Term → Term → Term
mulT t u = mergeA (fst t) (fst u) , dnorm (dmul (snd t) (snd u))

mulTP : Term → List Term → List Term
mulTP t [] = []
mulTP t (u ∷ q) = mulT t u ∷ mulTP t q

mulP : List Term → List Term → List Term
mulP [] _ = []
mulP (t ∷ ps) q = addP (mulTP t q) (mulP ps q)

negP : List Term → List Term
negP [] = []
negP (t ∷ ps) = (fst t , dneg (snd t)) ∷ negP ps

powP : List Term → ℕ → List Term
powP ps zero = ([] , one-D) ∷ []
powP ps (suc k) = mulP ps (powP ps k)

cstSel : D → Bool → List Term
cstSel c true = []
cstSel c false = ([] , c) ∷ []

norm : PX → List Term
norm (xvar i) = (i ∷ [] , one-D) ∷ []
norm (xcst c) = cstSel (dnorm c) (isZ (dnorm c))
norm (xadd a b) = addP (norm a) (norm b)
norm (xsub a b) = addP (norm a) (negP (norm b))
norm (xmul a b) = mulP (norm a) (norm b)
norm (xpow a k) = powP (norm a) k

isEmpty : List Term → Bool
isEmpty [] = true
isEmpty (_ ∷ _) = false

-- the kernel's identity test: the normal form of e₁ − e₂ is empty
ident : PX → PX → Bool
ident e₁ e₂ = isEmpty (norm (xsub e₁ e₂))

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b)) where
    open NB.Read S half half-spec mul-nonneg using (nI; nI-congr; dv; dv-add; dv-mul; dv-neg; zv-norm)

    E : List A → ℕ → A
    E = envOf zer

    powS : A → ℕ → A
    powS x zero = one
    powS x (suc k) = mul x (powS x k)

    eval : (ℕ → A) → PX → A
    eval env (xvar i) = env i
    eval env (xcst c) = dv c
    eval env (xadd a b) = add (eval env a) (eval env b)
    eval env (xsub a b) = add (eval env a) (neg (eval env b))
    eval env (xmul a b) = mul (eval env a) (eval env b)
    eval env (xpow a k) = powS (eval env a) k

    powS-congr : {x y : A} → r x y → (k : ℕ) → r (powS x k) (powS y k)
    powS-congr h zero = r-refl one
    powS-congr h (suc k) = mul-congr h (powS-congr h k)

    eval-subst : (env : ℕ → A) (σ : ℕ → PX) (ex : PX) → r (eval env (psubst σ ex)) (eval (λ i → eval env (σ i)) ex)
    eval-subst env σ (xvar i) = r-refl _
    eval-subst env σ (xcst c) = r-refl _
    eval-subst env σ (xadd a b) = add-congr (eval-subst env σ a) (eval-subst env σ b)
    eval-subst env σ (xsub a b) = add-congr (eval-subst env σ a) (neg-congr (eval-subst env σ b))
    eval-subst env σ (xmul a b) = mul-congr (eval-subst env σ a) (eval-subst env σ b)
    eval-subst env σ (xpow a k) = powS-congr (eval-subst env σ a) k

    module At (env : ℕ → A) where
      evalA : List ℕ → A
      evalA [] = one
      evalA (i ∷ ms) = mul (env i) (evalA ms)

      evalT : Term → A
      evalT t = mul (dv (snd t)) (evalA (fst t))

      evalP : List Term → A
      evalP [] = zer
      evalP (t ∷ ps) = add (evalT t) (evalP ps)

      dv-dnorm : (d : D) → r (dv (dnorm d)) (dv d)
      dv-dnorm d = mul-congr (zv-norm (m d)) (r-refl _)

      zv-isZ : (c : D) → isZ c ≡ true → r (dv c) zer
      zv-isZ c h = r-trans (mul-congr (add-congr (nI-congr (beq-sound (p (m c)) 0 (fst hh))) (neg-congr (nI-congr (beq-sound (n (m c)) 0 (snd hh))))) (r-refl _))
        (eq-of-normC (E (NB.Read.hp S half half-spec mul-nonneg (e c) ∷ [])) (pmul (padd pzero (pneg pzero)) (atom 0)) pzero refl)
        where
        hh = and-split (beq (p (m c)) 0) (beq (n (m c)) 0) h

      -- the merged coefficient: (c_t + c_t')·A = t + t' when the monomials agree
      merge : (t t' : Term) → fst t ≡ fst t' → r (mul (dv (dnorm (dadd (snd t) (snd t')))) (evalA (fst t'))) (add (evalT t) (evalT t'))
      merge t t' ea = subst (λ L → r (mul (dv (dnorm (dadd (snd t) (snd t')))) (evalA (fst t'))) (add (mul (dv (snd t)) (evalA L)) (evalT t'))) (sym ea)
        (r-trans (mul-congr (r-trans (dv-dnorm (dadd (snd t) (snd t'))) (dv-add (snd t) (snd t'))) (r-refl _))
          (eq-of-normC (E (dv (snd t) ∷ dv (snd t') ∷ evalA (fst t') ∷ [])) (pmul (padd (atom 0) (atom 1)) (atom 2)) (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) refl))
        where
        open import Prelude.Nat using (subst)

      insSel-sound : (t t' : Term) (ps : List Term) (eb zb lb : Bool) (rec : List Term) →
        eb ≡ eqA (fst t) (fst t') → zb ≡ isZ (dnorm (dadd (snd t) (snd t'))) →
        r (evalP rec) (add (evalT t) (evalP ps)) →
        r (evalP (insSel t t' ps (dnorm (dadd (snd t) (snd t'))) eb zb lb rec)) (add (evalT t) (evalP (t' ∷ ps)))
      insSel-sound t t' ps true true lb rec he hz hrec =
        r-symm (r-trans (eq-of-normC (E (evalT t ∷ evalT t' ∷ evalP ps ∷ [])) (padd (atom 0) (padd (atom 1) (atom 2))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl)
          (r-trans (add-congr (r-trans (r-symm (merge t t' (eqA-eq (fst t) (fst t') (sym he))))
                                (r-trans (mul-congr (zv-isZ (dnorm (dadd (snd t) (snd t'))) (sym hz)) (r-refl _)) (zero-mul _))) (r-refl (evalP ps)))
            (zero-add (evalP ps))))
      insSel-sound t t' ps true false lb rec he hz hrec =
        r-trans (add-congr (merge t t' (eqA-eq (fst t) (fst t') (sym he))) (r-refl (evalP ps)))
          (eq-of-normC (E (evalT t ∷ evalT t' ∷ evalP ps ∷ [])) (padd (padd (atom 0) (atom 1)) (atom 2)) (padd (atom 0) (padd (atom 1) (atom 2))) refl)
      insSel-sound t t' ps false zb true rec he hz hrec = r-refl _
      insSel-sound t t' ps false zb false rec he hz hrec =
        r-trans (add-congr (r-refl (evalT t')) hrec)
          (eq-of-normC (E (evalT t ∷ evalT t' ∷ evalP ps ∷ [])) (padd (atom 1) (padd (atom 0) (atom 2))) (padd (atom 0) (padd (atom 1) (atom 2))) refl)

      insertT-sound : (t : Term) (ps : List Term) → r (evalP (insertT t ps)) (add (evalT t) (evalP ps))
      insertT-sound t [] = r-refl _
      insertT-sound t (t' ∷ ps) = insSel-sound t t' ps (eqA (fst t) (fst t')) (isZ (dnorm (dadd (snd t) (snd t')))) (leA (fst t) (fst t'))
        (insertT t ps) refl refl (insertT-sound t ps)

      merSel-sound : (t : Term) (ps : List Term) (mp : List Term → List Term) → ((q : List Term) → r (evalP (mp q)) (add (evalP ps) (evalP q))) →
        (u : Term) (q : List Term) (eb zb lb : Bool) (rec : List Term) →
        eb ≡ eqA (fst t) (fst u) → zb ≡ isZ (dnorm (dadd (snd t) (snd u))) →
        r (evalP rec) (add (add (evalT t) (evalP ps)) (evalP q)) →
        r (evalP (merSel t ps mp u q (dnorm (dadd (snd t) (snd u))) eb zb lb rec)) (add (add (evalT t) (evalP ps)) (evalP (u ∷ q)))
      merSel-sound t ps mp hmp u q true true lb rec he hz hrec =
        r-trans (hmp q) (r-symm (r-trans (eq-of-normC (E (evalT t ∷ evalP ps ∷ evalT u ∷ evalP q ∷ []))
            (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3))) refl)
          (r-trans (add-congr (r-trans (r-symm (merge t u (eqA-eq (fst t) (fst u) (sym he))))
                                (r-trans (mul-congr (zv-isZ (dnorm (dadd (snd t) (snd u))) (sym hz)) (r-refl _)) (zero-mul _))) (r-refl _))
            (zero-add _))))
      merSel-sound t ps mp hmp u q true false lb rec he hz hrec =
        r-trans (add-congr (merge t u (eqA-eq (fst t) (fst u) (sym he))) (hmp q))
          (eq-of-normC (E (evalT t ∷ evalP ps ∷ evalT u ∷ evalP q ∷ [])) (padd (padd (atom 0) (atom 2)) (padd (atom 1) (atom 3)))
            (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) refl)
      merSel-sound t ps mp hmp u q false zb true rec he hz hrec =
        r-trans (add-congr (r-refl (evalT t)) (hmp (u ∷ q)))
          (eq-of-normC (E (evalT t ∷ evalP ps ∷ evalP (u ∷ q) ∷ [])) (padd (atom 0) (padd (atom 1) (atom 2))) (padd (padd (atom 0) (atom 1)) (atom 2)) refl)
      merSel-sound t ps mp hmp u q false zb false rec he hz hrec =
        r-trans (add-congr (r-refl (evalT u)) hrec)
          (eq-of-normC (E (evalT t ∷ evalP ps ∷ evalT u ∷ evalP q ∷ [])) (padd (atom 2) (padd (padd (atom 0) (atom 1)) (atom 3)))
            (padd (padd (atom 0) (atom 1)) (padd (atom 2) (atom 3))) refl)

      mergeAux-sound : (t : Term) (ps : List Term) (mp : List Term → List Term) → ((q : List Term) → r (evalP (mp q)) (add (evalP ps) (evalP q))) →
        (q : List Term) → r (evalP (mergeAux t ps mp q)) (add (add (evalT t) (evalP ps)) (evalP q))
      mergeAux-sound t ps mp hmp [] = eq-of-normC (E (evalT t ∷ evalP ps ∷ [])) (padd (atom 0) (atom 1)) (padd (padd (atom 0) (atom 1)) pzero) refl
      mergeAux-sound t ps mp hmp (u ∷ q) = merSel-sound t ps mp hmp u q (eqA (fst t) (fst u)) (isZ (dnorm (dadd (snd t) (snd u)))) (leA (fst t) (fst u))
        (mergeAux t ps mp q) refl refl (mergeAux-sound t ps mp hmp q)

      addP-sound : (ps q : List Term) → r (evalP (addP ps q)) (add (evalP ps) (evalP q))
      addP-sound [] q = r-symm (zero-add (evalP q))
      addP-sound (t ∷ ps) q = mergeAux-sound t ps (addP ps) (addP-sound ps) q

      insertA-sound : (i : ℕ) (ms : List ℕ) → r (evalA (insertA i ms)) (mul (env i) (evalA ms))
      insertA-sound i [] = r-refl _
      insertA-sound i (j ∷ ms) = go (ble i j)
        where
        go : (b : Bool) → r (evalA (if b then i ∷ j ∷ ms else j ∷ insertA i ms)) (mul (env i) (evalA (j ∷ ms)))
        go true = r-refl _
        go false = r-trans (mul-congr (r-refl (env j)) (insertA-sound i ms))
          (eq-of-normC (E (env j ∷ env i ∷ evalA ms ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl)

      mergeA-sound : (ms ns : List ℕ) → r (evalA (mergeA ms ns)) (mul (evalA ms) (evalA ns))
      mergeA-sound [] ns = r-symm (one-mul (evalA ns))
      mergeA-sound (i ∷ ms) ns = r-trans (insertA-sound i (mergeA ms ns))
        (r-trans (mul-congr (r-refl (env i)) (mergeA-sound ms ns))
          (eq-of-normC (E (env i ∷ evalA ms ∷ evalA ns ∷ [])) (pmul (atom 0) (pmul (atom 1) (atom 2))) (pmul (pmul (atom 0) (atom 1)) (atom 2)) refl))

      mulT-sound : (t u : Term) → r (evalT (mulT t u)) (mul (evalT t) (evalT u))
      mulT-sound t u = r-trans (mul-congr (r-trans (dv-dnorm (dmul (snd t) (snd u))) (dv-mul (snd t) (snd u))) (mergeA-sound (fst t) (fst u)))
        (eq-of-normC (E (dv (snd t) ∷ dv (snd u) ∷ evalA (fst t) ∷ evalA (fst u) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3)))
          (pmul (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 3))) refl)

      mulTP-sound : (t : Term) (q : List Term) → r (evalP (mulTP t q)) (mul (evalT t) (evalP q))
      mulTP-sound t [] = eq-of-normC (E (evalT t ∷ [])) pzero (pmul (atom 0) pzero) refl
      mulTP-sound t (u ∷ q) = r-trans (add-congr (mulT-sound t u) (mulTP-sound t q))
        (eq-of-normC (E (evalT t ∷ evalT u ∷ evalP q ∷ [])) (padd (pmul (atom 0) (atom 1)) (pmul (atom 0) (atom 2))) (pmul (atom 0) (padd (atom 1) (atom 2))) refl)

      mulP-sound : (ps q : List Term) → r (evalP (mulP ps q)) (mul (evalP ps) (evalP q))
      mulP-sound [] q = r-symm (zero-mul (evalP q))
      mulP-sound (t ∷ ps) q = r-trans (addP-sound (mulTP t q) (mulP ps q))
        (r-trans (add-congr (mulTP-sound t q) (mulP-sound ps q))
          (eq-of-normC (E (evalT t ∷ evalP ps ∷ evalP q ∷ [])) (padd (pmul (atom 0) (atom 2)) (pmul (atom 1) (atom 2))) (pmul (padd (atom 0) (atom 1)) (atom 2)) refl))

      negP-sound : (ps : List Term) → r (evalP (negP ps)) (neg (evalP ps))
      negP-sound [] = eq-of-normC (E []) pzero (pneg pzero) refl
      negP-sound (t ∷ ps) = r-trans (add-congr (mul-congr (dv-neg (snd t)) (r-refl _)) (negP-sound ps))
        (eq-of-normC (E (dv (snd t) ∷ evalA (fst t) ∷ evalP ps ∷ [])) (padd (pmul (pneg (atom 0)) (atom 1)) (pneg (atom 2)))
          (pneg (padd (pmul (atom 0) (atom 1)) (atom 2))) refl)

      powP-sound : (ps : List Term) (k : ℕ) → r (evalP (powP ps k)) (powS (evalP ps) k)
      powP-sound ps zero = eq-of-normC (E (NB.Read.hp S half half-spec mul-nonneg 0 ∷ []))
        (padd (pmul (pmul (padd (padd pone pzero) (pneg pzero)) pone) pone) pzero) pone refl
      powP-sound ps (suc k) = r-trans (mulP-sound ps (powP ps k)) (mul-congr (r-refl _) (powP-sound ps k))

      cstSel-sound : (c : D) (b : Bool) → b ≡ isZ (dnorm c) → r (evalP (cstSel (dnorm c) b)) (dv c)
      cstSel-sound c true hz = r-symm (r-trans (r-symm (dv-dnorm c)) (zv-isZ (dnorm c) (sym hz)))
      cstSel-sound c false _ = r-trans (eq-of-normC (E (dv (dnorm c) ∷ [])) (padd (pmul (atom 0) pone) pzero) (atom 0) refl) (dv-dnorm c)

      norm-sound : (ex : PX) → r (evalP (norm ex)) (eval env ex)
      norm-sound (xvar i) = eq-of-normC (E (env i ∷ [])) (padd (pmul (pmul (padd (padd pone pzero) (pneg pzero)) pone) (pmul (atom 0) pone)) pzero) (atom 0) refl
      norm-sound (xcst c) = cstSel-sound c (isZ (dnorm c)) refl
      norm-sound (xadd a b) = r-trans (addP-sound (norm a) (norm b)) (add-congr (norm-sound a) (norm-sound b))
      norm-sound (xsub a b) = r-trans (addP-sound (norm a) (negP (norm b))) (add-congr (norm-sound a) (r-trans (negP-sound (norm b)) (neg-congr (norm-sound b))))
      norm-sound (xmul a b) = r-trans (mulP-sound (norm a) (norm b)) (mul-congr (norm-sound a) (norm-sound b))
      norm-sound (xpow a k) = r-trans (powP-sound (norm a) k) (powS-congr (norm-sound a) k)

      -- THE IDENTITY TEST IS SOUND: an accepted identity holds at every point, in every ordered ring with a half
      identity-sound : (e₁ e₂ : PX) → ident e₁ e₂ ≡ true → r (eval env e₁) (eval env e₂)
      identity-sound e₁ e₂ h = go (norm (xsub e₁ e₂)) refl h
        where
        go : (ps : List Term) → ps ≡ norm (xsub e₁ e₂) → isEmpty ps ≡ true → r (eval env e₁) (eval env e₂)
        go [] eq _ = r-trans (eq-of-normC (E (eval env e₁ ∷ eval env e₂ ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl)
          (r-trans (add-congr (r-symm (subst (λ z → r (evalP z) (eval env (xsub e₁ e₂))) (sym eq) (norm-sound (xsub e₁ e₂)))) (r-refl _)) (zero-add _))
          where
          open import Prelude.Nat using (subst)
        go (_ ∷ _) eq ()

-- the kernel, both ways: (x + y)² = x² + 2xy + y² is accepted, (x + y)² = x² + y² is not
private
  X Y : PX
  X = xvar 0
  Y = xvar 1

example-sq : ident (xpow (xadd X Y) 2) (xadd (xadd (xpow X 2) (xmul (xcst (dy (bz 2 0) 0)) (xmul X Y))) (xpow Y 2)) ≡ true
example-sq = refl

example-not : ident (xpow (xadd X Y) 2) (xadd (xpow X 2) (xpow Y 2)) ≡ false
example-not = refl
