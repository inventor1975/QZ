-- Q.Born — the Born weight on matrices is a probability of layer 3. Twin of research/qz/QZ8.lean (Logik1,
-- 2026-11-28). n×n matrices over the kernel's ordered field (Q.OF) are an algebra of Q.Proj (matAlg; equality entry
-- by entry on an index list with no index twice); a symmetric projection is PᵀP (sym-proj-rtr), so ψᵀPψ ≥ 0
-- (born-nonneg, from ZRound's qf-rtr-nonneg); the Born weight ψ ↦ ψᵀPψ is a weight of Q.Proj (bornWt) with ψᵀψ for
-- "one"; born-prob: a Q.Range probability on EVERY lattice of symmetric projections (Rep); born-split: additive along
-- a splitting. Not proved here (as in Lean): that every subspace has such a projection (that is QZ12/QZ14).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Born where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.Bridge using (NLat)
open import Q.Range using (Scale)
import Q.Range
open import Q.OF
open import Q.Proj using (Alg)
import Q.Proj

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  Mat : Set
  Mat = ℕ → ℕ → α

  -- equal entry by entry on the index list
  meq : List ℕ → Mat → Mat → Set
  meq l M N = (i j : ℕ) → i ∈ l → j ∈ l → M i j ≡ N i j

  matAdd matSub : Mat → Mat → Mat
  matAdd M N i j = add (M i j) (N i j)
  matSub M N i j = add (M i j) (neg (N i j))

  matMul : List ℕ → Mat → Mat → Mat
  matMul l M N i j = S l (λ k → mul (M i k) (N k j))

  matZero : Mat
  matZero _ _ = zer

  pickA : {P : Set} → Dec P → α → α → α
  pickA (yes _) x y = x
  pickA (no _) x y = y

  δ : ℕ → ℕ → α
  δ i j = pickA (i ≟ℕ j) one zer

  matOne : Mat
  matOne = δ

  δ-eq : {i j : ℕ} → i ≡ j → δ i j ≡ one
  δ-eq {i} {j} e = go (i ≟ℕ j)
    where
    go : (d : Dec (i ≡ j)) → pickA d one zer ≡ one
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne e)

  δ-ne : {i j : ℕ} → ¬ (i ≡ j) → δ i j ≡ zer
  δ-ne {i} {j} ne = go (i ≟ℕ j)
    where
    go : (d : Dec (i ≡ j)) → pickA d one zer ≡ zer
    go (yes e) = ⊥-elim (ne e)
    go (no _) = refl

  -- no index twice
  NoDup : List ℕ → Set
  NoDup [] = ⊤
  NoDup (i ∷ l) = ¬ (i ∈ l) × NoDup l

  mem-tail : {u v : ℕ} {l : List ℕ} → u ∈ (v ∷ l) → ¬ (u ≡ v) → u ∈ l
  mem-tail here ne = ⊥-elim (ne refl)
  mem-tail (there h) ne = h

  S-all-zero : (f : ℕ → α) (l : List ℕ) → ((k : ℕ) → k ∈ l → f k ≡ zer) → S l f ≡ zer
  S-all-zero f l h = trans (S-congr f (λ _ → zer) l h) (S-zero l)

  -- Σ_k f(k)·δ(k, j) = f(j)
  S-delta : (f : ℕ → α) (j : ℕ) (l : List ℕ) → NoDup l → j ∈ l → S l (λ k → mul (f k) (δ k j)) ≡ f j
  S-delta f j [] _ ()
  S-delta f j (i ∷ l) (ni , hn) hj = go (i ≟ℕ j)
    where
    go : Dec (i ≡ j) → add (mul (f i) (δ i j)) (S l (λ k → mul (f k) (δ k j))) ≡ f j
    go (yes e) = trans (cong₂ add (trans (cong (mul (f i)) (δ-eq e)) (mul-one (f i)))
        (S-all-zero _ l (λ k hk → trans (cong (mul (f k)) (δ-ne (λ ekj → ni (subst (λ t → t ∈ l) (trans ekj (sym e)) hk)))) (mul-zero (f k)))))
      (trans (add-zero (f i)) (cong f e))
    go (no ne) = trans (cong₂ add (trans (cong (mul (f i)) (δ-ne ne)) (mul-zero (f i))) (S-delta f j l hn (mem-tail hj (λ e → ne (sym e)))))
      (zero-add (f j))

  -- Σ_k δ(i, k)·g(k) = g(i)
  S-delta-l : (g : ℕ → α) (i : ℕ) (l : List ℕ) → NoDup l → i ∈ l → S l (λ k → mul (δ i k) (g k)) ≡ g i
  S-delta-l g i [] _ ()
  S-delta-l g i (m ∷ l) (nm , hn) hi = go (i ≟ℕ m)
    where
    go : Dec (i ≡ m) → add (mul (δ i m) (g m)) (S l (λ k → mul (δ i k) (g k))) ≡ g i
    go (yes e) = trans (cong₂ add (trans (cong (λ t → mul t (g m)) (δ-eq e)) (one-mul (g m)))
        (S-all-zero _ l (λ k hk → trans (cong (λ t → mul t (g k)) (δ-ne (λ eik → nm (subst (λ t → t ∈ l) (trans (sym eik) e) hk)))) (zero-mul (g k)))))
      (trans (add-zero (g m)) (cong g (sym e)))
    go (no ne) = trans (cong₂ add (trans (cong (λ t → mul t (g m)) (δ-ne ne)) (zero-mul (g m))) (S-delta-l g i l hn (mem-tail hi ne)))
      (zero-add (g i))

  -- a + c = a → c = 0
  add-eq-self : {a c : α} → add a c ≡ a → c ≡ zer
  add-eq-self {a} {c} h = trans (eq-of-normC (E ((a) ∷ (c) ∷ [])) (atom 1) (padd (pneg (atom 0)) (padd (atom 0) (atom 1))) refl) (trans (cong (add (neg a)) h) (eq-of-normC (E ((a) ∷ [])) (padd (pneg (atom 0)) (atom 0)) pzero refl))

  -- THE MATRICES ARE AN ALGEBRA OF QZ7 (on an index list with no index twice)
  matAlg : (l : List ℕ) → NoDup l → Alg Mat
  matAlg l hn = record
    { _≈_ = meq l ; add = matAdd ; sub = matSub ; mul = matMul l ; zer = matZero ; one = matOne
    ; ≈-refl = λ _ _ _ _ _ → refl
    ; ≈-sym = λ h i j hi hj → sym (h i j hi hj)
    ; ≈-trans = λ h k i j hi hj → trans (h i j hi hj) (k i j hi hj)
    ; add-congr = λ h k i j hi hj → cong₂ add (h i j hi hj) (k i j hi hj)
    ; sub-congr = λ h k i j hi hj → cong₂ (λ u v → add u (neg v)) (h i j hi hj) (k i j hi hj)
    ; mul-congr = λ {a} {a'} {b} {b'} h k i j hi hj → S-congr (λ m → mul (a i m) (b m j)) (λ m → mul (a' i m) (b' m j)) l
        (λ m hm → cong₂ mul (h i m hi hm) (k m j hm hj))
    ; mul-add = λ a b c i j _ _ → trans (S-congr _ (λ k → add (mul (a i k) (b k j)) (mul (a i k) (c k j))) l (λ k _ → mul-add (a i k) (b k j) (c k j)))
        (S-add (λ k → mul (a i k) (b k j)) (λ k → mul (a i k) (c k j)) l)
    ; add-mul = λ a b c i j _ _ → trans (S-congr _ (λ k → add (mul (a i k) (c k j)) (mul (b i k) (c k j))) l (λ k _ → add-mul (a i k) (b i k) (c k j)))
        (S-add (λ k → mul (a i k) (c k j)) (λ k → mul (b i k) (c k j)) l)
    ; mul-sub = λ a b c i j _ _ → trans (S-congr _ (λ k → add (mul (a i k) (b k j)) (neg (mul (a i k) (c k j)))) l
          (λ k _ → trans (mul-add (a i k) (b k j) (neg (c k j))) (cong (add (mul (a i k) (b k j))) (mul-neg (a i k) (c k j)))))
        (trans (S-add (λ k → mul (a i k) (b k j)) (λ k → neg (mul (a i k) (c k j))) l)
          (cong (add (S l (λ k → mul (a i k) (b k j)))) (S-neg (λ k → mul (a i k) (c k j)) l)))
    ; sub-mul = λ a b c i j _ _ → trans (S-congr _ (λ k → add (mul (a i k) (c k j)) (neg (mul (b i k) (c k j)))) l
          (λ k _ → trans (add-mul (a i k) (neg (b i k)) (c k j)) (cong (add (mul (a i k) (c k j))) (neg-mul (b i k) (c k j)))))
        (trans (S-add (λ k → mul (a i k) (c k j)) (λ k → neg (mul (b i k) (c k j))) l)
          (cong (add (S l (λ k → mul (a i k) (c k j)))) (S-neg (λ k → mul (b i k) (c k j)) l)))
    ; mul-one = λ a i j _ hj → S-delta (λ k → a i k) j l hn hj
    ; one-mul = λ a i j hi _ → S-delta-l (λ k → a k j) i l hn hi
    ; add-zero = λ a i j _ _ → add-zero (a i j)
    ; zero-add = λ a i j _ _ → zero-add (a i j)
    ; sub-self = λ a i j _ _ → add-neg (a i j)
    ; sub-zero = λ a i j _ _ → trans (cong (add (a i j)) neg-zero) (add-zero (a i j))
    ; add-sub = λ a b i j _ _ → (eq-of-normC (E ((a i j) ∷ (b i j) ∷ [])) (padd (atom 0) (padd (atom 1) (pneg (atom 0)))) (atom 1) refl)
    ; sub-eq-self = λ a b h i j hi hj → trans (sym (neg-neg (b i j))) (trans (cong neg (add-eq-self (h i j hi hj))) neg-zero)
    }

  -- symmetric on the index list
  symM : List ℕ → Mat → Set
  symM l P = (i j : ℕ) → i ∈ l → j ∈ l → P i j ≡ P j i

  -- A SYMMETRIC PROJECTION IS PᵀP
  sym-proj-rtr : (l : List ℕ) {P : Mat} → meq l (matMul l P P) P → symM l P → meq l P (rtr l P)
  sym-proj-rtr l {P} hp hs i j hi hj =
    sym (trans (S-congr (λ m → mul (P m i) (P m j)) (λ m → mul (P i m) (P m j)) l (λ m hm → cong (λ t → mul t (P m j)) (hs m i hm hi))) (hp i j hi hj))

  le-subst : {u u' v v' : α} → u ≡ u' → v ≡ v' → le u v → le u' v'
  le-subst refl refl k = k

  -- THE BORN WEIGHT OF A SYMMETRIC PROJECTION IS NOT NEGATIVE: ψᵀPψ = ψᵀ(PᵀP)ψ, a sum of squares
  born-nonneg : (l : List ℕ) (ψ : ℕ → α) {P : Mat} → meq l (matMul l P P) P → symM l P → le zer (qf l P ψ)
  born-nonneg l ψ {P} hp hs = le-subst refl (sym (qf-congr l P (rtr l P) ψ (sym-proj-rtr l hp hs))) (qf-rtr-nonneg l P ψ)

  born-zero : (l : List ℕ) (ψ : ℕ → α) → qf l matZero ψ ≡ zer
  born-zero l ψ = S-all-zero _ l (λ i _ → S-all-zero _ l (λ j _ → trans (cong (mul (ψ i)) (zero-mul (ψ j))) (mul-zero (ψ i))))

  -- a minimum and a maximum (QZ5's scale has them; an ordered field given by its laws does not compute them)
  record MinMax : Set where
    field
      mn mx : α → α → α
      le-mn : {a x y : α} → le a x → le a y → le a (mn x y)
      mx-le : {a x y : α} → le x a → le y a → le (mx x y) a
  open MinMax

  neg-le-neg : {a b : α} → le a b → le (neg b) (neg a)
  neg-le-neg {a} {b} h = le-subst (eq-of-normC (E ((a) ∷ (b) ∷ [])) (padd (atom 0) (padd (pneg (atom 0)) (pneg (atom 1)))) (pneg (atom 1)) refl) (eq-of-normC (E ((a) ∷ (b) ∷ [])) (padd (atom 1) (padd (pneg (atom 0)) (pneg (atom 1)))) (pneg (atom 0)) refl)
    (add-le-add h (le-refl (add (neg a) (neg b))))

  -- the scale of QZ5 on the field: one = N, the complement of x is N − x
  scale : MinMax → α → Scale α
  scale mm N = record
    { _⊑_ = le ; zr = zer ; on = N ; co = λ x → add N (neg x) ; mn = mn mm ; mx = mx mm
    ; ⊑-trans = le-trans
    ; co-anti = λ h → add-le-add (le-refl N) (neg-le-neg h)
    ; ⊑-mn = le-mn mm ; mx-⊑ = mx-le mm
    ; ⊑-zero-of = λ p h → le-subst (neg-neg p) neg-zero
        (neg-le-neg (le-subst (eq-of-normC (E ((N) ∷ [])) (padd (pneg (atom 0)) (atom 0)) pzero refl) (eq-of-normC (E ((N) ∷ (p) ∷ [])) (padd (pneg (atom 0)) (padd (atom 0) (pneg (atom 1)))) (pneg (atom 1)) refl) (add-le-add (le-refl (neg N)) h)))
    }

  co-of-sum : {a b N : α} → add a b ≡ N → add N (neg a) ≡ b
  co-of-sum {a} {b} {N} h = trans (cong (λ t → add t (neg a)) (sym h)) (eq-of-normC (E ((a) ∷ (b) ∷ [])) (padd (padd (atom 0) (atom 1)) (pneg (atom 0))) (atom 1) refl)

  module WithL (l : List ℕ) (hn : NoDup l) (mm : MinMax) (ψ : ℕ → α) where
    open Q.Proj.Theory (matAlg l hn)

    N : α
    N = qf l matOne ψ

    scaleAdd : SAdd (scale mm N)
    scaleAdd = record
      { sadd = add ; ⊑-refl = le-refl
      ; co-le = λ {a} {b} h → le-subst refl (sym (co-of-sum h)) (le-refl b)
      ; le-co = λ {a} {b} h → le-subst (sym (co-of-sum h)) refl (le-refl b)
      }

    -- THE BORN WEIGHT IS A WEIGHT OF QZ7: additive in the matrix, ψᵀψ at 1, zero at 0, not negative on a symmetric projection
    bornWt : Wt (scale mm N) scaleAdd
    bornWt = record
      { w = λ M → qf l M ψ
      ; ok = symM l
      ; ok-sub = λ {p} {q} hp hq i j hi hj → cong₂ (λ u v → add u (neg v)) (hq i j hi hj) (hp i j hi hj)
      ; congr = λ {p} {q} h → qf-congr l p q ψ h
      ; additive = λ {p} {q} _ _ _ → qf-add l p q ψ
      ; w-one = refl
      ; w-zero = born-zero l ψ
      ; le-add = λ {p} {q} hq oq → add-le-add-r p q hq oq
      ; zero-le = λ {p} hp op → born-nonneg l ψ hp op
      }
      where
      add-le-add-r : (p q : Mat) → meq l (matMul l q q) q → symM l q → le (qf l p ψ) (add (qf l p ψ) (qf l q ψ))
      add-le-add-r p q hq oq = le-subst (add-zero (qf l p ψ)) refl (add-le-add (le-refl (qf l p ψ)) (born-nonneg l ψ hq oq))

    module _ {β : Set} (L : NLat β) where
      open OnLat L
      open Rep
      open NLat L renaming (_≤_ to _≤L_; meet to lmeet; join to ljoin; ng to lng)

      -- THE BORN WEIGHT IS A PROBABILITY OF LAYER 3, on every lattice of symmetric projections of the matrices
      born-prob : (E : Rep) → ((x : β) → symM l (e E x)) → Q.Range.Range.Prob L (scale mm N)
      born-prob E hs = state-prob (scale mm N) E bornWt hs

      -- …and along a splitting it is the sum over the two cells
      born-split : (E : Rep) (s a : β) → s ≤L ljoin (lmeet s a) (lmeet s (lng a)) →
        qf l (e E s) ψ ≡ add (qf l (e E (lmeet s a)) ψ) (qf l (e E (lmeet s (lng a))) ψ)
      born-split E s a h = wt-split (scale mm N) E bornWt s a h
