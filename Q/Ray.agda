-- Q.Ray — the Born rule in textbook form over any ordered field. Twin of research/qz/QZ10.lean (Logik1, 2026-11-28).
-- ray c v = c·v_i·v_j with c·⟨v,v⟩ = 1 (no division in OF): ray-isP, ray-sym — a symmetric projection; ray-orth —
-- rays of orthogonal vectors are orthogonal; born-ray: ψᵀ(ray c v)ψ = c·⟨v,ψ⟩²; frame / frame-isP / frame-sym /
-- born-frame / born-frame-nonneg — an orthogonal family is an event with several outcomes, weight Σ c_k·⟨v_k,ψ⟩².
-- Not proved here (as in Lean): that every subspace HAS an orthogonal basis (QZ12/QZ14).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Ray where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Born

-- orthogonal to two → orthogonal to their sum (in any algebra of Q.Proj)
orth-add-r : {A : Set} (R : Alg A) {p q r : A} → Theory.Orth R p q → Theory.Orth R p r → Theory.Orth R p (Alg.add R q r)
orth-add-r R {p} {q} {r} h1 h2 =
  Alg.≈-trans R (Alg.mul-add R p q r) (Alg.≈-trans R (Alg.add-congr R (fst h1) (fst h2)) (Alg.add-zero R (Alg.zer R))) ,
  Alg.≈-trans R (Alg.add-mul R q r p) (Alg.≈-trans R (Alg.add-congr R (snd h1) (snd h2)) (Alg.add-zero R (Alg.zer R)))

module _ {α : Set} (F : OF α) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  -- the inner product over the index list
  ip : List ℕ → (ℕ → α) → (ℕ → α) → α
  ip l u v = S l (λ i → mul (u i) (v i))

  ip-comm : (l : List ℕ) (u v : ℕ → α) → ip l u v ≡ ip l v u
  ip-comm l u v = S-congr _ _ l (λ i _ → mul-comm (u i) (v i))

  -- the projection on the ray of v: c·v_i·v_j
  ray : α → (ℕ → α) → Mat F
  ray c v i j = mul c (mul (v i) (v j))

  ray-sym : (l : List ℕ) (c : α) (v : ℕ → α) → symM F l (ray c v)
  ray-sym l c v i j _ _ = cong (mul c) (mul-comm (v i) (v j))

  -- the product of two rays
  ray-mul : (l : List ℕ) (c d : α) (u v : ℕ → α) (i j : ℕ) →
    matMul F l (ray c u) (ray d v) i j ≡ mul (mul (mul c d) (ip l u v)) (mul (u i) (v j))
  ray-mul l c d u v i j = trans (S-congr _ (λ k → mul (mul (mul c d) (mul (u i) (v j))) (mul (u k) (v k))) l
      (λ k _ → (eq-of-normC (E ((c) ∷ (d) ∷ (u i) ∷ (u k) ∷ (v k) ∷ (v j) ∷ [])) (pmul (pmul (atom 0) (pmul (atom 2) (atom 3))) (pmul (atom 1) (pmul (atom 4) (atom 5)))) (pmul (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 5))) (pmul (atom 3) (atom 4))) refl)))
    (trans (S-mul (mul (mul c d) (mul (u i) (v j))) (λ k → mul (u k) (v k)) l)
      (eq-of-normC (E ((c) ∷ (d) ∷ (u i) ∷ (v j) ∷ (ip l u v) ∷ [])) (pmul (pmul (pmul (atom 0) (atom 1)) (pmul (atom 2) (atom 3))) (atom 4)) (pmul (pmul (pmul (atom 0) (atom 1)) (atom 4)) (pmul (atom 2) (atom 3))) refl))

  module _ (l : List ℕ) (hn : NoDup F l) where
    open Theory (matAlg F l hn)

    -- THE RAY IS A PROJECTION (c·⟨v,v⟩ = 1)
    ray-isP : (c : α) (v : ℕ → α) → mul c (ip l v v) ≡ one → IsP (ray c v)
    ray-isP c v h i j _ _ = trans (ray-mul l c c v v i j)
      (cong (λ t → mul t (mul (v i) (v j))) (trans (mul-assoc c c (ip l v v)) (trans (cong (mul c) h) (mul-one c))))

    -- THE RAYS OF TWO ORTHOGONAL VECTORS ARE ORTHOGONAL PROJECTIONS
    ray-orth : (c d : α) (u v : ℕ → α) → ip l u v ≡ zer → Orth (ray c u) (ray d v)
    ray-orth c d u v h =
      (λ i j _ _ → trans (ray-mul l c d u v i j) (trans (cong (λ t → mul (mul (mul c d) t) (mul (u i) (v j))) h)
        (eq-of-normC (E ((c) ∷ (d) ∷ (mul (u i) (v j)) ∷ [])) (pmul (pmul (pmul (atom 0) (atom 1)) pzero) (atom 2)) pzero refl))) ,
      (λ i j _ _ → trans (ray-mul l d c v u i j) (trans (cong (λ t → mul (mul (mul d c) t) (mul (v i) (u j))) (trans (ip-comm l v u) h))
        (eq-of-normC (E ((c) ∷ (d) ∷ (mul (v i) (u j)) ∷ [])) (pmul (pmul (pmul (atom 1) (atom 0)) pzero) (atom 2)) pzero refl)))

  -- THE BORN RULE FOR ONE OUTCOME: ψᵀ(ray c v)ψ = c·⟨v,ψ⟩²
  born-ray : (l : List ℕ) (c : α) (v ψ : ℕ → α) → qf l (ray c v) ψ ≡ mul c (mul (ip l v ψ) (ip l v ψ))
  born-ray l c v ψ =
    trans (S-congr _ (λ i → S l (λ j → mul c (mul (mul (v i) (ψ i)) (mul (v j) (ψ j))))) l
            (λ i _ → S-congr _ _ l (λ j _ → (eq-of-normC (E ((c) ∷ (ψ i) ∷ (ψ j) ∷ (v i) ∷ (v j) ∷ [])) (pmul (atom 1) (pmul (pmul (atom 0) (pmul (atom 3) (atom 4))) (atom 2))) (pmul (atom 0) (pmul (pmul (atom 3) (atom 1)) (pmul (atom 4) (atom 2)))) refl))))
      (trans (S-congr _ (λ i → mul c (S l (λ j → mul (mul (v i) (ψ i)) (mul (v j) (ψ j))))) l
               (λ i _ → S-mul c (λ j → mul (mul (v i) (ψ i)) (mul (v j) (ψ j))) l))
        (trans (S-mul c (λ i → S l (λ j → mul (mul (v i) (ψ i)) (mul (v j) (ψ j)))) l)
          (cong (mul c) (S-prod (λ i → mul (v i) (ψ i)) (λ j → mul (v j) (ψ j)) l))))

  -- the weight of a ray is not negative
  born-ray-nonneg : (l : List ℕ) (hn : NoDup F l) (c : α) (v ψ : ℕ → α) → mul c (ip l v v) ≡ one → le zer (qf l (ray c v) ψ)
  born-ray-nonneg l hn c v ψ h = born-nonneg F l ψ (ray-isP l hn c v h) (ray-sym l c v)

  -- TWO ORTHOGONAL RAYS: their sum is a projection, its weight the sum of the two outcomes' weights
  frame2-isP : (l : List ℕ) (hn : NoDup F l) (c d : α) (u v : ℕ → α) → mul c (ip l u u) ≡ one → mul d (ip l v v) ≡ one →
    ip l u v ≡ zer → Theory.IsP (matAlg F l hn) (matAdd F (ray c u) (ray d v))
  frame2-isP l hn c d u v hu hv h = Theory.isP-add (matAlg F l hn) (ray-isP l hn c u hu) (ray-isP l hn d v hv) (ray-orth l hn c d u v h)

  born-frame2 : (l : List ℕ) (c d : α) (u v ψ : ℕ → α) →
    qf l (matAdd F (ray c u) (ray d v)) ψ ≡ add (mul c (mul (ip l u ψ) (ip l u ψ))) (mul d (mul (ip l v ψ) (ip l v ψ)))
  born-frame2 l c d u v ψ = trans (qf-add l (ray c u) (ray d v) ψ) (cong₂ add (born-ray l c u ψ) (born-ray l d v ψ))

  -- ── a whole orthogonal family: an event with several outcomes ──
  Fam : Set
  Fam = List (α × (ℕ → α))

  frame : Fam → Mat F
  frame [] = matZero F
  frame (cv ∷ fs) = matAdd F (ray (fst cv) (snd cv)) (frame fs)

  Normed : List ℕ → Fam → Set
  Normed l [] = ⊤
  Normed l (cv ∷ fs) = (mul (fst cv) (ip l (snd cv) (snd cv)) ≡ one) × Normed l fs

  OrthTo : List ℕ → (ℕ → α) → Fam → Set
  OrthTo l u [] = ⊤
  OrthTo l u (cv ∷ fs) = (ip l u (snd cv) ≡ zer) × OrthTo l u fs

  OrthFam : List ℕ → Fam → Set
  OrthFam l [] = ⊤
  OrthFam l (cv ∷ fs) = OrthTo l (snd cv) fs × OrthFam l fs

  wsum : List ℕ → (ℕ → α) → Fam → α
  wsum l ψ [] = zer
  wsum l ψ (cv ∷ fs) = add (mul (fst cv) (mul (ip l (snd cv) ψ) (ip l (snd cv) ψ))) (wsum l ψ fs)

  module _ (l : List ℕ) (hn : NoDup F l) where
    open Theory (matAlg F l hn)

    zero-isP : IsP (matZero F)
    zero-isP i j _ _ = S-all-zero F _ l (λ _ _ → mul-zero zer)

    orth-zero : (p : Mat F) → Orth p (matZero F)
    orth-zero p = (λ i j _ _ → S-all-zero F _ l (λ k _ → mul-zero (p i k))) , (λ i j _ _ → S-all-zero F _ l (λ k _ → zero-mul (p k j)))

    ray-orth-frame : (c : α) (u : ℕ → α) (fs : Fam) → OrthTo l u fs → Orth (ray c u) (frame fs)
    ray-orth-frame c u [] _ = orth-zero _
    ray-orth-frame c u (cv ∷ fs) h = orth-add-r (matAlg F l hn) (ray-orth l hn c (fst cv) u (snd cv) (fst h)) (ray-orth-frame c u fs (snd h))

    -- THE SUM OF THE RAYS OF AN ORTHOGONAL FAMILY IS A PROJECTION
    frame-isP : (fs : Fam) → Normed l fs → OrthFam l fs → IsP (frame fs)
    frame-isP [] _ _ = zero-isP
    frame-isP (cv ∷ fs) hN hO = isP-add (ray-isP l hn (fst cv) (snd cv) (fst hN)) (frame-isP fs (snd hN) (snd hO))
      (ray-orth-frame (fst cv) (snd cv) fs (fst hO))

  -- …a symmetric one
  frame-sym : (l : List ℕ) (fs : Fam) → symM F l (frame fs)
  frame-sym l [] _ _ _ _ = refl
  frame-sym l (cv ∷ fs) i j hi hj = cong₂ add (ray-sym l (fst cv) (snd cv) i j hi hj) (frame-sym l fs i j hi hj)

  -- THE BORN RULE FOR AN EVENT WITH SEVERAL OUTCOMES: the weight of the family's projection is Σ c_k·⟨v_k, ψ⟩²
  born-frame : (l : List ℕ) (ψ : ℕ → α) (fs : Fam) → qf l (frame fs) ψ ≡ wsum l ψ fs
  born-frame l ψ [] = born-zero F l ψ
  born-frame l ψ (cv ∷ fs) = trans (qf-add l (ray (fst cv) (snd cv)) (frame fs) ψ) (cong₂ add (born-ray l (fst cv) (snd cv) ψ) (born-frame l ψ fs))

  -- …and it is not negative
  born-frame-nonneg : (l : List ℕ) (hn : NoDup F l) (ψ : ℕ → α) (fs : Fam) → Normed l fs → OrthFam l fs → le zer (wsum l ψ fs)
  born-frame-nonneg l hn ψ fs hN hO = le-subst F refl (born-frame l ψ fs) (born-nonneg F l ψ (frame-isP l hn fs hN hO) (frame-sym l fs))
