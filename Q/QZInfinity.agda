-- Q.QZInfinity — what the quantum model says about infinity: laws with no finite model, broken by a finite cut
-- only at its edge. Twin of ../ZTL/lean/QZInfinity.lean (2026-12-15).
-- A: the trace argument — a sum of products and the swapped sum cannot differ by c ≠ 0 on the diagonal of an n×n
--    matrix; so Heisenberg XP − PX = c·1 over ℤ, and = iħ·1 over the Gaussian integers, has no finite model.
-- A′: the Weyl pair x, d/dx — exact on sequences; cut to n levels it holds below the last level and fails at it.
-- B: Hilbert's hotel — on sequences S†S = 1 and SS† frees room 0; cut to n rooms the last guest is lost; on n rooms
--    an injective move frees no room (pigeonhole).
-- All in ℕ; integers as pos − neg, Gaussian integers as re + i·im (the sign bookkeeping is by hand, as in Lean).
module Q.QZInfinity where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.NatRing using (*-comm; interchange)
open import Prelude.List

-- 0. finite sums

sumTo : ℕ → (ℕ → ℕ) → ℕ
sumTo zero f = 0
sumTo (suc n) f = sumTo n f + f n

sumTo-congr : (n : ℕ) (f g : ℕ → ℕ) → ((i : ℕ) → suc i ≤ n → f i ≡ g i) → sumTo n f ≡ sumTo n g
sumTo-congr zero f g h = refl
sumTo-congr (suc m) f g h =
  cong₂ _+_ (sumTo-congr m f g (λ i hi → h i (≤-trans hi ≤-suc))) (h m ≤-refl)

sumTo-add : (n : ℕ) (f g : ℕ → ℕ) → sumTo n (λ i → f i + g i) ≡ sumTo n f + sumTo n g
sumTo-add zero f g = refl
sumTo-add (suc m) f g =
  trans (cong (λ x → x + (f m + g m)) (sumTo-add m f g)) (interchange (sumTo m f) (sumTo m g) (f m) (g m))

sumTo-zeros : (m : ℕ) → sumTo m (λ _ → 0) ≡ 0
sumTo-zeros zero = refl
sumTo-zeros (suc k) = trans (+-zero (sumTo k (λ _ → 0))) (sumTo-zeros k)

sumTo-swap : (n m : ℕ) (f : ℕ → ℕ → ℕ) →
  sumTo n (λ i → sumTo m (λ k → f i k)) ≡ sumTo m (λ k → sumTo n (λ i → f i k))
sumTo-swap zero m f = sym (sumTo-zeros m)
sumTo-swap (suc n) m f =
  trans (cong (λ x → x + sumTo m (λ k → f n k)) (sumTo-swap n m f))
        (sym (sumTo-add m (λ k → sumTo n (λ i → f i k)) (λ k → f n k)))

-- A. the trace argument

Mat : Set
Mat = ℕ → ℕ → ℕ

mmul : ℕ → Mat → Mat → Mat
mmul n A B i j = sumTo n (λ k → A i k * B k j)

tr : ℕ → Mat → ℕ
tr n A = sumTo n (λ i → A i i)

trace-swap : (n : ℕ) (A B : Mat) → tr n (mmul n A B) ≡ tr n (mmul n B A)
trace-swap n A B =
  trans (sumTo-swap n n (λ i k → A i k * B k i))
        (sumTo-congr n (λ k → sumTo n (λ i → A i k * B k i)) (λ k → sumTo n (λ i → B k i * A i k))
          (λ k _ → sumTo-congr n (λ i → A i k * B k i) (λ i → B k i * A i k) (λ i _ → *-comm (A i k) (B k i))))

comL : ℕ → List (Mat × Mat) → Mat
comL n [] i j = 0
comL n (p ∷ ps) i j = mmul n (fst p) (snd p) i j + comL n ps i j

comR : ℕ → List (Mat × Mat) → Mat
comR n [] i j = 0
comR n (p ∷ ps) i j = mmul n (snd p) (fst p) i j + comR n ps i j

tr-add : (n : ℕ) (A B : Mat) → tr n (λ i j → A i j + B i j) ≡ tr n A + tr n B
tr-add n A B = sumTo-add n (λ i → A i i) (λ i → B i i)

tr-com : (n : ℕ) (ps : List (Mat × Mat)) → tr n (comL n ps) ≡ tr n (comR n ps)
tr-com n [] = refl
tr-com n (p ∷ ps) =
  trans (tr-add n (mmul n (fst p) (snd p)) (comL n ps))
        (trans (cong₂ _+_ (trace-swap n (fst p) (snd p)) (tr-com n ps))
               (sym (tr-add n (mmul n (snd p) (fst p)) (comR n ps))))

tr-diag : (n : ℕ) (L R : Mat) (c : ℕ) → ((i : ℕ) → suc i ≤ n → L i i ≡ R i i + c) →
  tr n L ≡ tr n R + sumTo n (λ _ → c)
tr-diag n L R c h =
  trans (sumTo-congr n (λ i → L i i) (λ i → R i i + c) h) (sumTo-add n (λ i → R i i) (λ _ → c))

eq-add-self : (a s : ℕ) → a ≡ a + s → s ≡ 0
eq-add-self zero s h = sym h
eq-add-self (suc a) s h = eq-add-self a s (suc-inj h)

suc≢0 : {n : ℕ} → ¬ (suc n ≡ 0)
suc≢0 ()

const-sum-zero : (m c : ℕ) → sumTo (suc m) (λ _ → c) ≡ 0 → c ≡ 0
const-sum-zero m zero h = refl
const-sum-zero m (suc k) h = ⊥-elim (suc≢0 (trans (sym (+-suc (sumTo m (λ _ → suc k)) k)) h))

-- THE TRACE THEOREM
no-finite-commutator : (n : ℕ) → 1 ≤ n → (ps : List (Mat × Mat)) (c : ℕ) →
  ((i : ℕ) → suc i ≤ n → comL n ps i i ≡ comR n ps i i + c) → c ≡ 0
no-finite-commutator zero () ps c h
no-finite-commutator (suc m) hn ps c h =
  const-sum-zero m c
    (eq-add-self (tr (suc m) (comR (suc m) ps)) (sumTo (suc m) (λ _ → c))
      (trans (sym (tr-com (suc m) ps)) (tr-diag (suc m) (comL (suc m) ps) (comR (suc m) ps) c h)))

record ZMat : Set where
  constructor zmat
  field
    pos : Mat
    neg : Mat
open ZMat public

comPairsZ : ZMat → ZMat → List (Mat × Mat)
comPairsZ X P = (pos X , pos P) ∷ (neg X , neg P) ∷ (pos P , neg X) ∷ (neg P , pos X) ∷ []

heisenberg-int : (n : ℕ) → 1 ≤ n → (X P : ZMat) (c : ℕ) →
  ((i : ℕ) → suc i ≤ n → comL n (comPairsZ X P) i i ≡ comR n (comPairsZ X P) i i + c) → c ≡ 0
heisenberg-int n hn X P c h = no-finite-commutator n hn (comPairsZ X P) c h

record GMat : Set where
  constructor gmat
  field
    re : ZMat
    im : ZMat
open GMat public

comPairsG : GMat → GMat → List (Mat × Mat)
comPairsG X P =
  (pos (re X) , pos (im P)) ∷ (neg (re X) , neg (im P)) ∷ (pos (im X) , pos (re P)) ∷ (neg (im X) , neg (re P)) ∷
  (pos (re P) , neg (im X)) ∷ (neg (re P) , pos (im X)) ∷ (pos (im P) , neg (re X)) ∷ (neg (im P) , pos (re X)) ∷ []

heisenberg-no-finite : (n : ℕ) → 1 ≤ n → (X P : GMat) (hbar : ℕ) →
  ((i : ℕ) → suc i ≤ n → comL n (comPairsG X P) i i ≡ comR n (comPairsG X P) i i + hbar) → hbar ≡ 0
heisenberg-no-finite n hn X P hbar h = no-finite-commutator n hn (comPairsG X P) hbar h

O : Mat
O i j = 0

GO : GMat
GO = gmat (zmat O O) (zmat O O)

heisenberg-zero-ok : (n : ℕ) → (i : ℕ) → suc i ≤ n →
  comL n (comPairsG GO GO) i i ≡ comR n (comPairsG GO GO) i i + 0
heisenberg-zero-ok n i _ = sym (+-zero _)

-- A′. the Weyl pair x, d/dx

up : (ℕ → ℕ) → ℕ → ℕ
up v zero = 0
up v (suc k) = v k

down : (ℕ → ℕ) → ℕ → ℕ
down v k = suc k * v (suc k)

weyl-exact : (v : ℕ → ℕ) (k : ℕ) → down (up v) k ≡ up (down v) k + v k
weyl-exact v zero = +-zero (v zero)
weyl-exact v (suc j) = +-comm (v (suc j)) (suc j * v (suc j))

ltb : ℕ → ℕ → Bool
ltb zero zero = false
ltb zero (suc n) = true
ltb (suc k) zero = false
ltb (suc k) (suc n) = ltb k n

ltb-true : (k n : ℕ) → suc k ≤ n → ltb k n ≡ true
ltb-true zero (suc n) _ = refl
ltb-true (suc k) (suc n) (s≤s h) = ltb-true k n h

ltb-self : (n : ℕ) → ltb n n ≡ false
ltb-self zero = refl
ltb-self (suc n) = ltb-self n

cut : ℕ → (ℕ → ℕ) → ℕ → ℕ
cut n v k = if ltb k n then v k else 0

cut-lt : (n : ℕ) (v : ℕ → ℕ) (k : ℕ) → suc k ≤ n → cut n v k ≡ v k
cut-lt n v k h = cong (λ b → if b then v k else 0) (ltb-true k n h)

cut-self : (n : ℕ) (v : ℕ → ℕ) → cut n v n ≡ 0
cut-self n v = cong (λ b → if b then v n else 0) (ltb-self n)

upC : ℕ → (ℕ → ℕ) → ℕ → ℕ
upC n v = cut n (up (cut n v))

downC : ℕ → (ℕ → ℕ) → ℕ → ℕ
downC n v = cut n (down (cut n v))

weyl-lhs : (n : ℕ) (v : ℕ → ℕ) (k : ℕ) → suc (suc k) ≤ n → downC n (upC n v) k ≡ suc k * v k
weyl-lhs n v k hk =
  trans (cut-lt n (down (cut n (upC n v))) k hk0)
    (cong (λ x → suc k * x)
      (trans (cut-lt n (upC n v) (suc k) hk)
        (trans (cut-lt n (up (cut n v)) (suc k) hk) (cut-lt n v k hk0))))
  where
  hk0 : suc k ≤ n
  hk0 = ≤-pred hk

weyl-rhs : (n : ℕ) (v : ℕ → ℕ) (k : ℕ) → suc (suc k) ≤ n → upC n (downC n v) k ≡ k * v k
weyl-rhs n v zero hk = cut-lt n (up (cut n (downC n v))) zero (≤-pred hk)
weyl-rhs n v (suc j) hk =
  trans (cut-lt n (up (cut n (downC n v))) (suc j) hk0)
    (trans (cut-lt n (downC n v) j hj)
      (trans (cut-lt n (down (cut n v)) j hj)
        (cong (λ x → suc j * x) (cut-lt n v (suc j) hk0))))
  where
  hk0 : suc (suc j) ≤ n
  hk0 = ≤-pred hk
  hj : suc j ≤ n
  hj = ≤-pred hk0

weyl-cut-inside : (n : ℕ) (v : ℕ → ℕ) (k : ℕ) → suc (suc k) ≤ n →
  downC n (upC n v) k ≡ upC n (downC n v) k + v k
weyl-cut-inside n v k hk =
  trans (weyl-lhs n v k hk) (trans (+-comm (v k) (k * v k)) (cong (λ x → x + v k) (sym (weyl-rhs n v k hk))))

weyl-cut-edge : (n : ℕ) (v : ℕ → ℕ) →
  (downC (suc n) (upC (suc n) v) n ≡ 0) × (upC (suc n) (downC (suc n) v) n ≡ n * v n)
weyl-cut-edge n v = e1 , e2 n v
  where
  e1 : downC (suc n) (upC (suc n) v) n ≡ 0
  e1 = trans (cut-lt (suc n) (down (cut (suc n) (upC (suc n) v))) n ≤-refl)
         (trans (cong (λ x → suc n * x) (cut-self (suc n) (upC (suc n) v))) (*-zero (suc n)))
  e2 : (m : ℕ) (w : ℕ → ℕ) → upC (suc m) (downC (suc m) w) m ≡ m * w m
  e2 zero w = cut-lt 1 (up (cut 1 (downC 1 w))) zero ≤-refl
  e2 (suc j) w =
    trans (cut-lt (suc (suc j)) (up (cut (suc (suc j)) (downC (suc (suc j)) w))) (suc j) ≤-refl)
      (trans (cut-lt (suc (suc j)) (downC (suc (suc j)) w) j ≤-suc)
        (trans (cut-lt (suc (suc j)) (down (cut (suc (suc j)) w)) j ≤-suc)
          (cong (λ x → suc j * x) (cut-lt (suc (suc j)) w (suc j) ≤-refl))))

weyl-one-level : (downC 1 (upC 1 (λ _ → 1)) 0 ≡ 0) × (upC 1 (downC 1 (λ _ → 1)) 0 ≡ 0)
weyl-one-level = refl , refl

-- B. Hilbert's hotel

back : (ℕ → ℕ) → ℕ → ℕ
back v k = v (suc k)

hotel-back-up : (v : ℕ → ℕ) (k : ℕ) → back (up v) k ≡ v k
hotel-back-up v k = refl

hotel-up-back-zero : (v : ℕ → ℕ) → up (back v) 0 ≡ 0
hotel-up-back-zero v = refl

hotel-up-back-pos : (v : ℕ → ℕ) (k : ℕ) → up (back v) (suc k) ≡ v (suc k)
hotel-up-back-pos v k = refl

backC : ℕ → (ℕ → ℕ) → ℕ → ℕ
backC n v = cut n (back (cut n v))

hotel-cut-inside : (n : ℕ) (v : ℕ → ℕ) (k : ℕ) → suc (suc k) ≤ n → backC n (upC n v) k ≡ v k
hotel-cut-inside n v k hk =
  trans (cut-lt n (back (cut n (upC n v))) k hk0)
    (trans (cut-lt n (upC n v) (suc k) hk)
      (trans (cut-lt n (up (cut n v)) (suc k) hk) (cut-lt n v k hk0)))
  where
  hk0 : suc k ≤ n
  hk0 = ≤-pred hk

hotel-cut-edge : (n : ℕ) (v : ℕ → ℕ) → backC (suc n) (upC (suc n) v) n ≡ 0
hotel-cut-edge n v =
  trans (cut-lt (suc n) (back (cut (suc n) (upC (suc n) v))) n ≤-refl) (cut-self (suc n) (upC (suc n) v))

infinite-hotel : ((i j : ℕ) → suc i ≡ suc j → i ≡ j) × ((i : ℕ) → ¬ (suc i ≡ 0))
infinite-hotel = (λ i j h → suc-inj h) , (λ i → suc≢0)

Maps : ℕ → (ℕ → ℕ) → Set
Maps n f = (i : ℕ) → suc i ≤ n → suc (f i) ≤ n

Inj : ℕ → (ℕ → ℕ) → Set
Inj n f = (i j : ℕ) → suc i ≤ n → suc j ≤ n → f i ≡ f j → i ≡ j

Surj : ℕ → (ℕ → ℕ) → Set
Surj n f = (r : ℕ) → suc r ≤ n → Σ ℕ (λ i → (suc i ≤ n) × (f i ≡ r))

s≤s⁻¹ : {m n : ℕ} → suc m ≤ suc n → m ≤ n
s≤s⁻¹ (s≤s h) = h

lt-step : {i n : ℕ} → suc i ≤ n → suc i ≤ suc n
lt-step h = ≤-trans h ≤-suc

not-self : (i n : ℕ) → suc i ≤ n → ¬ (i ≡ n)
not-self i n h e = suc≰ (subst (λ x → suc x ≤ n) e h)

lt-of-le-ne : {m n : ℕ} → m ≤ n → ¬ (m ≡ n) → suc m ≤ n
lt-of-le-ne h ne with ≤-split h
... | inl e = ⊥-elim (ne e)
... | inr q = q

module HotelStep (n : ℕ) (f : ℕ → ℕ) where
  sw : (x : ℕ) → Dec (x ≡ n) → ℕ
  sw x (yes _) = f n
  sw x (no _) = x

  sw-yes : (x : ℕ) (d : Dec (x ≡ n)) → x ≡ n → sw x d ≡ f n
  sw-yes x (yes _) e = refl
  sw-yes x (no ne) e = ⊥-elim (ne e)

  sw-no : (x : ℕ) (d : Dec (x ≡ n)) → ¬ (x ≡ n) → sw x d ≡ x
  sw-no x (yes e) ne = ⊥-elim (ne e)
  sw-no x (no _) ne = refl

  g : ℕ → ℕ
  g i = sw (f i) (f i ≟ℕ n)

  g-yes : (i : ℕ) → f i ≡ n → g i ≡ f n
  g-yes i = sw-yes (f i) (f i ≟ℕ n)

  g-no : (i : ℕ) → ¬ (f i ≡ n) → g i ≡ f i
  g-no i = sw-no (f i) (f i ≟ℕ n)

-- THE FINITE HOTEL HAS NO FREE ROOM (pigeonhole)
finite-hotel : (n : ℕ) (f : ℕ → ℕ) → Maps n f → Inj n f → Surj n f
finite-hotel zero f mp inj r ()
finite-hotel (suc n) f mp inj r hr = result (≤-split (s≤s⁻¹ hr))
  where
  open HotelStep n f
  hn : suc n ≤ suc n
  hn = ≤-refl
  hm : f n ≤ n
  hm = s≤s⁻¹ (mp n hn)
  fn-lt : ¬ (f n ≡ n) → suc (f n) ≤ n
  fn-lt = lt-of-le-ne hm
  below : (i : ℕ) → suc i ≤ n → f i ≡ n → suc (f n) ≤ n
  below i hi e = fn-lt (λ e2 → not-self i n hi (inj i n (lt-step hi) hn (trans e (sym e2))))

  gm : (i : ℕ) → suc i ≤ n → Dec (f i ≡ n) → suc (g i) ≤ n
  gm i hi (yes e) = subst (λ x → suc x ≤ n) (sym (g-yes i e)) (below i hi e)
  gm i hi (no ne) = subst (λ x → suc x ≤ n) (sym (g-no i ne)) (lt-of-le-ne (s≤s⁻¹ (mp i (lt-step hi))) ne)

  gmap : Maps n g
  gmap i hi = gm i hi (f i ≟ℕ n)

  gi : (i j : ℕ) → suc i ≤ n → suc j ≤ n → g i ≡ g j → Dec (f i ≡ n) → Dec (f j ≡ n) → i ≡ j
  gi i j hi hj hg (yes e1) (yes e2) = inj i j (lt-step hi) (lt-step hj) (trans e1 (sym e2))
  gi i j hi hj hg (yes e1) (no ne2) =
    ⊥-elim (not-self j n hj (sym (inj n j hn (lt-step hj) (trans (sym (g-yes i e1)) (trans hg (g-no j ne2))))))
  gi i j hi hj hg (no ne1) (yes e2) =
    ⊥-elim (not-self i n hi (inj i n (lt-step hi) hn (trans (sym (g-no i ne1)) (trans hg (g-yes j e2)))))
  gi i j hi hj hg (no ne1) (no ne2) =
    inj i j (lt-step hi) (lt-step hj) (trans (sym (g-no i ne1)) (trans hg (g-no j ne2)))

  ginj : Inj n g
  ginj i j hi hj hg = gi i j hi hj hg (f i ≟ℕ n) (f j ≟ℕ n)

  gs : Surj n g
  gs = finite-hotel n g gmap ginj

  pickLow : (i : ℕ) → suc i ≤ n → g i ≡ r → Dec (f i ≡ n) → Σ ℕ (λ k → (suc k ≤ suc n) × (f k ≡ r))
  pickLow i hi hgi (yes e) = n , hn , trans (sym (g-yes i e)) hgi
  pickLow i hi hgi (no ne) = i , lt-step hi , trans (sym (g-no i ne)) hgi

  pickTop2 : r ≡ n → (i : ℕ) → suc i ≤ n → g i ≡ f n → Dec (f i ≡ n) → Σ ℕ (λ k → (suc k ≤ suc n) × (f k ≡ r))
  pickTop2 er i hi hgi (yes e3) = i , lt-step hi , trans e3 (sym er)
  pickTop2 er i hi hgi (no ne3) =
    ⊥-elim (not-self i n hi (inj i n (lt-step hi) hn (trans (sym (g-no i ne3)) hgi)))

  pickTop : r ≡ n → Dec (f n ≡ n) → Σ ℕ (λ k → (suc k ≤ suc n) × (f k ≡ r))
  pickTop er (yes e2) = n , hn , trans e2 (sym er)
  pickTop er (no ne) with gs (f n) (fn-lt ne)
  ... | i , hi , hgi = pickTop2 er i hi hgi (f i ≟ℕ n)

  result : (r ≡ n) ⊎ (suc r ≤ n) → Σ ℕ (λ k → (suc k ≤ suc n) × (f k ≡ r))
  result (inl er) = pickTop er (f n ≟ℕ n)
  result (inr hrn) with gs r hrn
  ... | i , hi , hgi = pickLow i hi hgi (f i ≟ℕ n)

hotel-needs-infinity : (n : ℕ) (f : ℕ → ℕ) → Maps n f → Inj n f →
  ¬ Σ ℕ (λ r → (suc r ≤ n) × ((i : ℕ) → suc i ≤ n → ¬ (f i ≡ r)))
hotel-needs-infinity n f mp inj (r , hr , free) with finite-hotel n f mp inj r hr
... | i , hi , hfi = free i hi hfi
