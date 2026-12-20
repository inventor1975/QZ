-- VR.Numbers.SpernerN — Sperner's lemma in EVERY dimension n, by parity, the fully labelled cell FOUND by a search
-- (2026-12-19, stages N1–N2 of ZTL addendum 53, 56c6760). Twin of ../VR/VRCycle/VR/Numbers/SpernerN.lean.
--   the parity of one simplex, by counting                                                          (parity)
--   the prism over a simplex between two layers; its boundary as an xor over any test g          (prism-formula)
--   the grid G N n built by prisms; its boundary face by face                                       (boundary)
--   cells = n+1 corners of one unit box (G-cell); boundary simplices lie on faces                   (Bd-face)
--   under the face conditions the count of fully labelled cells is odd                              (odd-full)
--   findCell returns the first fully labelled cell                                                  (spernerN)
-- Arithmetic with `suc (c + d)` where the Lean file has `c + 1 + d` (Agda's + recurses on the left).
-- Booleans on ℕ by tables. --safe --without-K, no postulates.
module VR.Numbers.SpernerN where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Numbers.Sperner using (bx; bx-false; bx-swap4; xs; xs-zero; xs-bx; xs-tele; xs-congr; xs-false)
open import VR.Numbers.Sperner3 using (ba; bo)

-- ── Booleans on ℕ ─────────────────────────────────────────────────────────────────────────────────────────────────
beqN : ℕ → ℕ → Bool
beqN zero zero = true
beqN zero (suc m) = false
beqN (suc n) zero = false
beqN (suc n) (suc m) = beqN n m

ltB : ℕ → ℕ → Bool
ltB zero zero = false
ltB zero (suc m) = true
ltB (suc n) zero = false
ltB (suc n) (suc m) = ltB n m

ge1 : ℕ → Bool
ge1 zero = false
ge1 (suc n) = true

ge2 : ℕ → Bool
ge2 zero = false
ge2 (suc n) = ge1 n

odd : ℕ → Bool
odd zero = false
odd (suc n) = not (odd n)

beqN-self : (n : ℕ) → beqN n n ≡ true
beqN-self zero = refl
beqN-self (suc n) = beqN-self n

beqN-eq : (a b : ℕ) → beqN a b ≡ true → a ≡ b
beqN-eq zero zero h = refl
beqN-eq zero (suc b) ()
beqN-eq (suc a) zero ()
beqN-eq (suc a) (suc b) h = cong suc (beqN-eq a b h)

beqN-lt : (a b : ℕ) → suc a ≤ b → beqN a b ≡ false
beqN-lt zero (suc b) h = refl
beqN-lt (suc a) (suc b) (s≤s h) = beqN-lt a b h

beqN-gt : (a b : ℕ) → suc b ≤ a → beqN a b ≡ false
beqN-gt (suc a) zero h = refl
beqN-gt (suc a) (suc b) (s≤s h) = beqN-gt a b h

ltB-true : (a b : ℕ) → suc a ≤ b → ltB a b ≡ true
ltB-true zero (suc b) h = refl
ltB-true (suc a) (suc b) (s≤s h) = ltB-true a b h

ltB-false : (a b : ℕ) → b ≤ a → ltB a b ≡ false
ltB-false zero zero h = refl
ltB-false (suc a) zero h = refl
ltB-false (suc a) (suc b) (s≤s h) = ltB-false a b h

bo-true : (a : Bool) → bo a true ≡ true
bo-true true = refl
bo-true false = refl

bo-false : (a : Bool) → bo a false ≡ a
bo-false true = refl
bo-false false = refl

ba-true : (a : Bool) → ba a true ≡ a
ba-true true = refl
ba-true false = refl

ba-l : (a b : Bool) → ba a b ≡ true → a ≡ true
ba-l true b h = refl
ba-l false b ()

ba-r : (a b : Bool) → ba a b ≡ true → b ≡ true
ba-r true b h = h
ba-r false b ()

bx-comm : (a b : Bool) → bx a b ≡ bx b a
bx-comm true true = refl
bx-comm true false = refl
bx-comm false true = refl
bx-comm false false = refl

-- ── counts and range sums ─────────────────────────────────────────────────────────────────────────────────────────
cnt : ℕ → List ℕ → ℕ
cnt t [] = 0
cnt t (x ∷ l) = if beqN t x then suc (cnt t l) else cnt t l

dl : ℕ → ℕ → ℕ
dl t x = if beqN t x then 1 else 0

cnt-cons : (t x : ℕ) (l : List ℕ) → cnt t (x ∷ l) ≡ dl t x + cnt t l
cnt-cons t x l with beqN t x
... | true = refl
... | false = refl

rs : (ℕ → ℕ) → ℕ → ℕ
rs f zero = 0
rs f (suc K) = f K + rs f K

rs-congr : (f g : ℕ → ℕ) (K : ℕ) → ((t : ℕ) → suc t ≤ K → f t ≡ g t) → rs f K ≡ rs g K
rs-congr f g zero H = refl
rs-congr f g (suc K) H = cong₂ _+_ (H K ≤-refl) (rs-congr f g K (λ t ht → H t (≤-trans ht ≤-suc)))

swap4+ : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap4+ a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (+-left-comm b c d)) (sym (+-assoc a c (b + d))))

rs-add : (f g : ℕ → ℕ) (K : ℕ) → rs (λ t → f t + g t) K ≡ rs f K + rs g K
rs-add f g zero = refl
rs-add f g (suc K) = trans (cong ((f K + g K) +_) (rs-add f g K)) (swap4+ (f K) (g K) (rs f K) (rs g K))

rs-zero : (K : ℕ) → rs (λ _ → 0) K ≡ 0
rs-zero zero = refl
rs-zero (suc K) = rs-zero K

dl-self : (x : ℕ) → dl x x ≡ 1
dl-self x = cong (λ b → if b then 1 else 0) (beqN-self x)

dl-lt : (t x : ℕ) → suc t ≤ x → dl t x ≡ 0
dl-lt t x h = cong (λ b → if b then 1 else 0) (beqN-lt t x h)

dl-gt : (t x : ℕ) → suc x ≤ t → dl t x ≡ 0
dl-gt t x h = cong (λ b → if b then 1 else 0) (beqN-gt t x h)

rs-single : (x K : ℕ) → suc x ≤ K → rs (λ t → dl t x) K ≡ 1
rs-single x (suc K) (s≤s h) with ≤-split h
... | inl refl = cong₂ _+_ (dl-self x) (trans (rs-congr (λ t → dl t x) (λ _ → 0) x (λ t ht → dl-lt t x ht)) (rs-zero x))
... | inr lt = cong₂ _+_ (dl-gt K x lt) (rs-single x K lt)

rs-shift : (f e : ℕ → ℕ) (K : ℕ) → ((t : ℕ) → suc t ≤ K → f t ≡ suc (e t)) → rs f K ≡ K + rs e K
rs-shift f e zero H = refl
rs-shift f e (suc K) H =
  trans (cong₂ _+_ (H K ≤-refl) (rs-shift f e K (λ t ht → H t (≤-trans ht ≤-suc))))
    (cong suc (+-left-comm (e K) K (rs e K)))

term-le-rs : (f : ℕ → ℕ) (u K : ℕ) → suc u ≤ K → f u ≤ rs f K
term-le-rs f u (suc K) (s≤s h) with ≤-split h
... | inl refl = ≤-+-r (f u) (rs f u)
... | inr lt = ≤-trans (term-le-rs f u K lt) (≤-+-l (f K) (rs f K))

AllLt : ℕ → List ℕ → Set
AllLt K [] = ⊤
AllLt K (x ∷ l) = (suc x ≤ K) × AllLt K l

-- The counts below K add up to the length.
sum-cnt : (K : ℕ) (l : List ℕ) → AllLt K l → rs (λ t → cnt t l) K ≡ length l
sum-cnt K [] h = rs-zero K
sum-cnt K (x ∷ l) (hx , hl) =
  trans (rs-congr (λ t → cnt t (x ∷ l)) (λ t → dl t x + cnt t l) K (λ t _ → cnt-cons t x l))
    (trans (rs-add (λ t → dl t x) (λ t → cnt t l) K) (cong₂ _+_ (rs-single x K hx) (sum-cnt K l hl)))

add-lcancel : (k a b : ℕ) → k + a ≡ k + b → a ≡ b
add-lcancel zero a b h = h
add-lcancel (suc k) a b h = add-lcancel k a b (suc-inj h)

-- ── xor over a list ───────────────────────────────────────────────────────────────────────────────────────────────
xsumL : {A : Set} → (A → Bool) → List A → Bool
xsumL g [] = false
xsumL g (a ∷ l) = bx (g a) (xsumL g l)

AllL : {A : Set} → (A → Set) → List A → Set
AllL P [] = ⊤
AllL P (a ∷ l) = P a × AllL P l

xsumL-congr : {A : Set} (g h : A → Bool) (l : List A) → AllL (λ a → g a ≡ h a) l → xsumL g l ≡ xsumL h l
xsumL-congr g h [] H = refl
xsumL-congr g h (a ∷ l) (e , H) = cong₂ bx e (xsumL-congr g h l H)

xsumL-ext : {A : Set} (g h : A → Bool) → ((a : A) → g a ≡ h a) → (l : List A) → xsumL g l ≡ xsumL h l
xsumL-ext g h H [] = refl
xsumL-ext g h H (a ∷ l) = cong₂ bx (H a) (xsumL-ext g h H l)

xsumL-map : {A B : Set} (g : B → Bool) (f : A → B) (l : List A) → xsumL g (map f l) ≡ xsumL (λ a → g (f a)) l
xsumL-map g f [] = refl
xsumL-map g f (a ∷ l) = cong (bx (g (f a))) (xsumL-map g f l)

xsumL-false : {A : Set} (g : A → Bool) (l : List A) → AllL (λ a → g a ≡ false) l → xsumL g l ≡ false
xsumL-false g [] H = refl
xsumL-false g (a ∷ l) (e , H) = trans (cong₂ bx e (xsumL-false g l H)) refl

AllL-mapP : {A B : Set} {P : A → Set} {Q : B → Set} (f : A → B) → ((a : A) → P a → Q (f a)) →
  (l : List A) → AllL P l → AllL Q (map f l)
AllL-mapP f H [] h = tt
AllL-mapP f H (a ∷ l) (p , h) = H a p , AllL-mapP f H l h

AllL-imp : {A : Set} {P Q : A → Set} → ((a : A) → P a → Q a) → (l : List A) → AllL P l → AllL Q l
AllL-imp H [] h = tt
AllL-imp H (a ∷ l) (p , h) = H a p , AllL-imp H l h

AllL-and : {A : Set} {P Q : A → Set} (l : List A) → AllL P l → AllL Q l → AllL (λ a → P a × Q a) l
AllL-and [] h h' = tt
AllL-and (a ∷ l) (p , h) (q , h') = (p , q) , AllL-and l h h'

-- ── facets ────────────────────────────────────────────────────────────────────────────────────────────────────────
picks : {A : Set} → List A → List (A × List A)
picks [] = []
picks (x ∷ l) = (x , l) ∷ map (λ p → fst p , (x ∷ snd p)) (picks l)

facets : {A : Set} → List A → List (List A)
facets l = map snd (picks l)

picks-fst : {A : Set} (H : A → Bool) (l : List A) → xsumL (λ p → H (fst p)) (picks l) ≡ xsumL H l
picks-fst H [] = refl
picks-fst H (x ∷ l) =
  cong (bx (H x)) (trans (xsumL-map (λ p → H (fst p)) (λ p → fst p , (x ∷ snd p)) (picks l)) (picks-fst H l))

PickC : List ℕ → ℕ × List ℕ → Set
PickC l p = (t : ℕ) → cnt t l ≡ dl t (fst p) + cnt t (snd p)

picks-cnt : (l : List ℕ) → AllL (PickC l) (picks l)
picks-cnt [] = tt
picks-cnt (x ∷ l) = (λ t → cnt-cons t x l) ,
  AllL-mapP (λ p → fst p , (x ∷ snd p)) (λ p h t →
    trans (cnt-cons t x l) (trans (cong (dl t x +_) (h t))
      (trans (+-left-comm (dl t x) (dl t (fst p)) (cnt t (snd p))) (cong (dl t (fst p) +_) (sym (cnt-cons t x (snd p)))))))
    (picks l) (picks-cnt l)

-- ── covering ──────────────────────────────────────────────────────────────────────────────────────────────────────
cov : ℕ → List ℕ → Bool
cov zero l = ge1 (cnt 0 l)
cov (suc m) l = ba (cov m l) (ge1 (cnt (suc m) l))

ge1-add : (d a : ℕ) → ge1 a ≡ true → ge1 (d + a) ≡ true
ge1-add d zero ()
ge1-add d (suc a) h = cong ge1 (+-suc d a)

cov-mono : (l r : List ℕ) (x : ℕ) → ((t : ℕ) → cnt t l ≡ dl t x + cnt t r) → (m : ℕ) → cov m r ≡ true → cov m l ≡ true
cov-mono l r x hc zero h = trans (cong ge1 (hc 0)) (ge1-add (dl 0 x) (cnt 0 r) h)
cov-mono l r x hc (suc m) h =
  cong₂ ba (cov-mono l r x hc m (ba-l (cov m r) _ h))
    (trans (cong ge1 (hc (suc m))) (ge1-add (dl (suc m) x) (cnt (suc m) r) (ba-r (cov m r) _ h)))

cov-ge1 : (m t : ℕ) (l : List ℕ) → cov m l ≡ true → t ≤ m → ge1 (cnt t l) ≡ true
cov-ge1 zero zero l h ht = h
cov-ge1 (suc m) t l h ht with ≤-split ht
... | inl refl = ba-r (cov m l) _ h
... | inr (s≤s lt) = cov-ge1 m t l (ba-l (cov m l) _ h) lt

trich : (x n : ℕ) → (suc x ≤ n) ⊎ ((x ≡ n) ⊎ (suc n ≤ x))
trich zero zero = inr (inl refl)
trich zero (suc n) = inl (s≤s z≤n)
trich (suc x) zero = inr (inr (s≤s z≤n))
trich (suc x) (suc n) with trich x n
... | inl h = inl (s≤s h)
... | inr (inl e) = inr (inl (cong suc e))
... | inr (inr h) = inr (inr (s≤s h))

-- A facet covers 0..m iff the dropped value occurred twice or is above m (when the simplex covers 0..m).
pick-cov : (l r : List ℕ) (x : ℕ) → ((t : ℕ) → cnt t l ≡ dl t x + cnt t r) →
  (m : ℕ) → cov m l ≡ true → cov m r ≡ bo (ge2 (cnt x l)) (ltB m x)
pick-cov l r x hc zero h = pick0 x hc h
  where
  pick0 : (x : ℕ) → ((t : ℕ) → cnt t l ≡ dl t x + cnt t r) → cov zero l ≡ true → cov zero r ≡ bo (ge2 (cnt x l)) (ltB zero x)
  pick0 zero hc h = trans (cong ge2 (sym (hc 0))) (sym (bo-false _))
  pick0 (suc x) hc h = trans (trans (cong ge1 (sym (hc 0))) h) (sym (bo-true _))
pick-cov l r x hc (suc m) h with trich x (suc m)
... | inl (s≤s lt) =
  trans (cong₂ ba (pick-cov l r x hc m h1) (trans (cong ge1 (hc (suc m) ∙₀ dl-gt (suc m) x (s≤s lt))) h2))
    (trans (cong (λ b → ba (bo (ge2 (cnt x l)) b) true) (ltB-false m x lt))
      (trans (ba-true _) (trans (bo-false _) (trans (sym (bo-false _)) (cong (bo (ge2 (cnt x l))) (sym (ltB-false (suc m) x (≤-trans lt ≤-suc))))))))
  where
  h1 = ba-l (cov m l) _ h
  h2 = ba-r (cov m l) _ h
  _∙₀_ : cnt (suc m) l ≡ dl (suc m) x + cnt (suc m) r → dl (suc m) x ≡ 0 → cnt (suc m) r ≡ cnt (suc m) l
  e ∙₀ d = sym (trans e (cong (_+ cnt (suc m) r) d))
... | inr (inl refl) =
  trans (cong₂ ba (trans (pick-cov l r x hc m h1) (trans (cong (bo (ge2 (cnt x l))) (ltB-true m (suc m) ≤-refl)) (bo-true _)))
      (cong ge2 (sym (trans (hc (suc m)) (cong (_+ cnt (suc m) r) (dl-self (suc m)))))))
    (trans refl (trans (sym (bo-false _)) (cong (bo (ge2 (cnt x l))) (sym (ltB-false (suc m) (suc m) ≤-refl)))))
  where
  h1 = ba-l (cov m l) _ h
... | inr (inr gt) =
  trans (cong₂ ba (trans (pick-cov l r x hc m h1) (trans (cong (bo (ge2 (cnt x l))) (ltB-true m x (≤-trans ≤-suc gt))) (bo-true _)))
      (trans (cong ge1 (sym (trans (hc (suc m)) (cong (_+ cnt (suc m) r) (dl-lt (suc m) x gt))))) h2))
    (trans refl (trans (sym (bo-true _)) (cong (bo (ge2 (cnt x l))) (sym (ltB-true (suc m) x gt)))))
  where
  h1 = ba-l (cov m l) _ h
  h2 = ba-r (cov m l) _ h

-- ── grouping by value ─────────────────────────────────────────────────────────────────────────────────────────────
xs-single : (H : ℕ → Bool) (x K : ℕ) → suc x ≤ K → xs (λ t → ba (beqN t x) (H t)) K ≡ H x
xs-single H x (suc K) (s≤s h) with ≤-split h
... | inl refl =
  trans (cong₂ bx (xs-false (λ t → ba (beqN t x) (H t)) x (λ t ht → cong (λ b → ba b (H t)) (beqN-lt t x ht)))
    (cong (λ b → ba b (H x)) (beqN-self x))) (lem (H x))
  where
  lem : (b : Bool) → bx false (ba true b) ≡ b
  lem true = refl
  lem false = refl
... | inr lt = trans (cong₂ bx (xs-single H x K lt) (cong (λ b → ba b (H K)) (beqN-gt K x lt))) (lem (H x) (H K))
  where
  lem : (a b : Bool) → bx a (ba false b) ≡ a
  lem a b = bx-false a

odd-flip : (o b h : Bool) → ba (if b then not o else o) h ≡ bx (ba o h) (ba b h)
odd-flip true true true = refl
odd-flip true true false = refl
odd-flip true false true = refl
odd-flip true false false = refl
odd-flip false true true = refl
odd-flip false true false = refl
odd-flip false false true = refl
odd-flip false false false = refl

odd-cons : (t x : ℕ) (l : List ℕ) → odd (cnt t (x ∷ l)) ≡ (if beqN t x then not (odd (cnt t l)) else odd (cnt t l))
odd-cons t x l with beqN t x
... | true = refl
... | false = refl

-- The xor of H over the entries, grouped by value.
group : (H : ℕ → Bool) (K : ℕ) (l : List ℕ) → AllLt K l → xsumL H l ≡ xs (λ t → ba (odd (cnt t l)) (H t)) K
group H K [] h = sym (xs-false (λ t → ba (odd 0) (H t)) K (λ _ _ → refl))
group H K (x ∷ l) (hx , hl) =
  sym (trans (xs-congr (λ t → ba (odd (cnt t (x ∷ l))) (H t)) (λ t → bx (ba (odd (cnt t l)) (H t)) (ba (beqN t x) (H t))) K
      (λ t _ → trans (cong (λ o → ba o (H t)) (odd-cons t x l)) (odd-flip (odd (cnt t l)) (beqN t x) (H t))))
    (trans (xs-bx (λ t → ba (odd (cnt t l)) (H t)) (λ t → ba (beqN t x) (H t)) K)
      (trans (cong₂ bx (sym (group H K l hl)) (xs-single H x K hx)) (bx-comm (xsumL H l) (H x)))))

-- ── the parity of one simplex ─────────────────────────────────────────────────────────────────────────────────────
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

pred-suc : (a : ℕ) → ge1 a ≡ true → a ≡ suc (pred a)
pred-suc zero ()
pred-suc (suc a) h = refl

le-one : (a : ℕ) → a ≤ 1 → (a ≡ 0) ⊎ (a ≡ 1)
le-one zero h = inl refl
le-one (suc zero) h = inr refl
le-one (suc (suc a)) (s≤s ())

suc-is : (m : ℕ) → suc (suc m) ≡ suc m + 1
suc-is m = cong suc (sym (trans (+-suc m 0) (cong suc (+-zero m))))

-- The parity of a simplex in dimension m+1.
parity : (m : ℕ) (l : List ℕ) → length l ≡ suc (suc m) → AllLt (suc (suc m)) l → cov (suc m) l ≡ xsumL (cov m) (facets l)
parity m l hlen hb with cov m l in hcl
... | false = sym (trans (xsumL-map (cov m) snd (picks l))
    (xsumL-false (λ p → cov m (snd p)) (picks l) (AllL-imp (λ p h → nf p h) (picks l) (picks-cnt l))))
  where
  nf : (p : ℕ × List ℕ) → PickC l p → cov m (snd p) ≡ false
  nf p h with cov m (snd p) in hr
  ... | false = refl
  ... | true = sym (trans (sym hcl) (cov-mono l (snd p) (fst p) h m hr))
... | true = sym (trans (xsumL-map (cov m) snd (picks l))
    (trans (xsumL-congr (λ p → cov m (snd p)) (λ p → H (fst p)) (picks l)
        (AllL-imp (λ p h → pick-cov l (snd p) (fst p) h m hcl) (picks l) (picks-cnt l)))
      (trans (picks-fst H l) (trans (group H (suc (suc m)) l hb) fin))))
  where
  H : ℕ → Bool
  H v = bo (ge2 (cnt v l)) (ltB m v)
  e : ℕ → ℕ
  e t = pred (cnt t l)
  he : (t : ℕ) → suc t ≤ suc m → cnt t l ≡ suc (e t)
  he t ht = pred-suc (cnt t l) (cov-ge1 m t l hcl (≤-pred' ht))
    where
    ≤-pred' : {a b : ℕ} → suc a ≤ suc b → a ≤ b
    ≤-pred' (s≤s q) = q
  c' : ℕ
  c' = cnt (suc m) l
  hs : c' + (suc m + rs e (suc m)) ≡ suc (suc m)
  hs = trans (cong (c' +_) (sym (rs-shift (λ t → cnt t l) e (suc m) he))) (trans (sum-cnt (suc (suc m)) l hb) hlen)
  h2 : c' + rs e (suc m) ≡ 1
  h2 = add-lcancel (suc m) (c' + rs e (suc m)) 1 (trans (+-left-comm (suc m) c' (rs e (suc m))) (trans hs (suc-is m)))
  low : (t : ℕ) → suc t ≤ suc m → ba (odd (cnt t l)) (H t) ≡ false
  low t ht = trans (cong (λ b → ba (odd (cnt t l)) (bo (ge2 (cnt t l)) b)) (ltB-false m t (pr ht)))
      (trans (cong (ba (odd (cnt t l))) (bo-false _)) (trans (cong (λ c → ba (odd c) (ge2 c)) (he t ht)) (two (e t) le)))
    where
    pr : {a b : ℕ} → suc a ≤ suc b → a ≤ b
    pr (s≤s q) = q
    le : e t ≤ 1
    le = subst (λ z → e t ≤ z) h2 (≤-trans (term-le-rs e t (suc m) ht) (≤-+-l c' (rs e (suc m))))
    two : (a : ℕ) → a ≤ 1 → ba (odd (suc a)) (ge2 (suc a)) ≡ false
    two zero _ = refl
    two (suc zero) _ = refl
    two (suc (suc a)) (s≤s ())
  top : c' ≤ 1
  top = subst (λ z → c' ≤ z) h2 (≤-+-r c' (rs e (suc m)))
  fin : xs (λ t → ba (odd (cnt t l)) (H t)) (suc (suc m)) ≡ ba true (ge1 c')
  fin = trans (cong₂ bx (xs-false (λ t → ba (odd (cnt t l)) (H t)) (suc m) low)
      (cong (λ b → ba (odd c') (bo (ge2 c') b)) (ltB-true m (suc m) ≤-refl)))
    (trans (cong (λ b → bx false (ba (odd c') b)) (bo-true (ge2 c'))) (tail c' top))
    where
    tail : (a : ℕ) → a ≤ 1 → bx false (ba (odd a) true) ≡ ba true (ge1 a)
    tail zero _ = refl
    tail (suc zero) _ = refl
    tail (suc (suc a)) (s≤s ())

-- ══ N2: the grid, by prisms ══════════════════════════════════════════════════════════════════════════════════════
xsumL-append : {A : Set} (g : A → Bool) (l1 l2 : List A) → xsumL g (l1 ++ l2) ≡ bx (xsumL g l1) (xsumL g l2)
xsumL-append g [] l2 = lem (xsumL g l2)
  where
  lem : (b : Bool) → b ≡ bx false b
  lem true = refl
  lem false = refl
xsumL-append g (a ∷ l1) l2 = trans (cong (bx (g a)) (xsumL-append g l1 l2)) (assoc (g a) (xsumL g l1) (xsumL g l2))
  where
  assoc : (a b c : Bool) → bx a (bx b c) ≡ bx (bx a b) c
  assoc true true true = refl
  assoc true true false = refl
  assoc true false true = refl
  assoc true false false = refl
  assoc false true true = refl
  assoc false true false = refl
  assoc false false true = refl
  assoc false false false = refl

xsumL-bx : {A : Set} (g h : A → Bool) (l : List A) → xsumL (λ a → bx (g a) (h a)) l ≡ bx (xsumL g l) (xsumL h l)
xsumL-bx g h [] = refl
xsumL-bx g h (a ∷ l) = trans (cong (bx (bx (g a) (h a))) (xsumL-bx g h l)) (bx-swap4 (g a) (h a) (xsumL g l) (xsumL h l))

cmap : {A B : Set} → (A → List B) → List A → List B
cmap f [] = []
cmap f (a ∷ l) = f a ++ cmap f l

lay : {B : Set} → (ℕ → List B) → ℕ → List B
lay F zero = []
lay F (suc K) = lay F K ++ F K

xsumL-cmap : {A B : Set} (g : B → Bool) (f : A → List B) (l : List A) →
  xsumL g (cmap f l) ≡ xsumL (λ a → xsumL g (f a)) l
xsumL-cmap g f [] = refl
xsumL-cmap g f (a ∷ l) = trans (xsumL-append g (f a) (cmap f l)) (cong (bx (xsumL g (f a))) (xsumL-cmap g f l))

xsumL-lay : {B : Set} (g : B → Bool) (F : ℕ → List B) (K : ℕ) → xsumL g (lay F K) ≡ xs (λ k → xsumL g (F k)) K
xsumL-lay g F zero = refl
xsumL-lay g F (suc K) = trans (xsumL-append g (lay F K) (F K)) (cong (λ t → bx t (xsumL g (F K))) (xsumL-lay g F K))

facets-cons : {A : Set} (g : List A → Bool) (x : A) (s : List A) →
  xsumL g (facets (x ∷ s)) ≡ bx (g s) (xsumL (λ f → g (x ∷ f)) (facets s))
facets-cons g x s = cong (bx (g s))
  (trans (xsumL-map g snd (map (λ p → fst p , (x ∷ snd p)) (picks s)))
    (trans (xsumL-map (λ p → g (snd p)) (λ p → fst p , (x ∷ snd p)) (picks s))
      (sym (xsumL-map (λ f → g (x ∷ f)) snd (picks s)))))

facets-map : {A B : Set} (f : A → B) (s : List A) (h : List B → Bool) →
  xsumL h (facets (map f s)) ≡ xsumL (λ σ → h (map f σ)) (facets s)
facets-map f [] h = refl
facets-map f (x ∷ s) h = trans (facets-cons h (f x) (map f s))
  (trans (cong (bx (h (map f s))) (facets-map f s (λ σ → h (f x ∷ σ)))) (sym (facets-cons (λ σ → h (map f σ)) x s)))

length-map : {A B : Set} (f : A → B) (l : List A) → length (map f l) ≡ length l
length-map f [] = refl
length-map f (a ∷ l) = cong suc (length-map f l)

-- The points of a simplex lifted to layer k.
low : ℕ → List (List ℕ) → List (List ℕ)
low k τ = map (k ∷_) τ

-- The prism over τ between layers k and k+1: the simplices (k,w0)…(k,wp),(k+1,wp)…(k+1,wm).
prism : ℕ → List (List ℕ) → List (List (List ℕ))
prism k [] = []
prism k (a ∷ τ) = ((k ∷ a) ∷ (suc k ∷ a) ∷ low (suc k) τ) ∷ map ((k ∷ a) ∷_) (prism k τ)

bool6 : (a b c P X Y : Bool) → bx (bx b (bx c X)) (bx P (bx (bx a c) Y)) ≡ bx (bx a b) (bx P (bx X Y))
bool6 true true true true true true = refl
bool6 true true true true true false = refl
bool6 true true true true false true = refl
bool6 true true true true false false = refl
bool6 true true true false true true = refl
bool6 true true true false true false = refl
bool6 true true true false false true = refl
bool6 true true true false false false = refl
bool6 true true false true true true = refl
bool6 true true false true true false = refl
bool6 true true false true false true = refl
bool6 true true false true false false = refl
bool6 true true false false true true = refl
bool6 true true false false true false = refl
bool6 true true false false false true = refl
bool6 true true false false false false = refl
bool6 true false true true true true = refl
bool6 true false true true true false = refl
bool6 true false true true false true = refl
bool6 true false true true false false = refl
bool6 true false true false true true = refl
bool6 true false true false true false = refl
bool6 true false true false false true = refl
bool6 true false true false false false = refl
bool6 true false false true true true = refl
bool6 true false false true true false = refl
bool6 true false false true false true = refl
bool6 true false false true false false = refl
bool6 true false false false true true = refl
bool6 true false false false true false = refl
bool6 true false false false false true = refl
bool6 true false false false false false = refl
bool6 false true true true true true = refl
bool6 false true true true true false = refl
bool6 false true true true false true = refl
bool6 false true true true false false = refl
bool6 false true true false true true = refl
bool6 false true true false true false = refl
bool6 false true true false false true = refl
bool6 false true true false false false = refl
bool6 false true false true true true = refl
bool6 false true false true true false = refl
bool6 false true false true false true = refl
bool6 false true false true false false = refl
bool6 false true false false true true = refl
bool6 false true false false true false = refl
bool6 false true false false false true = refl
bool6 false true false false false false = refl
bool6 false false true true true true = refl
bool6 false false true true true false = refl
bool6 false false true true false true = refl
bool6 false false true true false false = refl
bool6 false false true false true true = refl
bool6 false false true false true false = refl
bool6 false false true false false true = refl
bool6 false false true false false false = refl
bool6 false false false true true true = refl
bool6 false false false true true false = refl
bool6 false false false true false true = refl
bool6 false false false true false false = refl
bool6 false false false false true true = refl
bool6 false false false false true false = refl
bool6 false false false false false true = refl
bool6 false false false false false false = refl

-- The prism formula (over xor-sums).
prism-formula : (k : ℕ) (τ : List (List ℕ)) (g : List (List ℕ) → Bool) →
  xsumL (λ S → xsumL g (facets S)) (prism k τ) ≡
    bx (bx (g (low k τ)) (g (low (suc k) τ))) (xsumL (λ σ → xsumL g (prism k σ)) (facets τ))
prism-formula k [] g = lem (g [])
  where
  lem : (b : Bool) → false ≡ bx (bx b b) false
  lem true = refl
  lem false = refl
prism-formula k (a ∷ τ) g =
  trans (cong₂ bx (trans (facets-cons g (k ∷ a) S0) (cong (bx (g S0)) (facets-cons g' (suc k ∷ a) (low (suc k) τ))))
      (trans (xsumL-map (λ S → xsumL g (facets S)) ((k ∷ a) ∷_) (prism k τ))
        (trans (xsumL-ext (λ S → xsumL g (facets ((k ∷ a) ∷ S))) (λ S → bx (g S) (xsumL g' (facets S))) (λ S → facets-cons g (k ∷ a) S) (prism k τ))
          (trans (xsumL-bx g (λ S → xsumL g' (facets S)) (prism k τ)) (cong (bx (xsumL g (prism k τ))) (prism-formula k τ g'))))))
    (trans (cong (λ z → bx (bx (g S0) (bx (g' (low (suc k) τ)) z)) (bx (xsumL g (prism k τ)) (bx (bx (g' (low k τ)) (g' (low (suc k) τ))) (xsumL (λ σ → xsumL g' (prism k σ)) (facets τ)))))
          (facets-map (suc k ∷_) τ (λ f → g' ((suc k ∷ a) ∷ f))))
      (trans (bool6 (g' (low k τ)) (g S0) (g' (low (suc k) τ)) (xsumL g (prism k τ)) (xsumL (λ σ → g' ((suc k ∷ a) ∷ map (suc k ∷_) σ)) (facets τ)) (xsumL (λ σ → xsumL g' (prism k σ)) (facets τ)))
        (sym (cong₂ bx refl (trans (facets-cons (λ σ → xsumL g (prism k σ)) a τ)
          (cong (bx (xsumL g (prism k τ))) (trans (xsumL-ext _ _ (λ σ → e3 σ) (facets τ))
            (xsumL-bx (λ σ → g ((k ∷ a) ∷ (suc k ∷ a) ∷ low (suc k) σ)) (λ σ → xsumL g' (prism k σ)) (facets τ)))))))))
  where
  S0 : List (List ℕ)
  S0 = (suc k ∷ a) ∷ low (suc k) τ
  g' : List (List ℕ) → Bool
  g' f = g ((k ∷ a) ∷ f)
  e3 : (σ : List (List ℕ)) → xsumL g (prism k (a ∷ σ)) ≡ bx (g ((k ∷ a) ∷ (suc k ∷ a) ∷ low (suc k) σ)) (xsumL g' (prism k σ))
  e3 σ = cong (bx (g ((k ∷ a) ∷ (suc k ∷ a) ∷ low (suc k) σ))) (xsumL-map g ((k ∷ a) ∷_) (prism k σ))

-- The grid 0..N in every axis, triangulated by prisms.
G : ℕ → ℕ → List (List (List ℕ))
G N zero = ([] ∷ []) ∷ []
G N (suc n) = lay (λ k → cmap (prism k) (G N n)) N

-- Its boundary, face by face: bottom, top, and the prisms over the boundary of G N n.
Bd : ℕ → ℕ → List (List (List ℕ))
Bd N zero = [] ∷ []
Bd N (suc n) = (map (low 0) (G N n) ++ map (low N) (G N n)) ++ lay (λ k → cmap (prism k) (Bd N n)) N

-- The boundary of the grid (over xor-sums): every inner facet is met twice.
boundary : (N n : ℕ) (g : List (List ℕ) → Bool) → xsumL (λ s → xsumL g (facets s)) (G N n) ≡ xsumL g (Bd N n)
boundary N zero g = bx-false (bx (g []) false)
boundary N (suc n) g =
  trans (xsumL-lay Φ (λ k → cmap (prism k) (G N n)) N)
    (trans (xs-congr (λ k → xsumL Φ (cmap (prism k) (G N n))) (λ k → bx (bx (A k) (A (suc k))) (B k)) N per)
      (trans (xs-bx (λ k → bx (A k) (A (suc k))) B N) (trans (cong (λ t → bx t (xs B N)) (xs-tele A N)) (sym rhs))))
  where
  Φ : List (List ℕ) → Bool
  Φ s = xsumL g (facets s)
  A : ℕ → Bool
  A k = xsumL (λ τ → g (low k τ)) (G N n)
  B : ℕ → Bool
  B k = xsumL (λ σ → xsumL g (prism k σ)) (Bd N n)
  per : (k : ℕ) → suc k ≤ N → xsumL Φ (cmap (prism k) (G N n)) ≡ bx (bx (A k) (A (suc k))) (B k)
  per k _ = trans (xsumL-cmap Φ (prism k) (G N n))
    (trans (xsumL-ext _ _ (λ τ → prism-formula k τ g) (G N n))
      (trans (xsumL-bx (λ τ → bx (g (low k τ)) (g (low (suc k) τ))) (λ τ → xsumL (λ σ → xsumL g (prism k σ)) (facets τ)) (G N n))
        (cong₂ bx (xsumL-bx (λ τ → g (low k τ)) (λ τ → g (low (suc k) τ)) (G N n)) (boundary N n (λ σ → xsumL g (prism k σ))))))
  rhs : xsumL g ((map (low 0) (G N n) ++ map (low N) (G N n)) ++ lay (λ k → cmap (prism k) (Bd N n)) N) ≡ bx (bx (A 0) (A N)) (xs B N)
  rhs = trans (xsumL-append g (map (low 0) (G N n) ++ map (low N) (G N n)) (lay (λ k → cmap (prism k) (Bd N n)) N))
    (cong₂ bx (trans (xsumL-append g (map (low 0) (G N n)) (map (low N) (G N n))) (cong₂ bx (xsumL-map g (low 0) (G N n)) (xsumL-map g (low N) (G N n))))
      (trans (xsumL-lay g (λ k → cmap (prism k) (Bd N n)) N) (xs-congr _ _ N (λ k _ → xsumL-cmap g (prism k) (Bd N n)))))

-- ── what every simplex of the grid is ─────────────────────────────────────────────────────────────────────────────
-- A point of the grid: n coordinates, each ≤ N.
InG : ℕ → ℕ → List ℕ → Set
InG N zero [] = ⊤
InG N zero (x ∷ w) = ⊥
InG N (suc n) [] = ⊥
InG N (suc n) (x ∷ w) = (x ≤ N) × InG N n w

-- A base corner of a unit box: n coordinates, each < N.
InC : ℕ → ℕ → List ℕ → Set
InC N zero [] = ⊤
InC N zero (x ∷ w) = ⊥
InC N (suc n) [] = ⊥
InC N (suc n) (x ∷ w) = (suc x ≤ N) × InC N n w

-- w is a corner of the unit box at v.
InBoxN : List ℕ → List ℕ → Set
InBoxN [] [] = ⊤
InBoxN [] (x ∷ w) = ⊥
InBoxN (v ∷ vs) [] = ⊥
InBoxN (v ∷ vs) (x ∷ w) = ((x ≡ v) ⊎ (x ≡ suc v)) × InBoxN vs w

AllL-append : {A : Set} {P : A → Set} (l1 l2 : List A) → AllL P l1 → AllL P l2 → AllL P (l1 ++ l2)
AllL-append [] l2 h1 h2 = h2
AllL-append (a ∷ l1) l2 (p , h1) h2 = p , AllL-append l1 l2 h1 h2

AllL-cmap : {A B : Set} {P : A → Set} {Q : B → Set} (f : A → List B) → ((a : A) → P a → AllL Q (f a)) →
  (l : List A) → AllL P l → AllL Q (cmap f l)
AllL-cmap f H [] h = tt
AllL-cmap f H (a ∷ l) (p , h) = AllL-append (f a) (cmap f l) (H a p) (AllL-cmap f H l h)

AllL-lay : {B : Set} {Q : B → Set} (F : ℕ → List B) (K : ℕ) → ((k : ℕ) → suc k ≤ K → AllL Q (F k)) → AllL Q (lay F K)
AllL-lay F zero H = tt
AllL-lay F (suc K) H = AllL-append (lay F K) (F K) (AllL-lay F K (λ k hk → H k (≤-trans hk ≤-suc))) (H K ≤-refl)

-- Points of the prism's simplices: k ∷ w or (k+1) ∷ w for points w of τ.
prism-pts : {P Q : List ℕ → Set} (k : ℕ) → ((w : List ℕ) → P w → Q (k ∷ w) × Q (suc k ∷ w)) →
  (τ : List (List ℕ)) → AllL P τ → AllL (AllL Q) (prism k τ)
prism-pts k H [] h = tt
prism-pts k H (a ∷ τ) (p , h) =
  (fst (H a p) , snd (H a p) , AllL-mapP (suc k ∷_) (λ w hw → snd (H w hw)) τ h) ,
  AllL-mapP ((k ∷ a) ∷_) (λ S hS → fst (H a p) , hS) (prism k τ) (prism-pts k H τ h)

prism-len : (k : ℕ) (τ : List (List ℕ)) → AllL (λ S → length S ≡ suc (length τ)) (prism k τ)
prism-len k [] = tt
prism-len k (a ∷ τ) = cong suc (cong suc (length-map (suc k ∷_) τ)) ,
  AllL-mapP ((k ∷ a) ∷_) (λ S h → cong suc h) (prism k τ) (prism-len k τ)

-- A simplex of the n-grid: n+1 grid points, all corners of one unit box.
Cell : ℕ → ℕ → List (List ℕ) → Set
Cell N n s = (length s ≡ suc n) × AllL (InG N n) s × Σ (List ℕ) (λ v → InC N n v × AllL (InBoxN v) s)

G-cell : (N n : ℕ) → AllL (Cell N n) (G N n)
G-cell N zero = (refl , (tt , tt) , [] , tt , (tt , tt)) , tt
G-cell N (suc n) = AllL-lay _ N (λ k hk → AllL-cmap (prism k) (λ τ c → per k hk τ c) (G N n) (G-cell N n))
  where
  per : (k : ℕ) → suc k ≤ N → (τ : List (List ℕ)) → Cell N n τ → AllL (Cell N (suc n)) (prism k τ)
  per k hk τ (hl , hg , v , hv , hb) =
    AllL-imp (λ S h → trans (fst (fst h)) (cong suc hl) , snd (fst h) , (k ∷ v) , (hk , hv) , snd h) (prism k τ)
      (AllL-and (prism k τ) (AllL-and (prism k τ) (prism-len k τ)
          (prism-pts {Q = InG N (suc n)} k (λ w hw → (≤-pred hk , hw) , (hk , hw)) τ hg))
        (prism-pts {Q = InBoxN (k ∷ v)} k (λ w hw → (inl refl , hw) , (inr refl , hw)) τ hb))

-- ── the boundary conditions ───────────────────────────────────────────────────────────────────────────────────────
-- Sperner's conditions on the faces (head coordinate ↔ the top label).
Side : ℕ → ℕ → (List ℕ → ℕ) → Set
Side N zero L = ⊤
Side N (suc n) L = ((w : List ℕ) → InG N n w → ¬ (L (0 ∷ w) ≡ suc n)) × ((w : List ℕ) → InG N n w → suc n ≤ L (N ∷ w)) ×
  ((x : ℕ) → x ≤ N → Side N n (λ w → L (x ∷ w)))

-- The labels are 0..n and the face conditions hold.
Bnd : ℕ → ℕ → (List ℕ → ℕ) → Set
Bnd N n L = ((w : List ℕ) → InG N n w → L w ≤ n) × Side N n L

-- The coordinate at position d (0 beyond the end).
nthN : List ℕ → ℕ → ℕ
nthN [] d = 0
nthN (x ∷ w) zero = x
nthN (x ∷ w) (suc d) = nthN w d

FaceAt : ℕ → (List ℕ → ℕ) → ℕ → ℕ → List ℕ → Set
FaceAt N L c d w = ((nthN w d ≡ 0) → ¬ (L w ≡ suc c)) × ((nthN w d ≡ N) → suc c ≤ L w)

side-at : (N n : ℕ) (L : List ℕ → ℕ) → Side N n L → (c d : ℕ) (w : List ℕ) → suc (c + d) ≡ n → InG N n w → FaceAt N L c d w
side-at N zero L hS c d w () hw
side-at N (suc n) L hS c d [] e ()
side-at N (suc n) L (h0 , hN , hs) c zero (x ∷ w) e (hx , hw) with trans (sym (+-zero c)) (suc-inj e)
... | refl = (λ x0 eq → h0 w hw (trans (cong (λ y → L (y ∷ w)) (sym x0)) eq)) ,
  (λ xN → subst (λ y → suc c ≤ L (y ∷ w)) (sym xN) (hN w hw))
side-at N (suc n) L (h0 , hN , hs) c (suc d) (x ∷ w) e (hx , hw) =
  side-at N n (λ w → L (x ∷ w)) (hs x hx) c d w (trans (sym (+-suc c d)) (suc-inj e)) hw

-- The face conditions from their positional form.
side-of : (N n : ℕ) (L : List ℕ → ℕ) → ((c d : ℕ) (w : List ℕ) → suc (c + d) ≡ n → InG N n w → FaceAt N L c d w) → Side N n L
side-of N zero L H = tt
side-of N (suc n) L H =
  (λ w hw → fst (H n 0 (0 ∷ w) (cong suc (+-zero n)) (z≤n , hw)) refl) ,
  (λ w hw → snd (H n 0 (N ∷ w) (cong suc (+-zero n)) (≤-refl , hw)) refl) ,
  (λ x hx → side-of N n (λ w → L (x ∷ w)) (λ c d w e hw → H c (suc d) (x ∷ w) (cong suc (trans (+-suc c d) e)) (hx , hw)))

cnt-zero : (t : ℕ) (l : List ℕ) → AllL (λ v → ¬ (v ≡ t)) l → cnt t l ≡ 0
cnt-zero t [] h = refl
cnt-zero t (x ∷ l) (hx , h) with beqN t x in eq
... | true = ⊥-elim (hx (sym (beqN-eq t x eq)))
... | false = cnt-zero t l h

cov-false : (m t : ℕ) (l : List ℕ) → t ≤ m → cnt t l ≡ 0 → cov m l ≡ false
cov-false m t l ht h0 with cov m l in hc
... | false = refl
... | true = ⊥-elim (true≢false (trans (sym (cov-ge1 m t l hc ht)) (cong ge1 h0)))

-- A simplex of the boundary lies on one face.
OnFace : ℕ → ℕ → List (List ℕ) → Set
OnFace N n σ = AllL (InG N n) σ × ((σ ≡ []) ⊎ Σ ℕ (λ c → Σ ℕ (λ d → (suc (c + d) ≡ n) ×
  (AllL (λ w → nthN w d ≡ 0) σ ⊎ AllL (λ w → nthN w d ≡ N) σ))))

-- The prism part of the boundary lies on faces at positions ≥ 1, with the label bound c + 1 ≤ n.
OnSide : ℕ → ℕ → List (List ℕ) → Set
OnSide N n T = AllL (InG N (suc n)) T × ((T ≡ []) ⊎ Σ ℕ (λ c → Σ ℕ (λ d → (suc (c + d) ≡ n) ×
  (AllL (λ w → nthN w (suc d) ≡ 0) T ⊎ AllL (λ w → nthN w (suc d) ≡ N) T))))

rest-side : (N n : ℕ) → AllL (OnFace N n) (Bd N n) → AllL (OnSide N n) (lay (λ k → cmap (prism k) (Bd N n)) N)
rest-side N n hB = AllL-lay _ N (λ k hk → AllL-cmap (prism k) (λ σ hσ → per k hk σ hσ) (Bd N n) hB)
  where
  per : (k : ℕ) → suc k ≤ N → (σ : List (List ℕ)) → OnFace N n σ → AllL (OnSide N n) (prism k σ)
  per k hk σ (hg , inl refl) = tt
  per k hk σ (hg , inr (c , d , e , inl hz)) =
    AllL-imp (λ T hT → AllL-imp (λ _ h → fst h) T hT , inr (c , d , e , inl (AllL-imp (λ _ h → snd h) T hT))) (prism k σ)
      (prism-pts {P = λ w → InG N n w × (nthN w d ≡ 0)} {Q = λ w → InG N (suc n) w × (nthN w (suc d) ≡ 0)} k
        (λ w hw → ((≤-pred hk , fst hw) , snd hw) , ((hk , fst hw) , snd hw)) σ (AllL-and σ hg hz))
  per k hk σ (hg , inr (c , d , e , inr hn)) =
    AllL-imp (λ T hT → AllL-imp (λ _ h → fst h) T hT , inr (c , d , e , inr (AllL-imp (λ _ h → snd h) T hT))) (prism k σ)
      (prism-pts {P = λ w → InG N n w × (nthN w d ≡ N)} {Q = λ w → InG N (suc n) w × (nthN w (suc d) ≡ N)} k
        (λ w hw → ((≤-pred hk , fst hw) , snd hw) , ((hk , fst hw) , snd hw)) σ (AllL-and σ hg hn))

Bd-face : (N n : ℕ) → AllL (OnFace N n) (Bd N n)
Bd-face N zero = (tt , inl refl) , tt
Bd-face N (suc n) =
  AllL-append (map (low 0) (G N n) ++ map (low N) (G N n)) _
    (AllL-append (map (low 0) (G N n)) (map (low N) (G N n))
      (AllL-mapP (low 0) (λ τ c → AllL-mapP (0 ∷_) (λ w hw → z≤n , hw) τ (fst (snd c)) ,
          inr (n , 0 , cong suc (+-zero n) , inl (AllL-mapP {Q = λ w → nthN w 0 ≡ 0} (0 ∷_) (λ _ _ → refl) τ (fst (snd c))))) (G N n) (G-cell N n))
      (AllL-mapP (low N) (λ τ c → AllL-mapP (N ∷_) (λ w hw → ≤-refl , hw) τ (fst (snd c)) ,
          inr (n , 0 , cong suc (+-zero n) , inr (AllL-mapP {Q = λ w → nthN w 0 ≡ N} (N ∷_) (λ _ _ → refl) τ (fst (snd c))))) (G N n) (G-cell N n)))
    (AllL-imp conv _ (rest-side N n (Bd-face N n)))
  where
  conv : (T : List (List ℕ)) → OnSide N n T → OnFace N (suc n) T
  conv T (hg , inl e) = hg , inl e
  conv T (hg , inr (c , d , e , z)) = hg , inr (c , suc d , cong suc (trans (+-suc c d) e) , z)

-- ── Sperner in dimension n ────────────────────────────────────────────────────────────────────────────────────────
AllLt-of : (K : ℕ) (l : List ℕ) → AllL (λ x → suc x ≤ K) l → AllLt K l
AllLt-of K [] h = tt
AllLt-of K (x ∷ l) (p , h) = p , AllLt-of K l h

le-of-le-succ-ne : (a n : ℕ) → a ≤ suc n → ¬ (a ≡ suc n) → a ≤ n
le-of-le-succ-ne a n h ne with ≤-split h
... | inl e = ⊥-elim (ne e)
... | inr (s≤s q) = q

cov-nil : (m : ℕ) → cov m [] ≡ false
cov-nil m = cov-false m 0 [] z≤n refl

map-map : {A B C : Set} (f : A → B) (g : B → C) (l : List A) → map g (map f l) ≡ map (λ a → g (f a)) l
map-map f g [] = refl
map-map f g (a ∷ l) = cong (g (f a) ∷_) (map-map f g l)

-- Odd count of full simplices (Sperner's lemma in dimension n, on the N-grid).
odd-full : (N n : ℕ) (L : List ℕ → ℕ) → Bnd N n L → xsumL (λ s → cov n (map L s)) (G N n) ≡ true
odd-full N zero L (hl , _) with L [] | hl [] tt
... | zero | _ = refl
... | suc a | ()
odd-full N (suc n) L (hl , h0 , hN , hs) =
  trans step1 (trans (boundary N (suc n) (λ σ → cov n (map L σ)))
    (trans (xsumL-append (λ σ → cov n (map L σ)) (map (low 0) (G N n) ++ map (low N) (G N n)) _)
      (trans (cong₂ bx (trans (xsumL-append (λ σ → cov n (map L σ)) (map (low 0) (G N n)) (map (low N) (G N n)))
          (cong₂ bx (trans (xsumL-map (λ σ → cov n (map L σ)) (low 0) (G N n)) bot)
            (trans (xsumL-map (λ σ → cov n (map L σ)) (low N) (G N n)) top))) rest) refl)))
  where
  step1 : xsumL (λ s → cov (suc n) (map L s)) (G N (suc n)) ≡ xsumL (λ s → xsumL (λ f → cov n (map L f)) (facets s)) (G N (suc n))
  step1 = xsumL-congr _ _ (G N (suc n)) (AllL-imp (λ s c →
      trans (parity n (map L s) (trans (length-map L s) (fst c))
          (AllLt-of (suc (suc n)) (map L s) (AllL-mapP L (λ w hw → s≤s (hl w hw)) s (fst (snd c)))))
        (facets-map L s (cov n))) (G N (suc n)) (G-cell N (suc n)))
  bot : xsumL (λ τ → cov n (map L (low 0 τ))) (G N n) ≡ true
  bot = trans (xsumL-ext _ _ (λ τ → cong (cov n) (map-map (0 ∷_) L τ)) (G N n))
    (odd-full N n (λ w → L (0 ∷ w)) ((λ w hw → le-of-le-succ-ne (L (0 ∷ w)) n (hl (0 ∷ w) (z≤n , hw)) (h0 w hw)) , hs 0 z≤n))
  nz : (a : ℕ) → suc n ≤ a → ¬ (a ≡ 0)
  nz zero () e
  nz (suc a) h ()
  top : xsumL (λ τ → cov n (map L (low N τ))) (G N n) ≡ false
  top = xsumL-false _ (G N n) (AllL-imp (λ τ c → trans (cong (cov n) (map-map (N ∷_) L τ))
      (cov-false n 0 _ z≤n (cnt-zero 0 _ (AllL-mapP (λ w → L (N ∷ w)) (λ w hw → nz (L (N ∷ w)) (hN w hw)) τ (fst (snd c))))))
    (G N n) (G-cell N n))
  per : (T : List (List ℕ)) → OnSide N n T → cov n (map L T) ≡ false
  per T (hg , inl refl) = cov-nil n
  per T (hg , inr (c , d , e , inl hz)) =
    cov-false n (suc c) (map L T) (subst (suc c ≤_) e (s≤s (≤-+-r c d)))
      (cnt-zero (suc c) (map L T) (AllL-mapP L (λ w hw → fst (side-at N (suc n) L (h0 , hN , hs) c (suc d) w
        (cong suc (trans (+-suc c d) e)) (fst hw)) (snd hw)) T (AllL-and T hg hz)))
  per T (hg , inr (c , d , e , inr hn)) =
    cov-false n 0 (map L T) z≤n (cnt-zero 0 (map L T) (AllL-mapP L (λ w hw z → nz0 (L w) (snd (side-at N (suc n) L (h0 , hN , hs) c (suc d) w
        (cong suc (trans (+-suc c d) e)) (fst hw)) (snd hw)) z) T (AllL-and T hg hn)))
    where
    nz0 : (a : ℕ) → suc c ≤ a → ¬ (a ≡ 0)
    nz0 zero () z
    nz0 (suc a) h ()
  rest : xsumL (λ σ → cov n (map L σ)) (lay (λ k → cmap (prism k) (Bd N n)) N) ≡ false
  rest = xsumL-false _ _ (AllL-imp per _ (rest-side N n (Bd-face N n)))

-- The first entry passing the test (d if none).
firstT : {A : Set} → (A → Bool) → A → List A → A
firstT g d [] = d
firstT g d (a ∷ l) = if g a then a else firstT g d l

firstT-spec : {A : Set} {P : A → Set} (g : A → Bool) (d : A) (l : List A) → AllL P l → xsumL g l ≡ true →
  P (firstT g d l) × (g (firstT g d l) ≡ true)
firstT-spec g d [] h ()
firstT-spec g d (a ∷ l) (p , H) h with g a in ga
... | true = p , ga
... | false = firstT-spec g d l H (trans (sym (bx-fl (xsumL g l))) h)
  where
  bx-fl : (b : Bool) → bx false b ≡ b
  bx-fl true = refl
  bx-fl false = refl

-- The search: the first fully labelled cell of the grid.
findCell : ℕ → ℕ → (List ℕ → ℕ) → List (List ℕ)
findCell N n L = firstT (λ s → cov n (map L s)) [] (G N n)

-- Sperner's lemma in dimension n, the cell COMPUTED.
spernerN : (N n : ℕ) (L : List ℕ → ℕ) → Bnd N n L → Cell N n (findCell N n L) × (cov n (map L (findCell N n L)) ≡ true)
spernerN N n L h = firstT-spec (λ s → cov n (map L s)) [] (G N n) (G-cell N n) (odd-full N n L h)
