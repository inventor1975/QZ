-- ZTL.ZComplete — EXPRESSIVE COMPLETENESS: every two-valued function of finitely many atoms (each three-valued) is a
-- ZTL formula (a three-way DNF over the atoms' values); and CRAIG INTERPOLATION for ZTL's T-consequence.
-- Twin of ../ZTL/lean/ZComplete.lean (namespace V.Cpl).
module ZTL.ZComplete where

open import Prelude.Base
open import Prelude.List using (_++_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; occurs)
open import ZTL.NoGift using (evalF-congr-occ)

toV : Bool → V
toV true = T
toV false = F

constF : Bool → Fm
constF true = top
constF false = bot

evalF-constF : (v : ℕ → V) (b : Bool) → evalF v (constF b) ≡ toV b
evalF-constF v true = refl
evalF-constF v false = refl

upd : (ℕ → V) → ℕ → V → ℕ → V
upd v x c n = if eqb n x then c else v n

agree : List ℕ → (ℕ → V) → (ℕ → V) → Set
agree [] _ _ = ⊤
agree (y ∷ ys) v w = (v y ≡ w y) × agree ys v w

Dep : List ℕ → ((ℕ → V) → Bool) → Set
Dep xs g = (v w : ℕ → V) → agree xs v w → g v ≡ g w

upd-at : (v : ℕ → V) (x : ℕ) (c : V) → upd v x c x ≡ c
upd-at v x c rewrite eqb-refl x = refl

agree-upd : (x : ℕ) (c : V) (ys : List ℕ) (v w : ℕ → V) → agree ys v w → agree ys (upd v x c) (upd w x c)
agree-upd x c [] v w _ = tt
agree-upd x c (y ∷ ys) v w (hy , hys) = step , agree-upd x c ys v w hys
  where
  step : upd v x c y ≡ upd w x c y
  step with eqb y x
  ... | true = refl
  ... | false = hy

agree-upd-self : (x : ℕ) (v : ℕ → V) (ys : List ℕ) → agree ys (upd v x (v x)) v
agree-upd-self x v [] = tt
agree-upd-self x v (y ∷ ys) = step , agree-upd-self x v ys
  where
  step : upd v x (v x) y ≡ v y
  step with eqb y x in e
  ... | true = cong v (sym (eqb-true y x e))
  ... | false = refl

-- The three selectors: x is T / F / Z.
jTF jFF jZF : ℕ → Fm
jTF x = conj (atom x) (atom x)
jFF x = conj (neg (atom x)) (neg (atom x))
jZF x = neg (xnor (atom x) (atom x))

-- The three-way DNF of g over the atoms xs.
dnf : List ℕ → ((ℕ → V) → Bool) → Fm
dnf [] g = constF (g (λ _ → Z))
dnf (x ∷ xs) g = disj (disj (conj (jTF x) (dnf xs (λ v → g (upd v x T)))) (conj (jFF x) (dnf xs (λ v → g (upd v x F)))))
                      (conj (jZF x) (dnf xs (λ v → g (upd v x Z))))

pick3 : V → Bool → Bool → Bool → V
pick3 T a b c = toV a
pick3 F a b c = toV b
pick3 Z a b c = toV c

select : (x : V) (a b c : Bool) →
  zor (zor (zand (zand x x) (toV a)) (zand (zand (znot x) (znot x)) (toV b))) (zand (znot (zxnor x x)) (toV c)) ≡ pick3 x a b c
select T true true true = refl
select T true true false = refl
select T true false true = refl
select T true false false = refl
select T false true true = refl
select T false true false = refl
select T false false true = refl
select T false false false = refl
select F true true true = refl
select F true true false = refl
select F true false true = refl
select F true false false = refl
select F false true true = refl
select F false true false = refl
select F false false true = refl
select F false false false = refl
select Z true true true = refl
select Z true true false = refl
select Z true false true = refl
select Z true false false = refl
select Z false true true = refl
select Z false true false = refl
select Z false false true = refl
select Z false false false = refl

dep-upd : (x : ℕ) (c : V) (xs : List ℕ) (g : (ℕ → V) → Bool) → Dep (x ∷ xs) g → Dep xs (λ v → g (upd v x c))
dep-upd x c xs g h v w hvw = h _ _ (trans (upd-at v x c) (sym (upd-at w x c)) , agree-upd x c xs v w hvw)

dep-self : (x : ℕ) (xs : List ℕ) (g : (ℕ → V) → Bool) → Dep (x ∷ xs) g → (v : ℕ → V) → g (upd v x (v x)) ≡ g v
dep-self x xs g h v = h _ _ (upd-at v x (v x) , agree-upd-self x v xs)

-- The DNF denotes g.
dnf-spec : (xs : List ℕ) (g : (ℕ → V) → Bool) → Dep xs g → (v : ℕ → V) → evalF v (dnf xs g) ≡ toV (g v)
dnf-spec [] g h v = trans (evalF-constF v (g (λ _ → Z))) (cong toV (h (λ _ → Z) v tt))
dnf-spec (x ∷ xs) g h v =
  trans (cong₂ zor (cong₂ zor (cong (zand (zand (v x) (v x))) eT) (cong (zand (zand (znot (v x)) (znot (v x)))) eF)) (cong (zand (znot (zxnor (v x) (v x)))) eZ))
    (trans (select (v x) (g (upd v x T)) (g (upd v x F)) (g (upd v x Z))) fin)
  where
  eT = dnf-spec xs (λ w → g (upd w x T)) (dep-upd x T xs g h) v
  eF = dnf-spec xs (λ w → g (upd w x F)) (dep-upd x F xs g h) v
  eZ = dnf-spec xs (λ w → g (upd w x Z)) (dep-upd x Z xs g h) v
  hs = dep-self x xs g h v
  fin : pick3 (v x) (g (upd v x T)) (g (upd v x F)) (g (upd v x Z)) ≡ toV (g v)
  fin with v x in e
  ... | T = cong toV (trans (cong (λ c → g (upd v x c)) (sym e)) hs)
  ... | F = cong toV (trans (cong (λ c → g (upd v x c)) (sym e)) hs)
  ... | Z = cong toV (trans (cong (λ c → g (upd v x c)) (sym e)) hs)

-- ZTL IS EXPRESSIVELY COMPLETE: every two-valued function of finitely many atoms is a formula.
ztl-expressively-complete : (xs : List ℕ) (g : (ℕ → V) → Bool) → Dep xs g → Σ Fm (λ φ → (v : ℕ → V) → evalF v φ ≡ toV (g v))
ztl-expressively-complete xs g h = dnf xs g , dnf-spec xs g h

------------------------------------------------------------------------
-- Interpolation

memB : ℕ → List ℕ → Bool
memB n [] = false
memB n (y ∷ ys) = eqb n y || memB n ys

atomsL : Fm → List ℕ
atomsL (atom n) = n ∷ []
atomsL top = []
atomsL bot = []
atomsL (neg φ) = atomsL φ
atomsL (conj φ ψ) = atomsL φ ++ atomsL ψ
atomsL (disj φ ψ) = atomsL φ ++ atomsL ψ
atomsL (imp φ ψ) = atomsL φ ++ atomsL ψ
atomsL (xor φ ψ) = atomsL φ ++ atomsL ψ
atomsL (xnor φ ψ) = atomsL φ ++ atomsL ψ

filterB : (ℕ → Bool) → List ℕ → List ℕ
filterB p [] = []
filterB p (y ∷ ys) = if p y then y ∷ filterB p ys else filterB p ys

or-left' : (a b : Bool) → a ≡ true → (a || b) ≡ true
or-left' true b _ = refl
or-left' false b ()

or-right' : (a b : Bool) → b ≡ true → (a || b) ≡ true
or-right' true b _ = refl
or-right' false b h = h

eqb-sym : (m n : ℕ) → eqb m n ≡ eqb n m
eqb-sym zero zero = refl
eqb-sym zero (suc n) = refl
eqb-sym (suc m) zero = refl
eqb-sym (suc m) (suc n) = eqb-sym m n

memB-append : (n : ℕ) (l m : List ℕ) → (memB n l ≡ true) ⊎ (memB n m ≡ true) → memB n (l ++ m) ≡ true
memB-append n [] m (inl ())
memB-append n [] m (inr h) = h
memB-append n (y ∷ ys) m (inl h) with eqb n y
... | true = refl
... | false = memB-append n ys m (inl h)
memB-append n (y ∷ ys) m (inr h) = or-right' (eqb n y) _ (memB-append n ys m (inr h))

memB-split : (n : ℕ) (l m : List ℕ) → memB n (l ++ m) ≡ true → (memB n l ≡ true) ⊎ (memB n m ≡ true)
memB-split n [] m h = inr h
memB-split n (y ∷ ys) m h with eqb n y
... | true = inl refl
... | false = memB-split n ys m h

occBin : (n : ℕ) (φ ψ : Fm) → (occurs n φ || occurs n ψ) ≡ true → (occurs n φ ≡ true) ⊎ (occurs n ψ ≡ true)
occBin n φ ψ h with occurs n φ
... | true = inl refl
... | false = inr h

occurs-memB : (n : ℕ) (φ : Fm) → occurs n φ ≡ true → memB n (atomsL φ) ≡ true
occurs-memB n (atom m) h rewrite eqb-sym n m | h = refl
occurs-memB n top ()
occurs-memB n bot ()
occurs-memB n (neg φ) h = occurs-memB n φ h
occurs-memB n (conj φ ψ) h = memB-append n (atomsL φ) (atomsL ψ) (map⊎ (occurs-memB n φ) (occurs-memB n ψ) (occBin n φ ψ h))
  where
  map⊎ : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
  map⊎ f g (inl a) = inl (f a)
  map⊎ f g (inr b) = inr (g b)
occurs-memB n (disj φ ψ) h = memB-append n (atomsL φ) (atomsL ψ) (map⊎ (occurs-memB n φ) (occurs-memB n ψ) (occBin n φ ψ h))
  where
  map⊎ : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
  map⊎ f g (inl a) = inl (f a)
  map⊎ f g (inr b) = inr (g b)
occurs-memB n (imp φ ψ) h = memB-append n (atomsL φ) (atomsL ψ) (map⊎ (occurs-memB n φ) (occurs-memB n ψ) (occBin n φ ψ h))
  where
  map⊎ : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
  map⊎ f g (inl a) = inl (f a)
  map⊎ f g (inr b) = inr (g b)
occurs-memB n (xor φ ψ) h = memB-append n (atomsL φ) (atomsL ψ) (map⊎ (occurs-memB n φ) (occurs-memB n ψ) (occBin n φ ψ h))
  where
  map⊎ : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
  map⊎ f g (inl a) = inl (f a)
  map⊎ f g (inr b) = inr (g b)
occurs-memB n (xnor φ ψ) h = memB-append n (atomsL φ) (atomsL ψ) (map⊎ (occurs-memB n φ) (occurs-memB n ψ) (occBin n φ ψ h))
  where
  map⊎ : {A B C D : Set} → (A → C) → (B → D) → A ⊎ B → C ⊎ D
  map⊎ f g (inl a) = inl (f a)
  map⊎ f g (inr b) = inr (g b)

binOcc : (n : ℕ) (φ ψ : Fm) → (memB n (atomsL φ) ≡ true → occurs n φ ≡ true) → (memB n (atomsL ψ) ≡ true → occurs n ψ ≡ true) →
  memB n (atomsL φ ++ atomsL ψ) ≡ true → (occurs n φ || occurs n ψ) ≡ true
binOcc n φ ψ i1 i2 h with memB-split n (atomsL φ) (atomsL ψ) h
... | inl h' = or-left' _ _ (i1 h')
... | inr h' = or-right' (occurs n φ) _ (i2 h')

atomsL-occurs : (n : ℕ) (φ : Fm) → memB n (atomsL φ) ≡ true → occurs n φ ≡ true
atomsL-occurs n (atom m) h with eqb n m in e
... | true rewrite eqb-sym m n = e
... | false = ⊥-elim (ft h)
  where
  ft : ¬ (false ≡ true)
  ft ()
atomsL-occurs n top ()
atomsL-occurs n bot ()
atomsL-occurs n (neg φ) h = atomsL-occurs n φ h
atomsL-occurs n (conj φ ψ) h = binOcc n φ ψ (atomsL-occurs n φ) (atomsL-occurs n ψ) h
atomsL-occurs n (disj φ ψ) h = binOcc n φ ψ (atomsL-occurs n φ) (atomsL-occurs n ψ) h
atomsL-occurs n (imp φ ψ) h = binOcc n φ ψ (atomsL-occurs n φ) (atomsL-occurs n ψ) h
atomsL-occurs n (xor φ ψ) h = binOcc n φ ψ (atomsL-occurs n φ) (atomsL-occurs n ψ) h
atomsL-occurs n (xnor φ ψ) h = binOcc n φ ψ (atomsL-occurs n φ) (atomsL-occurs n ψ) h

filter-sub : (n : ℕ) (p : ℕ → Bool) (l : List ℕ) → memB n (filterB p l) ≡ true → memB n l ≡ true
filter-sub n p [] h = h
filter-sub n p (y ∷ ys) h with p y
... | false = or-right' (eqb n y) _ (filter-sub n p ys h)
... | true with eqb n y
...   | true = refl
...   | false = filter-sub n p ys h

memB-filter : (n : ℕ) (p : ℕ → Bool) (l : List ℕ) → memB n l ≡ true → p n ≡ true → memB n (filterB p l) ≡ true
memB-filter n p [] () _
memB-filter n p (y ∷ ys) h hp with eqb n y in e
... | true rewrite eqb-true n y e | hp = or-left' (eqb y y) _ (eqb-refl y)
... | false with p y
...   | true rewrite e = memB-filter n p ys h hp
...   | false = memB-filter n p ys h hp

filter-sound : (n : ℕ) (p : ℕ → Bool) (l : List ℕ) → memB n (filterB p l) ≡ true → p n ≡ true
filter-sound n p [] ()
filter-sound n p (y ∷ ys) h with p y in hy
... | false = filter-sound n p ys h
... | true with eqb n y in e
...   | true rewrite eqb-true n y e = hy
...   | false = filter-sound n p ys h

agree-mem : (n : ℕ) (zs : List ℕ) (v w : ℕ → V) → agree zs v w → memB n zs ≡ true → v n ≡ w n
agree-mem n [] v w _ ()
agree-mem n (z ∷ zs) v w (hz , hzs) h with eqb n z in e
... | true rewrite eqb-true n z e = hz
... | false = agree-mem n zs v w hzs h

-- ∃ over the atoms ys, by enumeration of their three values.
exE : List ℕ → (ℕ → V) → ((ℕ → V) → Bool) → Bool
exE [] v P = P v
exE (y ∷ ys) v P = exE ys (upd v y T) P || exE ys (upd v y F) P || exE ys (upd v y Z) P

or3 : (a b c : Bool) → (a || b || c) ≡ true → (a ≡ true) ⊎ ((b ≡ true) ⊎ (c ≡ true))
or3 true b c _ = inl refl
or3 false true c _ = inr (inl refl)
or3 false false c h = inr (inr h)

exE-out : (P : (ℕ → V) → Bool) (ys : List ℕ) (v : ℕ → V) → exE ys v P ≡ true →
  Σ (ℕ → V) (λ w → (P w ≡ true) × ((n : ℕ) → memB n ys ≡ false → w n ≡ v n))
exE-out P [] v h = v , h , (λ _ _ → refl)
exE-out P (y ∷ ys) v h with or3 (exE ys (upd v y T) P) (exE ys (upd v y F) P) (exE ys (upd v y Z) P) h
... | inl h' = pick T h'
  where
  pick : (c : V) → exE ys (upd v y c) P ≡ true → Σ (ℕ → V) (λ w → (P w ≡ true) × ((n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n))
  pick c hc with exE-out P ys (upd v y c) hc
  ... | w , hw , hag = w , hw , k
    where
    k : (n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n
    k n hn with eqb n y in e
    k n () | true
    ... | false = trans (hag n hn) (cong (λ b → if b then c else v n) e)
... | inr (inl h') = pick F h'
  where
  pick : (c : V) → exE ys (upd v y c) P ≡ true → Σ (ℕ → V) (λ w → (P w ≡ true) × ((n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n))
  pick c hc with exE-out P ys (upd v y c) hc
  ... | w , hw , hag = w , hw , k
    where
    k : (n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n
    k n hn with eqb n y in e
    k n () | true
    ... | false = trans (hag n hn) (cong (λ b → if b then c else v n) e)
... | inr (inr h') = pick Z h'
  where
  pick : (c : V) → exE ys (upd v y c) P ≡ true → Σ (ℕ → V) (λ w → (P w ≡ true) × ((n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n))
  pick c hc with exE-out P ys (upd v y c) hc
  ... | w , hw , hag = w , hw , k
    where
    k : (n : ℕ) → memB n (y ∷ ys) ≡ false → w n ≡ v n
    k n hn with eqb n y in e
    k n () | true
    ... | false = trans (hag n hn) (cong (λ b → if b then c else v n) e)

exE-in : (P : (ℕ → V) → Bool) → ((v w : ℕ → V) → ((n : ℕ) → v n ≡ w n) → P v ≡ P w) →
  (ys : List ℕ) (v : ℕ → V) → P v ≡ true → exE ys v P ≡ true
exE-in P hP [] v h = h
exE-in P hP (y ∷ ys) v h = fin (v y) refl
  where
  self : (n : ℕ) → upd v y (v y) n ≡ v n
  self n with eqb n y in e
  ... | true = cong v (sym (eqb-true n y e))
  ... | false = refl
  ih : exE ys (upd v y (v y)) P ≡ true
  ih = exE-in P hP ys (upd v y (v y)) (trans (hP (upd v y (v y)) v self) h)
  fin : (c : V) → v y ≡ c → (exE ys (upd v y T) P || exE ys (upd v y F) P || exE ys (upd v y Z) P) ≡ true
  fin T e = or-left' _ _ (subst' e ih)
    where
    subst' : v y ≡ T → exE ys (upd v y (v y)) P ≡ true → exE ys (upd v y T) P ≡ true
    subst' e x rewrite e = x
  fin F e = or-right' (exE ys (upd v y T) P) _ (or-left' _ _ (subst' e ih))
    where
    subst' : v y ≡ F → exE ys (upd v y (v y)) P ≡ true → exE ys (upd v y F) P ≡ true
    subst' e x rewrite e = x
  fin Z e = or-right' (exE ys (upd v y T) P) _ (or-right' (exE ys (upd v y F) P) _ (subst' e ih))
    where
    subst' : v y ≡ Z → exE ys (upd v y (v y)) P ≡ true → exE ys (upd v y Z) P ≡ true
    subst' e x rewrite e = x

exE-dep : (P : (ℕ → V) → Bool) (S : ℕ → Bool) → ((v w : ℕ → V) → ((n : ℕ) → S n ≡ true → v n ≡ w n) → P v ≡ P w) →
  (ys : List ℕ) (v w : ℕ → V) → ((n : ℕ) → S n ≡ true → memB n ys ≡ false → v n ≡ w n) → exE ys v P ≡ exE ys w P
exE-dep P S hP [] v w h = hP v w (λ n hn → h n hn refl)
exE-dep P S hP (y ∷ ys) v w h = cong₂ _||_ (stp T) (cong₂ _||_ (stp F) (stp Z))
  where
  stp : (c : V) → exE ys (upd v y c) P ≡ exE ys (upd w y c) P
  stp c = exE-dep P S hP ys (upd v y c) (upd w y c) k
    where
    k : (n : ℕ) → S n ≡ true → memB n ys ≡ false → upd v y c n ≡ upd w y c n
    k n hn hm with eqb n y in e
    ... | true = refl
    ... | false = h n hn (trans (cong (λ b → b || memB n ys) e) hm)

-- The atoms of the DNF are among zs.
dnf-atoms : (n : ℕ) (zs : List ℕ) (g : (ℕ → V) → Bool) → occurs n (dnf zs g) ≡ true → memB n zs ≡ true
dnf-atoms n [] g h with g (λ _ → Z)
dnf-atoms n [] g () | true
dnf-atoms n [] g () | false
dnf-atoms n (x ∷ xs) g h with eqb x n in ha
... | true rewrite eqb-sym n x | ha = refl
... | false with occurs n (dnf xs (λ v → g (upd v x T))) in h1
...   | true = or-right' (eqb n x) _ (dnf-atoms n xs (λ v → g (upd v x T)) h1)
...   | false with occurs n (dnf xs (λ v → g (upd v x F))) in h2
...     | true = or-right' (eqb n x) _ (dnf-atoms n xs (λ v → g (upd v x F)) h2)
...     | false with occurs n (dnf xs (λ v → g (upd v x Z))) in h3
...       | true = or-right' (eqb n x) _ (dnf-atoms n xs (λ v → g (upd v x Z)) h3)
...       | false = ⊥-elim (ft h)
  where
  ft : ¬ (false ≡ true)
  ft ()

isTB : V → Bool
isTB T = true
isTB F = false
isTB Z = false

isTB-true : (x : V) → isTB x ≡ true → x ≡ T
isTB-true T _ = refl
isTB-true F ()
isTB-true Z ()

isTB-of-T : (x : V) → x ≡ T → isTB x ≡ true
isTB-of-T .T refl = refl

toV-T : (b : Bool) → toV b ≡ T → b ≡ true
toV-T true _ = refl
toV-T false ()

-- CRAIG INTERPOLATION for ZTL's T-consequence: the interpolant uses only the shared atoms.
ztl-interpolation : (φ ψ : Fm) → ((v : ℕ → V) → evalF v φ ≡ T → evalF v ψ ≡ T) →
  Σ Fm (λ χ → ((n : ℕ) → occurs n χ ≡ true → (occurs n φ ≡ true) × (occurs n ψ ≡ true)) ×
              ((v : ℕ → V) → evalF v φ ≡ T → evalF v χ ≡ T) × ((v : ℕ → V) → evalF v χ ≡ T → evalF v ψ ≡ T))
ztl-interpolation φ ψ hent = dnf zs g , shared , left , right
  where
  ys zs : List ℕ
  ys = filterB (λ n → not (occurs n ψ)) (atomsL φ)
  zs = filterB (λ n → occurs n ψ) (atomsL φ)
  P : (ℕ → V) → Bool
  P w = isTB (evalF w φ)
  g : (ℕ → V) → Bool
  g v = exE ys v P
  hPdep : (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → P v ≡ P w
  hPdep v w h = cong isTB (evalF-congr-occ v w φ h)
  hdep : Dep zs g
  hdep v w hvw = exE-dep P (λ n → occurs n φ) hPdep ys v w k
    where
    k : (n : ℕ) → occurs n φ ≡ true → memB n ys ≡ false → v n ≡ w n
    k n hn hm with occurs n ψ in hq
    ... | true = agree-mem n zs v w hvw (memB-filter n (λ m → occurs m ψ) (atomsL φ) (occurs-memB n φ hn) hq)
    ... | false = ⊥-elim (ft (trans (sym hm) (memB-filter n (λ m → not (occurs m ψ)) (atomsL φ) (occurs-memB n φ hn) (cong not hq))))
      where
      ft : ¬ (false ≡ true)
      ft ()
  shared : (n : ℕ) → occurs n (dnf zs g) ≡ true → (occurs n φ ≡ true) × (occurs n ψ ≡ true)
  shared n hn = atomsL-occurs n φ (filter-sub n (λ m → occurs m ψ) (atomsL φ) hz) , filter-sound n (λ m → occurs m ψ) (atomsL φ) hz
    where
    hz = dnf-atoms n zs g hn
  left : (v : ℕ → V) → evalF v φ ≡ T → evalF v (dnf zs g) ≡ T
  left v hv = trans (dnf-spec zs g hdep v) (cong toV (exE-in P (λ v w h → cong isTB (evalF-congr-occ v w φ (λ n _ → h n))) ys v (isTB-of-T _ hv)))
  right : (v : ℕ → V) → evalF v (dnf zs g) ≡ T → evalF v ψ ≡ T
  right v hv with exE-out P ys v (toV-T _ (trans (sym (dnf-spec zs g hdep v)) hv))
  ... | w , hw , hoff = trans (evalF-congr-occ v w ψ (λ n hn → sym (hoff n (hm n hn)))) (hent w (isTB-true _ hw))
    where
    hm : (n : ℕ) → occurs n ψ ≡ true → memB n ys ≡ false
    hm n hn with memB n ys in hmy
    ... | false = refl
    ... | true = ⊥-elim (ft (trans (sym (cong not hn)) (filter-sound n (λ m → not (occurs m ψ)) (atomsL φ) hmy)))
      where
      ft : ¬ (false ≡ true)
      ft ()
