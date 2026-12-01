-- Q.Search — the first hit of a fixed enumeration, independent of the search bound. Twin of the QSearch part of
-- research/qz/QOF.lean (Logik2, 2026-11-28). Items (d, k, s); the enumeration runs over growing squares d ≤ L, k ≤ L.
-- If two predicates agree pointwise and each has a hit, their first hits are THE SAME item (first-hit-unique).
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Search where

open import Prelude.Base
open import Prelude.Nat

Item : Set
Item = ℕ × (ℕ × Bool)

tryK : (Item → Bool) → ℕ → ℕ → Maybe Item
tryK p d k = if p (d , k , true) then just (d , k , true) else (if p (d , k , false) then just (d , k , false) else nothing)

orElse : Maybe Item → Maybe Item → Maybe Item
orElse (just r) _ = just r
orElse nothing m = m

scanK : (Item → Bool) → ℕ → ℕ → Maybe Item
scanK p d zero = tryK p d zero
scanK p d (suc K) = orElse (scanK p d K) (tryK p d (suc K))

scanD : (Item → Bool) → ℕ → ℕ → Maybe Item
scanD p K zero = scanK p zero K
scanD p K (suc D) = orElse (scanD p K D) (scanK p (suc D) K)

search : (Item → Bool) → ℕ → Maybe Item
search p zero = scanD p zero zero
search p (suc L) = orElse (search p L) (scanD p (suc L) (suc L))

just-injI : {a b : Item} → just a ≡ just b → a ≡ b
just-injI refl = refl

-- ── soundness ──
tryK-sound : (p : Item → Bool) (d k : ℕ) {r : Item} → tryK p d k ≡ just r → p r ≡ true
tryK-sound p d k {r} h with p (d , k , true) in e1
... | true = subst (λ t → p t ≡ true) (just-injI h) e1
... | false with p (d , k , false) in e2
...   | true = subst (λ t → p t ≡ true) (just-injI h) e2
...   | false = ⊥-elim (nj h)
  where
  nj : nothing ≡ just r → ⊥
  nj ()

orElse-sound : (P : Item → Set) (m n : Maybe Item) → ((r : Item) → m ≡ just r → P r) → ((r : Item) → n ≡ just r → P r) →
  (r : Item) → orElse m n ≡ just r → P r
orElse-sound P (just x) n hm hn r h = hm r h
orElse-sound P nothing n hm hn r h = hn r h

scanK-sound : (p : Item → Bool) (d K : ℕ) (r : Item) → scanK p d K ≡ just r → p r ≡ true
scanK-sound p d zero r h = tryK-sound p d zero h
scanK-sound p d (suc K) r h = orElse-sound (λ r → p r ≡ true) (scanK p d K) (tryK p d (suc K)) (scanK-sound p d K) (λ r' h' → tryK-sound p d (suc K) h') r h

scanD-sound : (p : Item → Bool) (K D : ℕ) (r : Item) → scanD p K D ≡ just r → p r ≡ true
scanD-sound p K zero r h = scanK-sound p zero K r h
scanD-sound p K (suc D) r h = orElse-sound (λ r → p r ≡ true) (scanD p K D) (scanK p (suc D) K) (scanD-sound p K D) (scanK-sound p (suc D) K) r h

search-sound : (p : Item → Bool) (L : ℕ) (r : Item) → search p L ≡ just r → p r ≡ true
search-sound p zero r h = scanD-sound p zero zero r h
search-sound p (suc L) r h = orElse-sound (λ r → p r ≡ true) (search p L) (scanD p (suc L) (suc L)) (search-sound p L) (scanD-sound p (suc L) (suc L)) r h

-- ── completeness ──
IsJust : Maybe Item → Set
IsJust m = Σ Item (λ r → m ≡ just r)

orElse-l : (m n : Maybe Item) → IsJust m → IsJust (orElse m n)
orElse-l (just x) n _ = x , refl
orElse-l nothing n (r , ())

orElse-r : (m n : Maybe Item) → IsJust n → IsJust (orElse m n)
orElse-r (just x) n _ = x , refl
orElse-r nothing n h = h

tryK-some : (p : Item → Bool) (d k : ℕ) (s : Bool) → p (d , k , s) ≡ true → IsJust (tryK p d k)
tryK-some p d k true h rewrite h = (d , k , true) , refl
tryK-some p d k false h with p (d , k , true)
... | true = (d , k , true) , refl
... | false rewrite h = (d , k , false) , refl

le-cases : {k K : ℕ} → k ≤ suc K → (k ≤ K) ⊎ (k ≡ suc K)
le-cases {zero} {K} z≤n = inl z≤n
le-cases {suc k} {zero} (s≤s z≤n) = inr refl
le-cases {suc k} {suc K} (s≤s h) with le-cases {k} {K} h
... | inl h' = inl (s≤s h')
... | inr e = inr (cong suc e)

le-zero : {k : ℕ} → k ≤ zero → k ≡ zero
le-zero z≤n = refl

scanK-some : (p : Item → Bool) (d k : ℕ) (s : Bool) → p (d , k , s) ≡ true → (K : ℕ) → k ≤ K → IsJust (scanK p d K)
scanK-some p d k s h zero hk = tryK-some p d zero s (subst (λ t → p (d , t , s) ≡ true) (le-zero hk) h)
scanK-some p d k s h (suc K) hk with le-cases hk
... | inl h' = orElse-l (scanK p d K) (tryK p d (suc K)) (scanK-some p d k s h K h')
... | inr e = orElse-r (scanK p d K) (tryK p d (suc K)) (tryK-some p d (suc K) s (subst (λ t → p (d , t , s) ≡ true) e h))

scanD-some : (p : Item → Bool) (d k K : ℕ) (s : Bool) → p (d , k , s) ≡ true → k ≤ K → (D : ℕ) → d ≤ D → IsJust (scanD p K D)
scanD-some p d k K s h hk zero hd = scanK-some p zero k s (subst (λ t → p (t , k , s) ≡ true) (le-zero hd) h) K hk
scanD-some p d k K s h hk (suc D) hd with le-cases hd
... | inl h' = orElse-l (scanD p K D) (scanK p (suc D) K) (scanD-some p d k K s h hk D h')
... | inr e = orElse-r (scanD p K D) (scanK p (suc D) K) (scanK-some p (suc D) k s (subst (λ t → p (t , k , s) ≡ true) e h) K hk)

search-some : (p : Item → Bool) (d k : ℕ) (s : Bool) → p (d , k , s) ≡ true → (L : ℕ) → d ≤ L → k ≤ L → IsJust (search p L)
search-some p d k s h zero hd hk = scanD-some p d k zero s h hk zero hd
search-some p d k s h (suc L) hd hk = orElse-r (search p L) (scanD p (suc L) (suc L)) (scanD-some p d k (suc L) s h hk (suc L) hd)

-- ── monotone in the bound, congruent in the predicate ──
search-succ : (p : Item → Bool) (L : ℕ) {r : Item} → search p L ≡ just r → search p (suc L) ≡ just r
search-succ p L h rewrite h = refl

search-plus : (p : Item → Bool) (L m : ℕ) {r : Item} → search p L ≡ just r → search p (m + L) ≡ just r
search-plus p L zero h = h
search-plus p L (suc m) h = search-succ p (m + L) (search-plus p L m h)

tryK-congr : (p q : Item → Bool) → ((i : Item) → p i ≡ q i) → (d k : ℕ) → tryK p d k ≡ tryK q d k
tryK-congr p q h d k rewrite h (d , k , true) | h (d , k , false) = refl

scanK-congr : (p q : Item → Bool) → ((i : Item) → p i ≡ q i) → (d K : ℕ) → scanK p d K ≡ scanK q d K
scanK-congr p q h d zero = tryK-congr p q h d zero
scanK-congr p q h d (suc K) = cong₂ orElse (scanK-congr p q h d K) (tryK-congr p q h d (suc K))

scanD-congr : (p q : Item → Bool) → ((i : Item) → p i ≡ q i) → (K D : ℕ) → scanD p K D ≡ scanD q K D
scanD-congr p q h K zero = scanK-congr p q h zero K
scanD-congr p q h K (suc D) = cong₂ orElse (scanD-congr p q h K D) (scanK-congr p q h (suc D) K)

search-congr : (p q : Item → Bool) → ((i : Item) → p i ≡ q i) → (L : ℕ) → search p L ≡ search q L
search-congr p q h zero = scanD-congr p q h zero zero
search-congr p q h (suc L) = cong₂ orElse (search-congr p q h L) (scanD-congr p q h (suc L) (suc L))

-- THE FIRST HIT IS CANONICAL: agreeing predicates, any bounds that reach a hit — the same item
first-hit-unique : (p q : Item → Bool) → ((i : Item) → p i ≡ q i) → (L1 L2 : ℕ) {r1 r2 : Item} →
  search p L1 ≡ just r1 → search q L2 ≡ just r2 → r1 ≡ r2
first-hit-unique p q h L1 L2 {r1} {r2} h1 h2 = just-injI (trans (sym a) b)
  where
  a : search q (L2 + L1) ≡ just r1
  a = trans (sym (search-congr p q h (L2 + L1))) (search-plus p L1 L2 h1)
  b : search q (L2 + L1) ≡ just r2
  b = subst (λ t → search q t ≡ just r2) (+-comm L1 L2) (search-plus q L2 L1 h2)
