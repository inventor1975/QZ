-- ZTL.ZPlan — the cheapest plan of checks that settles a claim whatever the checks show. Twin of ../ZTL/lean/ZPlan.lean
-- (Logik1, 2026-11-27). A PLAN checks a dirty ground and goes on by its answer; it is VALID when every branch ends
-- settled (earnedR / refutedR of ZRead) and only dirty grounds are checked; its WORST cost is the dearest branch.
--   opt-le        no valid plan is cheaper in the worst case than `opt` says (any fuel)
--   opt-attained  with fuel for every dirty ground, some valid plan costs no more than `opt`
--   optimal       hence a valid plan whose worst cost is `opt` and is least among ALL valid plans
-- Example: (a ∧ b) ∨ (¬a ∧ c) — "check a, then b or c" costs 2; no SET of two grounds settles it; opt says 2.
-- Not claimed: "cheapest on average" (needs the chances of the answers — the dirty parameter).
-- --safe --without-K, no postulates. Written with AI.
module ZTL.ZPlan where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import Prelude.Decide using (_≤?_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead

-- ── small facts on ℕ ──

≤-total : (a b : ℕ) → ¬ (a ≤ b) → b ≤ a
≤-total zero b h = ⊥-elim (h z≤n)
≤-total (suc a) zero h = z≤n
≤-total (suc a) (suc b) h = s≤s (≤-total a b (λ p → h (s≤s p)))

+-mono-r : (c : ℕ) {a b : ℕ} → a ≤ b → c + a ≤ c + b
+-mono-r zero h = h
+-mono-r (suc c) h = s≤s (+-mono-r c h)

≤-antisym : {a b : ℕ} → a ≤ b → b ≤ a → a ≡ b
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s p) (s≤s q) = cong suc (≤-antisym p q)

≤-unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
≤-unsuc (s≤s p) = p

∈-nil : {n : ℕ} → n ∈ [] → ⊥
∈-nil ()

-- ── a ground cleaned by a check ──

pickV : {P : Set} → Dec P → V → V → V
pickV (yes _) a b = a
pickV (no _) a b = b

upd : (ℕ → V) → ℕ → V → ℕ → V
upd v n x m = pickV (m ≟ℕ n) x (v m)

upd-at : (v : ℕ → V) (n : ℕ) (x : V) {m : ℕ} → m ≡ n → upd v n x m ≡ x
upd-at v n x {m} e = go (m ≟ℕ n)
  where
  go : (d : Dec (m ≡ n)) → pickV d x (v m) ≡ x
  go (yes _) = refl
  go (no ne) = ⊥-elim (ne e)

upd-other : (v : ℕ → V) (n : ℕ) (x : V) {m : ℕ} → ¬ (m ≡ n) → upd v n x m ≡ v m
upd-other v n x {m} ne = go (m ≟ℕ n)
  where
  go : (d : Dec (m ≡ n)) → pickV d x (v m) ≡ v m
  go (yes e) = ⊥-elim (ne e)
  go (no _) = refl

-- settled in the kernel's sense: EARNED or REFUTED by the dirty reading
decided : Fm → (ℕ → V) → Bool
decided φ v = not (snd (rd v φ)) || not (fst (rd v φ))

or-not : (a b : Bool) → (not b || not a) ≡ true → (b ≡ false) ⊎ (a ≡ false)
or-not a false h = inl refl
or-not false true h = inr refl
or-not true true ()

decided-means : {φ : Fm} {v : ℕ → V} → decided φ v ≡ true → earnedR v φ ⊎ refutedR v φ
decided-means {φ} {v} h = or-not (fst (rd v φ)) (snd (rd v φ)) h

-- ── plans ──

data Plan : Set where
  done : Plan
  ask : ℕ → Plan → Plan → Plan

Valid : Fm → Plan → (ℕ → V) → Set
Valid φ done v = decided φ v ≡ true
Valid φ (ask n y nn) v = (v n ≡ Z) × (Valid φ y (upd v n T) × Valid φ nn (upd v n F))

pickN : {P : Set} → Dec P → ℕ → ℕ → ℕ
pickN (yes _) a b = a
pickN (no _) a b = b

-- the larger of two
mx : ℕ → ℕ → ℕ
mx a b = pickN (a ≤? b) b a

le-mx-l : (a b : ℕ) → a ≤ mx a b
le-mx-l a b = go (a ≤? b)
  where
  go : (d : Dec (a ≤ b)) → a ≤ pickN d b a
  go (yes h) = h
  go (no h) = ≤-refl

le-mx-r : (a b : ℕ) → b ≤ mx a b
le-mx-r a b = go (a ≤? b)
  where
  go : (d : Dec (a ≤ b)) → b ≤ pickN d b a
  go (yes h) = ≤-refl
  go (no h) = ≤-total a b h

mx-le : {a b c : ℕ} → a ≤ c → b ≤ c → mx a b ≤ c
mx-le {a} {b} {c} ha hb = go (a ≤? b)
  where
  go : (d : Dec (a ≤ b)) → pickN d b a ≤ c
  go (yes _) = hb
  go (no _) = ha

mx-mono : {a b c d : ℕ} → a ≤ c → b ≤ d → mx a b ≤ mx c d
mx-mono {a} {b} {c} {d} h1 h2 = mx-le (≤-trans h1 (le-mx-l c d)) (≤-trans h2 (le-mx-r c d))

-- the cost of a plan's dearest branch
worst : (ℕ → ℕ) → Plan → ℕ
worst cost done = 0
worst cost (ask n y nn) = cost n + mx (worst cost y) (worst cost nn)

-- ── lists of grounds ──

remStep : {P : Set} → Dec P → ℕ → List ℕ → List ℕ
remStep (yes _) k t = t
remStep (no _) k t = k ∷ t

rem : ℕ → List ℕ → List ℕ
rem n [] = []
rem n (k ∷ r) = remStep (k ≟ℕ n) k (rem n r)

in-rem : {n m : ℕ} → ¬ (m ≡ n) → {l : List ℕ} → m ∈ l → m ∈ rem n l
in-rem' : {n m k : ℕ} {r : List ℕ} → ¬ (m ≡ n) → (d : Dec (k ≡ n)) → m ∈ (k ∷ r) → m ∈ remStep d k (rem n r)
in-rem {n} ne {k ∷ r} h = in-rem' ne (k ≟ℕ n) h
in-rem' ne (yes e) here = ⊥-elim (ne e)
in-rem' ne (yes e) (there h) = in-rem ne h
in-rem' ne (no _) here = here
in-rem' ne (no _) (there h) = there (in-rem ne h)

rem-in : {n m : ℕ} {l : List ℕ} → m ∈ rem n l → (m ∈ l) × ¬ (m ≡ n)
rem-in' : {n m k : ℕ} {r : List ℕ} → (d : Dec (k ≡ n)) → m ∈ remStep d k (rem n r) → (m ∈ (k ∷ r)) × ¬ (m ≡ n)
rem-in {n} {m} {k ∷ r} h = rem-in' (k ≟ℕ n) h
rem-in' {n} {m} {k} {r} (yes e) h = there (fst (rem-in {n} {m} {r} h)) , snd (rem-in {n} {m} {r} h)
rem-in' (no ne) here = here , ne
rem-in' {n} {m} {k} {r} (no ne) (there h) = there (fst (rem-in {n} {m} {r} h)) , snd (rem-in {n} {m} {r} h)

rem-len-le : (n : ℕ) (l : List ℕ) → length (rem n l) ≤ length l
rem-len-le n [] = z≤n
rem-len-le n (k ∷ r) = go (k ≟ℕ n)
  where
  go : (d : Dec (k ≡ n)) → length (remStep d k (rem n r)) ≤ suc (length r)
  go (yes _) = ≤-trans (rem-len-le n r) ≤-suc
  go (no _) = s≤s (rem-len-le n r)

-- removing a ground that is in the list makes it shorter
rem-len-lt : {n : ℕ} {l : List ℕ} → n ∈ l → suc (length (rem n l)) ≤ length l
rem-len-lt' : {n k : ℕ} {r : List ℕ} → (d : Dec (k ≡ n)) → n ∈ (k ∷ r) → suc (length (remStep d k (rem n r))) ≤ suc (length r)
rem-len-lt {n} {k ∷ r} h = rem-len-lt' (k ≟ℕ n) h
rem-len-lt' {n} {k} {r} (yes _) h = s≤s (rem-len-le n r)
rem-len-lt' (no ne) here = ⊥-elim (ne refl)
rem-len-lt' (no ne) (there h) = s≤s (rem-len-lt h)

-- the least value of f over a list (0 for the empty list)
least : (ℕ → ℕ) → List ℕ → ℕ
least f [] = 0
least f (k ∷ []) = f k
least f (k ∷ j ∷ r) = pickN (f k ≤? least f (j ∷ r)) (f k) (least f (j ∷ r))

least-le : (f : ℕ → ℕ) {l : List ℕ} {n : ℕ} → n ∈ l → least f l ≤ f n
least-le f {k ∷ []} here = ≤-refl
least-le f {k ∷ []} (there ())
least-le f {k ∷ j ∷ r} {n} h = go (f k ≤? least f (j ∷ r)) h
  where
  go : (d : Dec (f k ≤ least f (j ∷ r))) → n ∈ (k ∷ j ∷ r) → pickN d (f k) (least f (j ∷ r)) ≤ f n
  go (yes hle) here = ≤-refl
  go (yes hle) (there h2) = ≤-trans hle (least-le f h2)
  go (no hle) here = ≤-total (f k) (least f (j ∷ r)) hle
  go (no hle) (there h2) = least-le f h2

least-attained : (f : ℕ → ℕ) (k : ℕ) (r : List ℕ) → Σ ℕ (λ n → (n ∈ (k ∷ r)) × (least f (k ∷ r) ≡ f n))
least-attained f k [] = k , here , refl
least-attained f k (j ∷ r) = go (f k ≤? least f (j ∷ r)) (least-attained f j r)
  where
  go : (d : Dec (f k ≤ least f (j ∷ r))) → Σ ℕ (λ n → (n ∈ (j ∷ r)) × (least f (j ∷ r) ≡ f n)) →
       Σ ℕ (λ n → (n ∈ (k ∷ j ∷ r)) × (pickN d (f k) (least f (j ∷ r)) ≡ f n))
  go (yes _) _ = k , here , refl
  go (no _) (n , hin , he) = n , there hin , he

-- ── with no dirty ground left the claim is settled ──

atom-def : (x : V) → ¬ (x ≡ Z) → snd (atomR x) ≡ not (fst (atomR x))
atom-def T _ = refl
atom-def F _ = refl
atom-def Z h = ⊥-elim (h refl)

Def : Pair → Set
Def p = snd p ≡ not (fst p)

module Lift (g : Bool → Bool → Bool) (ng : (a c : Bool) → Def (comb g (a , not a) (c , not c))) where
  lift : (p q : Pair) → Def p → Def q → Def (comb g p q)
  lift (a , .(not a)) (c , .(not c)) refl refl = ng a c

n-and : (a c : Bool) → Def (comb _&&_ (a , not a) (c , not c))
n-and true true = refl
n-and true false = refl
n-and false true = refl
n-and false false = refl
n-or : (a c : Bool) → Def (comb _||_ (a , not a) (c , not c))
n-or true true = refl
n-or true false = refl
n-or false true = refl
n-or false false = refl
n-imp : (a c : Bool) → Def (comb (λ x y → not x || y) (a , not a) (c , not c))
n-imp true true = refl
n-imp true false = refl
n-imp false true = refl
n-imp false false = refl
n-xor : (a c : Bool) → Def (comb _!=B_ (a , not a) (c , not c))
n-xor true true = refl
n-xor true false = refl
n-xor false true = refl
n-xor false false = refl
n-xnor : (a c : Bool) → Def (comb _==B_ (a , not a) (c , not c))
n-xnor true true = refl
n-xnor true false = refl
n-xnor false true = refl
n-xnor false false = refl

n-neg : (p : Pair) → Def p → Def (snd p , fst p)
n-neg (true , .false) refl = refl
n-neg (false , .true) refl = refl

-- with every ground clean, exactly one of "can be true", "can be false" holds
definite : (v : ℕ → V) → ((n : ℕ) → ¬ (v n ≡ Z)) → (φ : Fm) → Def (rd v φ)
definite v h (atom n) = atom-def (v n) (h n)
definite v h top = refl
definite v h bot = refl
definite v h (neg φ) = n-neg (rd v φ) (definite v h φ)
definite v h (conj φ ψ) = Lift.lift _&&_ n-and (rd v φ) (rd v ψ) (definite v h φ) (definite v h ψ)
definite v h (disj φ ψ) = Lift.lift _||_ n-or (rd v φ) (rd v ψ) (definite v h φ) (definite v h ψ)
definite v h (imp φ ψ) = Lift.lift (λ x y → not x || y) n-imp (rd v φ) (rd v ψ) (definite v h φ) (definite v h ψ)
definite v h (xor φ ψ) = Lift.lift _!=B_ n-xor (rd v φ) (rd v ψ) (definite v h φ) (definite v h ψ)
definite v h (xnor φ ψ) = Lift.lift _==B_ n-xnor (rd v φ) (rd v ψ) (definite v h φ) (definite v h ψ)

dec-of-def : (p : Pair) → Def p → (not (snd p) || not (fst p)) ≡ true
dec-of-def (true , .false) refl = refl
dec-of-def (false , .true) refl = refl

settled-when-clean : (φ : Fm) (v : ℕ → V) → ((n : ℕ) → ¬ (v n ≡ Z)) → decided φ v ≡ true
settled-when-clean φ v h = dec-of-def (rd v φ) (definite v h φ)

-- ── the recursion ──

module _ (cost : ℕ → ℕ) (φ : Fm) where

  step : (List ℕ → (ℕ → V) → ℕ) → List ℕ → (ℕ → V) → ℕ → ℕ
  step rec ds v n = cost n + mx (rec (rem n ds) (upd v n T)) (rec (rem n ds) (upd v n F))

  -- the least guaranteed cost of settling the claim, with `fuel` checks at most
  opt : ℕ → List ℕ → (ℕ → V) → ℕ
  opt zero ds v = 0
  opt (suc k) ds v = if decided φ v then 0 else least (step (opt k) ds v) ds

  dirty : (v : ℕ → V) (n : ℕ) (ds : List ℕ) → ((m : ℕ) → v m ≡ Z → m ∈ ds) →
    (x : V) → ¬ (x ≡ Z) → (m : ℕ) → upd v n x m ≡ Z → m ∈ rem n ds
  dirty v n ds hd x hx m hm = go (m ≟ℕ n)
    where
    go : Dec (m ≡ n) → m ∈ rem n ds
    go (yes e) = ⊥-elim (hx (trans (sym (upd-at v n x e)) hm))
    go (no ne) = in-rem ne (hd m (trans (sym (upd-other v n x ne)) hm))

  -- NO VALID PLAN IS CHEAPER in the worst case than `opt` says — with any fuel; ds lists every dirty ground
  opt-le : (p : Plan) (k : ℕ) (ds : List ℕ) (v : ℕ → V) → ((n : ℕ) → v n ≡ Z → n ∈ ds) → Valid φ p v →
    opt k ds v ≤ worst cost p
  opt-le done zero ds v hd hv = z≤n
  opt-le done (suc k) ds v hd hv with decided φ v
  opt-le done (suc k) ds v hd refl | .true = z≤n
  opt-le (ask n y nn) zero ds v hd hv = z≤n
  opt-le (ask n y nn) (suc k) ds v hd (hz , vy , vn) with decided φ v
  ... | true = z≤n
  ... | false = ≤-trans (least-le (step (opt k) ds v) (hd n hz))
                  (+-mono-r (cost n) (mx-mono (opt-le y k (rem n ds) (upd v n T) (dirty v n ds hd T (λ ())) vy)
                                              (opt-le nn k (rem n ds) (upd v n F) (dirty v n ds hd F (λ ())) vn)))

  -- WITH FUEL FOR EVERY DIRTY GROUND, some valid plan costs no more than `opt`; ds lists exactly the dirty grounds
  opt-attained : (k : ℕ) (ds : List ℕ) (v : ℕ → V) → length ds ≤ k → ((n : ℕ) → v n ≡ Z → n ∈ ds) →
    ((n : ℕ) → n ∈ ds → v n ≡ Z) → Σ Plan (λ p → Valid φ p v × (worst cost p ≤ opt k ds v))
  opt-attained zero [] v hl hd hz = done , settled-when-clean φ v (λ n e → ∈-nil (hd n e)) , z≤n
  opt-attained zero (a ∷ r) v () hd hz
  opt-attained (suc k) ds v hl hd hz with decided φ v in e
  ... | true = done , e , z≤n
  ... | false = go ds hl hd hz e
    where
    go : (ds : List ℕ) → length ds ≤ suc k → ((n : ℕ) → v n ≡ Z → n ∈ ds) → ((n : ℕ) → n ∈ ds → v n ≡ Z) →
      decided φ v ≡ false → Σ Plan (λ p → Valid φ p v × (worst cost p ≤ least (step (opt k) ds v) ds))
    go [] hl hd hz e' with trans (sym e') (settled-when-clean φ v (λ n e2 → ∈-nil (hd n e2)))
    ... | ()
    go (a ∷ r) hl hd hz e' = fin (least-attained (step (opt k) (a ∷ r) v) a r)
      where
      fin : Σ ℕ (λ n → (n ∈ (a ∷ r)) × (least (step (opt k) (a ∷ r) v) (a ∷ r) ≡ step (opt k) (a ∷ r) v n)) →
        Σ Plan (λ p → Valid φ p v × (worst cost p ≤ least (step (opt k) (a ∷ r) v) (a ∷ r)))
      fin (n , hin , he) = ask n (fst py) (fst pn) , (hz n hin , fst (snd py) , fst (snd pn)) ,
          subst (λ t → worst cost (ask n (fst py) (fst pn)) ≤ t) (sym he) (+-mono-r (cost n) (mx-mono (snd (snd py)) (snd (snd pn))))
        where
        len : length (rem n (a ∷ r)) ≤ k
        len = ≤-unsuc (≤-trans (rem-len-lt hin) hl)
        listed : (x : V) (m : ℕ) → m ∈ rem n (a ∷ r) → upd v n x m ≡ Z
        listed x m hm = trans (upd-other v n x (snd (rem-in {n} {m} {a ∷ r} hm))) (hz m (fst (rem-in {n} {m} {a ∷ r} hm)))
        py = opt-attained k (rem n (a ∷ r)) (upd v n T) len (dirty v n (a ∷ r) hd T (λ ())) (listed T)
        pn = opt-attained k (rem n (a ∷ r)) (upd v n F) len (dirty v n (a ∷ r) hd F (λ ())) (listed F)

  -- THE OPTIMUM: a valid plan whose worst cost is `opt`, and no valid plan has a smaller worst cost
  optimal : (k : ℕ) (ds : List ℕ) (v : ℕ → V) → length ds ≤ k → ((n : ℕ) → v n ≡ Z → n ∈ ds) →
    ((n : ℕ) → n ∈ ds → v n ≡ Z) →
    Σ Plan (λ p → Valid φ p v × ((worst cost p ≡ opt k ds v) × ((q : Plan) → Valid φ q v → worst cost p ≤ worst cost q)))
  optimal k ds v hl hd hz with opt-attained k ds v hl hd hz
  ... | p , vp , wp = p , vp , ≤-antisym wp (opt-le p k ds v hd vp) , (λ q vq → ≤-trans wp (opt-le q k ds v hd vq))

-- ── the example: a plan beats every set ──

-- (a ∧ b) ∨ (¬a ∧ c), the grounds a, b, c numbered 0, 1, 2
exF : Fm
exF = disj (conj (atom 0) (atom 1)) (conj (neg (atom 0)) (atom 2))

blank : ℕ → V
blank _ = Z

ucost : ℕ → ℕ
ucost _ = 1

-- "check a, then b or c": valid, and its dearest branch costs 2 — never all three grounds
ex-plan : Valid exF (ask 0 (ask 1 done done) (ask 2 done done)) blank × (worst ucost (ask 0 (ask 1 done done) (ask 2 done done)) ≡ 2)
ex-plan = (refl , (refl , refl , refl) , (refl , refl , refl)) , refl

-- the set way: with b and c known true and a dirty the claim is still open; checking all three costs 3
ex-set-needs-three : (decided exF (upd (upd blank 1 T) 2 T) ≡ false) × (worst ucost (ask 0 (ask 1 (ask 2 done done) done) done) ≡ 3)
ex-set-needs-three = refl , refl

-- and 2 is the optimum there: the recursion says 2
ex-opt : opt ucost exF 3 (0 ∷ 1 ∷ 2 ∷ []) blank ≡ 2
ex-opt = refl
