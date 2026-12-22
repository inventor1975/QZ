-- ZTL.ZQuota — when the word of a majority can be trusted on several sentences at once.
-- The doctrinal paradox and Condorcet's cycle are one shape: k sentences that cannot all hold, and every voter rejects
-- one of them. Each sentence keeps its majority; together they are nobody's opinion. For any number of voters:
-- (1) quota-witness — the rejections of the k sentences add up to LESS than the number of voters: some ONE voter holds
--     all k; quota-uniform — enough that each is rejected by at most r voters and k * r < n.
-- (2) quota-sharp — the exact line: k voters, each rejecting a different sentence. at-most-fails: with "at most" for
--     "less than" the statement is false. court, cycle: the two paradoxes are this profile at k = 3.
-- (3) logical-bell — sentences that cannot all hold in one world: accepted + n ≤ k * n (the logical Bell inequality of
--     Abramsky and Hardy; an electorate is a joint table and never passes it; a Bell pair does: calib/voting_qz.py).
-- (4) coalition — a rule on ballots that preserves "and", keeps all-yes and refuses all-no is "yes iff everyone in C
--     says yes", C non-empty. issue-by-issue: the same from three separate rules for p, q and "both" that never
--     contradict one another; that the rules coincide is derived.
-- Not new mathematics: List and Pettit 2002, Dietrich and List 2007, Abramsky and Hardy 2012.
-- Twin of ../ZTL/lean/ZQuota.lean.
module ZTL.ZQuota where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; z≤n; s≤s; subst; +-comm; ≤-refl; ≤-trans; ≤-suc; suc≰; ≤-split; ≤-+-r; ≤-+-l)
open import Prelude.NatRing using (+-mono; interchange)
open import Prelude.List using (_∈_; here; there)

------------------------------------------------------------------------
-- Votes

cost : Bool → ℕ
cost true = 0
cost false = 1

gain : Bool → ℕ
gain true = 1
gain false = 0

rejected : {W : Set} → (W → ℕ → Bool) → ℕ → List W → ℕ
rejected hold i [] = 0
rejected hold i (v ∷ vs) = cost (hold v i) + rejected hold i vs

accepted : {W : Set} → (W → ℕ → Bool) → ℕ → List W → ℕ
accepted hold i [] = 0
accepted hold i (v ∷ vs) = gain (hold v i) + accepted hold i vs

size : {W : Set} → List W → ℕ
size [] = 0
size (_ ∷ vs) = suc (size vs)

-- Sum over the sentences 0 .. k-1.
sum : (ℕ → ℕ) → ℕ → ℕ
sum f zero = 0
sum f (suc k) = sum f k + f k

swap4 : (a b c d : ℕ) → (a + b) + (c + d) ≡ (a + c) + (b + d)
swap4 = interchange

sum-add : (f g : ℕ → ℕ) (k : ℕ) → sum (λ i → f i + g i) k ≡ sum f k + sum g k
sum-add f g zero = refl
sum-add f g (suc k) = trans (cong (_+ (f k + g k)) (sum-add f g k)) (swap4 (sum f k) (sum g k) (f k) (g k))

which : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
which true = inl refl
which false = inr refl

last : (h : ℕ → Bool) (k : ℕ) → ((i : ℕ) → suc i ≤ k → h i ≡ true) → h k ≡ true → (i : ℕ) → suc i ≤ suc k → h i ≡ true
last h k p t i (s≤s le) with ≤-split le
... | inl refl = t
... | inr l = p i l

-- Either the voter holds all k sentences, or that voter alone adds at least one rejection.
holds-or-costs : (h : ℕ → Bool) (k : ℕ) → ((i : ℕ) → suc i ≤ k → h i ≡ true) ⊎ (1 ≤ sum (λ i → cost (h i)) k)
holds-or-costs h zero = inl (λ i ())
holds-or-costs h (suc k) with holds-or-costs h k | which (h k)
... | inr p | _ = inr (≤-trans p (≤-+-r _ _))
... | inl p | inl t = inl (last h k p t)
... | inl p | inr f = inr (subst (λ b → 1 ≤ sum (λ i → cost (h i)) k + cost b) (sym f) (≤-+-l (sum (λ i → cost (h i)) k) 1))

------------------------------------------------------------------------
-- The witness

≤-unsuc : {m n : ℕ} → suc m ≤ suc n → m ≤ n
≤-unsuc (s≤s p) = p

HoldsAll : {W : Set} → (W → ℕ → Bool) → ℕ → W → Set
HoldsAll hold k v = (i : ℕ) → suc i ≤ k → hold v i ≡ true

-- Fewer rejections than voters: one voter holds everything.
quota-witness : {W : Set} (hold : W → ℕ → Bool) (k : ℕ) (vs : List W) → suc (sum (λ i → rejected hold i vs) k) ≤ size vs
  → Σ W (λ v → (v ∈ vs) × HoldsAll hold k v)
quota-witness hold k [] ()
quota-witness hold k (v ∷ vs) h with holds-or-costs (hold v) k
... | inl p = v , here , p
... | inr p = fst rest , there (fst (snd rest)) , snd (snd rest)
  where
  own : ℕ
  own = sum (λ i → cost (hold v i)) k
  others : ℕ
  others = sum (λ i → rejected hold i vs) k
  joined : own + others ≤ size vs
  joined = ≤-unsuc (subst (λ z → suc z ≤ suc (size vs)) (sum-add (λ i → cost (hold v i)) (λ i → rejected hold i vs) k) h)
  rest : Σ _ (λ w → (w ∈ vs) × HoldsAll hold k w)
  rest = quota-witness hold k vs (≤-trans (+-mono p ≤-refl) joined)

sum-le : (f : ℕ → ℕ) (r k : ℕ) → ((i : ℕ) → suc i ≤ k → f i ≤ r) → sum f k ≤ k * r
sum-le f r zero h = z≤n
sum-le f r (suc k) h = subst (sum f k + f k ≤_) (+-comm (k * r) r)
  (+-mono (sum-le f r k (λ i hi → h i (≤-trans hi ≤-suc))) (h k ≤-refl))

-- The quota: each of k sentences rejected by at most r voters, k * r < n: one voter holds them all.
quota-uniform : {W : Set} (hold : W → ℕ → Bool) (k r : ℕ) (vs : List W) → ((i : ℕ) → suc i ≤ k → rejected hold i vs ≤ r)
  → suc (k * r) ≤ size vs → Σ W (λ v → (v ∈ vs) × HoldsAll hold k v)
quota-uniform hold k r vs hr hn = quota-witness hold k vs (≤-trans (s≤s (sum-le _ r k hr)) hn)

------------------------------------------------------------------------
-- The line is exact

same : ℕ → ℕ → Bool
same zero zero = true
same zero (suc _) = false
same (suc _) zero = false
same (suc a) (suc b) = same a b

same-refl : (a : ℕ) → same a a ≡ true
same-refl zero = refl
same-refl (suc a) = same-refl a

same-lt : {a b : ℕ} → suc a ≤ b → same a b ≡ false
same-lt {zero} {suc _} _ = refl
same-lt {suc a} {suc b} (s≤s p) = same-lt {a} {b} p

same-gt : {a b : ℕ} → suc b ≤ a → same a b ≡ false
same-gt {suc _} {zero} _ = refl
same-gt {suc a} {suc b} (s≤s p) = same-gt {a} {b} p

-- Voter v rejects sentence v and holds every other.
doubts : ℕ → ℕ → Bool
doubts v i = not (same v i)

upto : ℕ → List ℕ
upto zero = []
upto (suc k) = k ∷ upto k

size-upto : (k : ℕ) → size (upto k) ≡ k
size-upto zero = refl
size-upto (suc k) = cong suc (size-upto k)

mem-upto : {k v : ℕ} → v ∈ upto k → suc v ≤ k
mem-upto {suc k} here = ≤-refl
mem-upto {suc k} (there m) = ≤-trans (mem-upto m) ≤-suc

rejected-above : (k i : ℕ) → k ≤ i → rejected doubts i (upto k) ≡ 0
rejected-above zero i _ = refl
rejected-above (suc k) i h =
  trans (cong (λ b → cost (not b) + rejected doubts i (upto k)) (same-lt h)) (rejected-above k i (≤-trans ≤-suc h))

rejected-once : (k i : ℕ) → suc i ≤ k → rejected doubts i (upto k) ≡ 1
rejected-once (suc k) i (s≤s h) with ≤-split h
... | inl refl = trans (cong (λ b → cost (not b) + rejected doubts i (upto k)) (same-refl i)) (cong suc (rejected-above i i ≤-refl))
... | inr l = trans (cong (λ b → cost (not b) + rejected doubts i (upto k)) (same-gt l)) (rejected-once k i l)

-- The exact line: k voters, every one of the k sentences rejected once, nobody holds them all.
quota-sharp : (k : ℕ) → (size (upto k) ≡ k) × (((i : ℕ) → suc i ≤ k → rejected doubts i (upto k) ≡ 1)
  × ((v : ℕ) → v ∈ upto k → Σ ℕ (λ i → (suc i ≤ k) × (doubts v i ≡ false))))
quota-sharp k = size-upto k , rejected-once k , (λ v hv → v , mem-upto hv , cong not (same-refl v))

-- With "at most" in place of "less than" the witness theorem is false.
at-most-fails : ¬ ((hold : ℕ → ℕ → Bool) (k : ℕ) (vs : List ℕ) → sum (λ i → rejected hold i vs) k ≤ size vs
  → Σ ℕ (λ v → (v ∈ vs) × HoldsAll hold k v))
at-most-fails h = true≢false (trans (sym (snd (snd all3) (fst lost) (fst (snd lost)))) (snd (snd lost)))
  where
  all3 : Σ ℕ (λ v → (v ∈ upto 3) × HoldsAll doubts 3 v)
  all3 = h doubts 3 (upto 3) ≤-refl
  lost : Σ ℕ (λ i → (suc i ≤ 3) × (doubts (fst all3) i ≡ false))
  lost = snd (snd (quota-sharp 3)) (fst all3) (fst (snd all3))

------------------------------------------------------------------------
-- The two paradoxes are the exact line at three

-- The court: sentences p, q, not (p and q); judge 0 is (F,T), judge 1 is (T,F), judge 2 is (T,T).
judgeHolds : ℕ → ℕ → Bool
judgeHolds v zero = not (same v 0)
judgeHolds v (suc zero) = not (same v 1)
judgeHolds v (suc (suc _)) = not (not (same v 0) && not (same v 1))

court : (v : ℕ) → suc v ≤ 3 → (i : ℕ) → suc i ≤ 3 → judgeHolds v i ≡ doubts v i
court 0 _ 0 _ = refl
court 0 _ 1 _ = refl
court 0 _ 2 _ = refl
court 1 _ 0 _ = refl
court 1 _ 1 _ = refl
court 1 _ 2 _ = refl
court 2 _ 0 _ = refl
court 2 _ 1 _ = refl
court 2 _ 2 _ = refl
court 0 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
court 1 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
court 2 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
court (suc (suc (suc _))) (s≤s (s≤s (s≤s ()))) _ _

-- Places of the candidates a, b, c (0, 1, 2) on voter v's list, 0 the best:
-- voter 0 has b > c > a, voter 1 has c > a > b, voter 2 has a > b > c.
place : ℕ → ℕ → ℕ
place 0 0 = 2
place 0 1 = 0
place 0 (suc (suc _)) = 1
place 1 0 = 1
place 1 1 = 2
place 1 (suc (suc _)) = 0
place (suc (suc _)) c = c

less : ℕ → ℕ → Bool
less zero zero = false
less (suc _) zero = false
less zero (suc _) = true
less (suc a) (suc b) = less a b

-- Condorcet's three sentences: a over b, b over c, c over a.
ranks : ℕ → ℕ → Bool
ranks v zero = less (place v 0) (place v 1)
ranks v (suc zero) = less (place v 1) (place v 2)
ranks v (suc (suc _)) = less (place v 2) (place v 0)

cycle : (v : ℕ) → suc v ≤ 3 → (i : ℕ) → suc i ≤ 3 → ranks v i ≡ doubts v i
cycle 0 _ 0 _ = refl
cycle 0 _ 1 _ = refl
cycle 0 _ 2 _ = refl
cycle 1 _ 0 _ = refl
cycle 1 _ 1 _ = refl
cycle 1 _ 2 _ = refl
cycle 2 _ 0 _ = refl
cycle 2 _ 1 _ = refl
cycle 2 _ 2 _ = refl
cycle 0 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
cycle 1 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
cycle 2 _ (suc (suc (suc _))) (s≤s (s≤s (s≤s ())))
cycle (suc (suc (suc _))) (s≤s (s≤s (s≤s ()))) _ _

------------------------------------------------------------------------
-- The same count is the logical Bell inequality

gain-cost : (b : Bool) → gain b + cost b ≡ 1
gain-cost true = refl
gain-cost false = refl

accepted-rejected : {W : Set} (hold : W → ℕ → Bool) (i : ℕ) (vs : List W) → accepted hold i vs + rejected hold i vs ≡ size vs
accepted-rejected hold i [] = refl
accepted-rejected hold i (v ∷ vs) =
  trans (swap4 (gain (hold v i)) (accepted hold i vs) (cost (hold v i)) (rejected hold i vs))
        (cong₂ _+_ (gain-cost (hold v i)) (accepted-rejected hold i vs))

sum-const : (n k : ℕ) → sum (λ _ → n) k ≡ k * n
sum-const n zero = refl
sum-const n (suc k) = trans (cong (_+ n) (sum-const n k)) (+-comm (k * n) n)

sum-congr : {f g : ℕ → ℕ} → ((i : ℕ) → f i ≡ g i) → (k : ℕ) → sum f k ≡ sum g k
sum-congr h zero = refl
sum-congr h (suc k) = cong₂ _+_ (sum-congr h k) (h k)

lt-or-ge : (m n : ℕ) → (suc m ≤ n) ⊎ (n ≤ m)
lt-or-ge m zero = inr z≤n
lt-or-ge zero (suc n) = inl (s≤s z≤n)
lt-or-ge (suc m) (suc n) with lt-or-ge m n
... | inl p = inl (s≤s p)
... | inr p = inr (s≤s p)

-- Sentences that cannot all hold: at least as many rejections as voters.
rejections-ge : {W : Set} (hold : W → ℕ → Bool) (k : ℕ) → ((w : W) → Σ ℕ (λ i → (suc i ≤ k) × (hold w i ≡ false)))
  → (vs : List W) → size vs ≤ sum (λ i → rejected hold i vs) k
rejections-ge hold k imp vs with lt-or-ge (sum (λ i → rejected hold i vs) k) (size vs)
... | inr h = h
... | inl h = ⊥-elim (true≢false (trans (sym (snd (snd w) (fst lost) (fst (snd lost)))) (snd (snd lost))))
  where
  w : Σ _ (λ v → (v ∈ vs) × HoldsAll hold k v)
  w = quota-witness hold k vs h
  lost : Σ ℕ (λ i → (suc i ≤ k) × (hold (fst w) i ≡ false))
  lost = imp (fst w)

-- The logical Bell inequality for an electorate: k sentences no world satisfies together.
logical-bell : {W : Set} (hold : W → ℕ → Bool) (k : ℕ) → ((w : W) → Σ ℕ (λ i → (suc i ≤ k) × (hold w i ≡ false)))
  → (vs : List W) → sum (λ i → accepted hold i vs) k + size vs ≤ k * size vs
logical-bell hold k imp vs = subst (sum (λ i → accepted hold i vs) k + size vs ≤_) total
  (+-mono (≤-refl {sum (λ i → accepted hold i vs) k}) (rejections-ge hold k imp vs))
  where
  total : sum (λ i → accepted hold i vs) k + sum (λ i → rejected hold i vs) k ≡ k * size vs
  total = trans (sym (sum-add (λ i → accepted hold i vs) (λ i → rejected hold i vs) k))
         (trans (sum-congr (λ i → accepted-rejected hold i vs) k) (sum-const (size vs) k))

------------------------------------------------------------------------
-- Issue by issue, always an answer: a coalition

meet : List Bool → List Bool → List Bool
meet [] [] = []
meet [] (_ ∷ _) = []
meet (_ ∷ _) [] = []
meet (a ∷ as) (b ∷ bs) = (a && b) ∷ meet as bs

allSay : Bool → ℕ → List Bool
allSay x zero = []
allSay x (suc n) = x ∷ allSay x n

-- Everyone marked in C says yes on ballot b.
covers : List Bool → List Bool → Bool
covers [] [] = true
covers [] (_ ∷ _) = true
covers (_ ∷ _) [] = true
covers (m ∷ ms) (x ∷ xs) = (not m || x) && covers ms xs

hasMember : List Bool → Bool
hasMember [] = false
hasMember (m ∷ ms) = m || hasMember ms

size-allSay : (x : Bool) (n : ℕ) → size (allSay x n) ≡ n
size-allSay x zero = refl
size-allSay x (suc n) = cong suc (size-allSay x n)

meet-allT : (b : List Bool) → meet (allSay true (size b)) b ≡ b
meet-allT [] = refl
meet-allT (x ∷ xs) = cong (x ∷_) (meet-allT xs)

Preserves : ℕ → (List Bool → Bool) → Set
Preserves n f = (b c : List Bool) → size b ≡ n → size c ≡ n → f (meet b c) ≡ f b && f c

in-yes : (a x : Bool) → (not (not a) || true) && x ≡ x
in-yes true x = refl
in-yes false x = refl

in-no : (a x : Bool) → (not (not a) || false) && x ≡ a && x
in-no true x = refl
in-no false x = refl

-- Without the all-no condition: a rule that preserves "and" and keeps the all-yes ballot has a mask.
mask : (n : ℕ) (f : List Bool → Bool) → Preserves n f → f (allSay true n) ≡ true
  → Σ (List Bool) (λ C → (size C ≡ n) × ((b : List Bool) → size b ≡ n → f b ≡ covers C b))
mask zero f hm ht = [] , refl , none
  where
  none : (b : List Bool) → size b ≡ 0 → f b ≡ covers [] b
  none [] _ = ht
mask (suc n) f hm ht = (not alone ∷ C) , cong suc (fst (snd ih)) , step
  where
  ih : Σ (List Bool) (λ C → (size C ≡ n) × ((b : List Bool) → size b ≡ n → f (true ∷ b) ≡ covers C b))
  ih = mask n (λ c → f (true ∷ c)) (λ b c hb hc → hm (true ∷ b) (true ∷ c) (cong suc hb) (cong suc hc)) ht
  C : List Bool
  C = fst ih
  alone : Bool
  alone = f (false ∷ allSay true n)
  step : (b : List Bool) → size b ≡ suc n → f b ≡ covers (not alone ∷ C) b
  step (true ∷ xs) hb = trans (snd (snd ih) xs (suc-inj hb)) (sym (in-yes alone (covers C xs)))
  step (false ∷ xs) hb = trans split (trans (cong (alone &&_) (snd (snd ih) xs hx)) (sym (in-no alone (covers C xs))))
    where
    hx : size xs ≡ n
    hx = suc-inj hb
    whole : meet (allSay true n) xs ≡ xs
    whole = subst (λ m → meet (allSay true m) xs ≡ xs) hx (meet-allT xs)
    split : f (false ∷ xs) ≡ alone && f (true ∷ xs)
    split = trans (cong (λ ys → f (false ∷ ys)) (sym whole))
                  (hm (false ∷ allSay true n) (true ∷ xs) (cong suc (size-allSay true n)) hb)

covers-nobody : (C b : List Bool) → hasMember C ≡ false → covers C b ≡ true
covers-nobody [] [] _ = refl
covers-nobody [] (_ ∷ _) _ = refl
covers-nobody (_ ∷ _) [] _ = refl
covers-nobody (false ∷ ms) (_ ∷ xs) h = covers-nobody ms xs h

-- A coalition: the rule is "yes iff everyone in C says yes", and C has a member.
coalition : (n : ℕ) (f : List Bool → Bool) → Preserves n f → f (allSay true n) ≡ true → f (allSay false n) ≡ false
  → Σ (List Bool) (λ C → (size C ≡ n) × ((hasMember C ≡ true) × ((b : List Bool) → size b ≡ n → f b ≡ covers C b)))
coalition n f hm ht hF = fst m , fst (snd m) , member (which (hasMember (fst m))) , snd (snd m)
  where
  m : Σ (List Bool) (λ C → (size C ≡ n) × ((b : List Bool) → size b ≡ n → f b ≡ covers C b))
  m = mask n f hm ht
  member : (hasMember (fst m) ≡ true) ⊎ (hasMember (fst m) ≡ false) → hasMember (fst m) ≡ true
  member (inl t) = t
  member (inr e) = ⊥-elim (true≢false (trans (sym (covers-nobody (fst m) (allSay false n) e))
                     (trans (sym (snd (snd m) (allSay false n) (size-allSay false n))) hF)))

and-true-right : (a : Bool) → a && true ≡ a
and-true-right true = refl
and-true-right false = refl

meet-allT-right : (b : List Bool) → meet b (allSay true (size b)) ≡ b
meet-allT-right [] = refl
meet-allT-right (x ∷ xs) = cong₂ _∷_ (and-true-right x) (meet-allT-right xs)

-- Issue by issue: three rules, each reading only its own ballot; the answer on "both" is always the "and" of the other
-- two, and a unanimous vote is respected. Then the three are ONE rule, and it is a coalition.
issue-by-issue : (n : ℕ) (fp fq fr : List Bool → Bool)
  → ((b c : List Bool) → size b ≡ n → size c ≡ n → fr (meet b c) ≡ fp b && fq c)
  → fp (allSay true n) ≡ true → fq (allSay true n) ≡ true → fp (allSay false n) ≡ false
  → Σ (List Bool) (λ C → (size C ≡ n) × ((hasMember C ≡ true) × ((b : List Bool) → size b ≡ n
      → (fp b ≡ covers C b) × ((fq b ≡ covers C b) × (fr b ≡ covers C b)))))
issue-by-issue n fp fq fr h hp hq h0 = fst m , fst (snd m) , fst (snd (snd m)) ,
  (λ b hb → trans (sym (ep b hb)) (hf b hb) , trans (sym (eq b hb)) (hf b hb) , hf b hb)
  where
  ep : (b : List Bool) → size b ≡ n → fr b ≡ fp b
  ep b hb = trans (cong fr (sym (subst (λ k → meet b (allSay true k) ≡ b) hb (meet-allT-right b))))
           (trans (h b (allSay true n) hb (size-allSay true n)) (trans (cong (fp b &&_) hq) (and-true-right (fp b))))
  eq : (b : List Bool) → size b ≡ n → fr b ≡ fq b
  eq b hb = trans (cong fr (sym (subst (λ k → meet (allSay true k) b ≡ b) hb (meet-allT b))))
           (trans (h (allSay true n) b (size-allSay true n) hb) (cong (_&& fq b) hp))
  m : Σ (List Bool) (λ C → (size C ≡ n) × ((hasMember C ≡ true) × ((b : List Bool) → size b ≡ n → fr b ≡ covers C b)))
  m = coalition n fr (λ b c hb hc → trans (h b c hb hc) (sym (cong₂ _&&_ (ep b hb) (eq c hc))))
        (trans (ep _ (size-allSay true n)) hp) (trans (ep _ (size-allSay false n)) h0)
  hf : (b : List Bool) → size b ≡ n → fr b ≡ covers (fst m) b
  hf = snd (snd (snd m))
