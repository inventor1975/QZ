-- ZTL.ZSwarmBounds — what a swarm of judges guarantees when HOW they fail together is not known. ZTL's degrees say
-- the joint of the judges' compromises is the dirty parameter: any joint keeping each judge's own probability p is
-- allowed. Then the guarantee is Markov's bound, and it does not grow with the number of judges. A joint is a list
-- of worlds with natural-number weights (probabilities are ratios; every statement is scale-free).
-- Proved: markov (weighted Markov inequality); expected-count (linearity of expectation for the flags);
-- network-bound ((f+1)·P(more than f compromised) ≤ Σ_i P(judge i), for EVERY joint — no independence assumed);
-- attained-4 / -30 / -90 (the cyclic-window joint makes it an equality at p = 1/10: P(holds) = 0.8, 0.7, 0.7);
-- tree-bound (with ZMajority.lie-needs: 2^d·P(the tree says F) ≤ E[lying leaves], for every joint of the liars);
-- unanimous-bound (admitting only on every judge's T: P(all wrong together) ≤ each P(judge i wrong), every joint).
-- NOT here: that the tree bound is attained, and how much random seats improve on it (computed in zswarm_bounds.py).
-- Twin of ../ZTL/lean/ZSwarmBounds.lean. Lean's f + 1 is written suc f (the same number; Agda's + recurses left).
module ZTL.ZSwarmBounds where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; z≤n; s≤s; ≤-split; *-zero; subst)
open import Prelude.NatRing using (+-mono; *-mono-l; *-comm; *-distribˡ; interchange; one-*)
open import Prelude.List using (map; range)
open import Agda.Builtin.Nat using (mod-helper) renaming (_-_ to _∸_)
open import ZTL.Values
open import ZTL.ZMajority using (Tree; fold; lies; pow2; lie-needs)

------------------------------------------------------------------------
-- Weighted worlds and the Markov inequality

private
  sel : Bool → ℕ → ℕ
  sel true m = m
  sel false m = 0

-- The weight of the worlds where P holds.
wsumP : {A : Set} → (A → Bool) → List (A × ℕ) → ℕ
wsumP P [] = 0
wsumP P ((x , m) ∷ r) = sel (P x) m + wsumP P r

-- Σ weight · g.
wexp : {A : Set} → (A → ℕ) → List (A × ℕ) → ℕ
wexp g [] = 0
wexp g ((x , m) ∷ r) = m * g x + wexp g r

-- The total weight.
wtotal : {A : Set} → List (A × ℕ) → ℕ
wtotal [] = 0
wtotal ((_ , m) ∷ r) = m + wtotal r

markov : {A : Set} (P : A → Bool) (g : A → ℕ) (c : ℕ) → ((x : A) → P x ≡ true → c ≤ g x) →
         (ws : List (A × ℕ)) → c * wsumP P ws ≤ wexp g ws
markov P g c h [] = subst (λ t → t ≤ 0) (sym (*-zero c)) z≤n
markov P g c h ((x , m) ∷ r) =
  subst (λ t → t ≤ m * g x + wexp g r) (sym (*-distribˡ c (sel (P x) m) (wsumP P r)))
        (+-mono (head (P x) refl) (markov P g c h r))
  where
  head : (b : Bool) → P x ≡ b → c * sel b m ≤ m * g x
  head true e = subst (λ t → t ≤ m * g x) (*-comm m c) (*-mono-l m (h x e))
  head false e = subst (λ t → t ≤ m * g x) (sym (*-zero c)) z≤n

-- Σ weight · (g + h) = Σ weight · g + Σ weight · h.
wexp-add : {A : Set} (g h : A → ℕ) (ws : List (A × ℕ)) → wexp (λ x → g x + h x) ws ≡ wexp g ws + wexp h ws
wexp-add g h [] = refl
wexp-add g h ((x , m) ∷ r) =
  trans (cong₂ _+_ (*-distribˡ m (g x) (h x)) (wexp-add g h r)) (interchange (m * g x) (m * h x) (wexp g r) (wexp h r))

------------------------------------------------------------------------
-- The judge network

-- A flag as a number.
bit : Bool → ℕ
bit true = 1
bit false = 0

-- The i-th flag, a missing one reading "no".
nth : List Bool → ℕ → Bool
nth [] _ = false
nth (b ∷ _) zero = b
nth (_ ∷ r) (suc n) = nth r n

-- Is judge i compromised in world w.
flag : List Bool → ℕ → ℕ
flag w i = bit (nth w i)

-- The number of compromised judges among the first n.
cnt : ℕ → List Bool → ℕ
cnt zero _ = 0
cnt (suc n) w = cnt n w + flag w n

-- Judge i's own compromised weight (its probability times the total).
marg : List (List Bool × ℕ) → ℕ → ℕ
marg ws i = wexp (λ w → flag w i) ws

-- The sum of the first n judges' compromised weights.
sumMarg : List (List Bool × ℕ) → ℕ → ℕ
sumMarg ws zero = 0
sumMarg ws (suc n) = sumMarg ws n + marg ws n

wexp-zero : {A : Set} (ws : List (A × ℕ)) → wexp (λ _ → 0) ws ≡ 0
wexp-zero [] = refl
wexp-zero ((_ , m) ∷ r) = cong₂ _+_ (*-zero m) (wexp-zero r)

-- Linearity of expectation: the expected number compromised is the sum of the judges' own probabilities.
expected-count : (ws : List (List Bool × ℕ)) (n : ℕ) → wexp (cnt n) ws ≡ sumMarg ws n
expected-count ws zero = wexp-zero ws
expected-count ws (suc n) = trans (wexp-add (cnt n) (λ w → flag w n) ws) (cong (_+ marg ws n) (expected-count ws n))

ble : ℕ → ℕ → Bool
ble zero n = true
ble (suc m) zero = false
ble (suc m) (suc n) = ble m n

ble-sound : (m n : ℕ) → ble m n ≡ true → m ≤ n
ble-sound zero n _ = z≤n
ble-sound (suc m) zero ()
ble-sound (suc m) (suc n) h = s≤s (ble-sound m n h)

-- "More than f of the N judges are compromised".
broken : ℕ → ℕ → List Bool → Bool
broken N f w = ble (suc f) (cnt N w)

-- THE BOUND. For every joint: (f+1)·P(more than f compromised) ≤ Σ_i P(judge i compromised).
network-bound : (N f : ℕ) (ws : List (List Bool × ℕ)) → suc f * wsumP (broken N f) ws ≤ sumMarg ws N
network-bound N f ws =
  subst (λ t → suc f * wsumP (broken N f) ws ≤ t) (expected-count ws N)
        (markov (broken N f) (cnt N) (suc f) (λ w h → ble-sound (suc f) (cnt N w) h) ws)

------------------------------------------------------------------------
-- Unanimity: admitting only on every judge's T

-- "All of the first n judges are compromised".
allF : ℕ → List Bool → Bool
allF zero _ = true
allF (suc n) w = allF n w && nth w n

allF-nth : (n : ℕ) (w : List Bool) (i : ℕ) → suc i ≤ n → allF n w ≡ true → nth w i ≡ true
allF-nth zero w i () _
allF-nth (suc n) w i (s≤s p) ha with ≤-split p
... | inl refl = &&-r (allF n w) (nth w n) ha
... | inr lt = allF-nth n w i lt (&&-l (allF n w) (nth w n) ha)

-- For EVERY joint: P(all N judges wrong together) ≤ P(judge i wrong), for each i < N.
unanimous-bound : (N : ℕ) (ws : List (List Bool × ℕ)) (i : ℕ) → suc i ≤ N → wsumP (allF N) ws ≤ marg ws i
unanimous-bound N ws i hi =
  subst (λ t → t ≤ marg ws i) (one-* (wsumP (allF N) ws))
        (markov (allF N) (λ w → flag w i) 1
                (λ w hw → subst (λ b → 1 ≤ bit b) (sym (allF-nth N w i hi hw)) (s≤s z≤n)) ws)

------------------------------------------------------------------------
-- Attained: f+1 consecutive judges, cyclically

private
  modN : ℕ → ℕ → ℕ
  modN m zero = m
  modN m (suc n) = mod-helper 0 n m n

  blt : ℕ → ℕ → Bool
  blt m n = ble (suc m) n

replicate : {A : Set} → ℕ → A → List A
replicate zero x = []
replicate (suc n) x = x ∷ replicate n x

-- World "judges k, k+1, …, k+f (mod N) compromised".
window : ℕ → ℕ → ℕ → List Bool
window N f k = map (λ i → blt (modN ((i + N) ∸ k) N) (suc f)) (range N)

-- Every window once with weight 1, and "none compromised" with weight w0.
cyclic : ℕ → ℕ → ℕ → List (List Bool × ℕ)
cyclic N f w0 = (replicate N false , w0) ∷ map (λ k → (window N f k , 1)) (range N)

-- N = 4, f = 1, p = 1/10: every judge weight 2 of 20; failing worlds 4 of 20; the bound holds with EQUALITY.
attained-4 : (map (marg (cyclic 4 1 16)) (range 4) ≡ replicate 4 2) × (wtotal (cyclic 4 1 16) ≡ 20) ×
             (wsumP (broken 4 1) (cyclic 4 1 16) ≡ 4) × (2 * wsumP (broken 4 1) (cyclic 4 1 16) ≡ sumMarg (cyclic 4 1 16) 4)
attained-4 = refl , (refl , (refl , refl))

-- N = 30, f = 9, p = 1/10: weight 10 of 100 per judge; failing worlds 30 of 100; P(holds) = 0.7, equality.
attained-30 : (map (marg (cyclic 30 9 70)) (range 30) ≡ replicate 30 10) × (wtotal (cyclic 30 9 70) ≡ 100) ×
              (wsumP (broken 30 9) (cyclic 30 9 70) ≡ 30) ×
              (10 * wsumP (broken 30 9) (cyclic 30 9 70) ≡ sumMarg (cyclic 30 9 70) 30)
attained-30 = refl , (refl , (refl , refl))

-- N = 90, f = 29, p = 1/10: weight 30 of 300 per judge; failing worlds 90 of 300; P(holds) = 0.7, equality.
attained-90 : (map (marg (cyclic 90 29 210)) (range 90) ≡ replicate 90 30) × (wtotal (cyclic 90 29 210) ≡ 300) ×
              (wsumP (broken 90 29) (cyclic 90 29 210) ≡ 90) ×
              (30 * wsumP (broken 90 29) (cyclic 90 29 210) ≡ sumMarg (cyclic 90 29 210) 90)
attained-90 = refl , (refl , (refl , refl))

------------------------------------------------------------------------
-- The tree of triples

private
  isFb : V → Bool
  isFb T = false
  isFb F = true
  isFb Z = false

  isFb-sound : (v : V) → isFb v ≡ true → v ≡ F
  isFb-sound T ()
  isFb-sound F _ = refl
  isFb-sound Z ()

-- "The tree says F".
saysF : {d : ℕ} → Tree d → Bool
saysF t = isFb (fold t)

-- For every joint of the liars: 2^d · P(the tree says F) ≤ E[lying leaves].
tree-bound : (d : ℕ) (ws : List (Tree d × ℕ)) → pow2 d * wsumP saysF ws ≤ wexp lies ws
tree-bound d ws = markov saysF lies (pow2 d) (λ t h → lie-needs t (isFb-sound (fold t) h)) ws
