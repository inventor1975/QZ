-- VR.ZTL.Stages — the STAGE court over the continuum: a node s FORCES P when every branch through s satisfies P.
-- Heredity (forced at a node ⇒ forced at every extension); the identity law redeemed at the root while the greedy
-- court abstains; lawless stage = global supervaluation; branch equality never forced, apartness earned by one reveal.
-- Twin of ../VR/VRCycle/VR/ZTL/Stages.lean. Agda: `pad` is defined by recursion on the node (Lean: an index test);
-- `s[i]` is read through `nth`; prefix s <+: t is Σ u, t ≡ s ++ u.
module VR.ZTL.Stages where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-split; ≤-+-r; subst)
open import Prelude.List
open import ZTL.Values using (T; F; Z; znot; zimp) renaming (V to ZV)
open import VR.Continuum.ListCore using (nth; nth-append-left; nth-append-length; nth-eq-none; nth-ext; take-length'; length-map'; length-range'; length-append-singleton)
open import VR.Continuum.Branch using (Branch; take'; Through; take-succ)

Prefix : List Bool → List Bool → Set
Prefix s t = Σ (List Bool) (λ u → t ≡ s ++ u)

-- The stage court.
Forces : List Bool → (Branch → Set) → Set
Forces s P = (α : Branch) → Through α s → P α

take-length : (α : Branch) (n : ℕ) → length (take' α n) ≡ n
take-length α n = trans (length-map' α (range n)) (length-range' n)

unsuc : {x y : ℕ} → suc x ≤ suc y → x ≤ y
unsuc (s≤s p) = p

nth-take : (α : Branch) (n i : ℕ) → suc i ≤ n → nth (take' α n) i ≡ just (α i)
nth-take α zero i ()
nth-take α (suc n) i h with ≤-split (unsuc h)
... | inr hi = trans (cong (λ l → nth l i) (take-succ α n))
                     (trans (nth-append-left (take' α n) (α n ∷ []) i (subst (λ m → suc i ≤ m) (sym (take-length α n)) hi)) (nth-take α n i hi))
... | inl refl = trans (cong (λ l → nth l i) (take-succ α i))
                       (subst (λ m → nth (take' α i ++ (α i ∷ [])) m ≡ just (α i)) (take-length α i) (nth-append-length (α i) (take' α i)))

take-append-of-le : {A : Set} (k : ℕ) (l m : List A) → k ≤ length l → take k (l ++ m) ≡ take k l
take-append-of-le zero l m _ = refl
take-append-of-le (suc k) (x ∷ l) m (s≤s h) = cong (x ∷_) (take-append-of-le k l m h)

-- A shorter performed segment is a prefix of a longer one.
take-take-branch : (α : Branch) (m k : ℕ) → k ≤ m → take k (take' α m) ≡ take' α k
take-take-branch α zero zero _ = refl
take-take-branch α (suc m) k h with ≤-split h
... | inl refl = subst (λ j → take j (take' α (suc m)) ≡ take' α (suc m)) (take-length α (suc m)) (take-length' (take' α (suc m)))
... | inr hk = trans (cong (take k) (take-succ α m))
                     (trans (take-append-of-le k (take' α m) (α m ∷ []) (subst (λ j → k ≤ j) (sym (take-length α m)) (unsuc hk))) (take-take-branch α m k (unsuc hk)))

take-left : {A : Set} (s u : List A) → take (length s) (s ++ u) ≡ s
take-left [] u = refl
take-left (x ∷ s) u = cong (x ∷_) (take-left s u)

-- A branch through a node passes through every earlier node.
through-mono : {s t : List Bool} → Prefix s t → {α : Branch} → Through α t → Through α s
through-mono {s} (u , refl) {α} h =
  trans (sym (take-take-branch α (length (s ++ u)) (length s) hlen)) (trans (cong (take (length s)) h) (take-left s u))
  where
  hlen : length s ≤ length (s ++ u)
  hlen = subst (λ j → length s ≤ j) (sym (length-++ s u)) (≤-+-r (length s) (length u))

-- HEREDITY OF THE STAGE COURT: earned at a stage survives every future choice.
forces-mono : {s t : List Bool} → Prefix s t → {P : Branch → Set} → Forces s P → Forces t P
forces-mono hst h α hα = h α (through-mono hst hα)

not-or-self : (b : Bool) → (not b || b) ≡ true
not-or-self true = refl
not-or-self false = refl

-- The identity law, REDEEMED at the root: truth by logic, needing no data …
identity-forced-at-root : Forces [] (λ α → (not (α 0) || α 0) ≡ true)
identity-forced-at-root α _ = not-or-self (α 0)

-- … while the greedy court abstains on the same law over an unrevealed atom.
identity-greedy-abstains : zimp Z Z ≡ F
identity-greedy-abstains = refl

-- The ¬¬ ladder verdict of the greedy court …
ladder-overclaims : znot (znot Z) ≡ T
ladder-overclaims = refl

-- … asserts what NO prefix forces: at the root the atom α 0 is not forced.
atom-not-forced-at-root : ¬ Forces [] (λ α → α 0 ≡ true)
atom-not-forced-at-root h with h (λ _ → false) refl
... | ()

-- Extend a node to a full branch by a continuation (by recursion on the node).
pad : List Bool → (ℕ → Bool) → Branch
pad [] f n = f n
pad (b ∷ s) f zero = b
pad (b ∷ s) f (suc n) = pad s f n

nth-pad : (s : List Bool) (f : ℕ → Bool) (i : ℕ) → suc i ≤ length s → nth s i ≡ just (pad s f i)
nth-pad [] f i ()
nth-pad (b ∷ s) f zero _ = refl
nth-pad (b ∷ s) f (suc i) (s≤s h) = nth-pad s f i h

pad-at-length : (s : List Bool) (f : ℕ → Bool) → pad s f (length s) ≡ f 0
pad-at-length [] f = refl
pad-at-length (b ∷ s) f = pad-at-length s f

lt-or-ge : (i n : ℕ) → (suc i ≤ n) ⊎ (n ≤ i)
lt-or-ge i zero = inr z≤n
lt-or-ge zero (suc n) = inl (s≤s z≤n)
lt-or-ge (suc i) (suc n) with lt-or-ge i n
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

pad-through : (s : List Bool) (f : ℕ → Bool) → Through (pad s f) s
pad-through s f = nth-ext (take' (pad s f) (length s)) s (take-length (pad s f) (length s)) pt
  where
  pt : (i : ℕ) → nth (take' (pad s f) (length s)) i ≡ nth s i
  pt i with lt-or-ge i (length s)
  ... | inl hi = trans (nth-take (pad s f) (length s) i hi) (sym (nth-pad s f i hi))
  ... | inr hi = trans (nth-eq-none (take' (pad s f) (length s)) i (subst (λ j → j ≤ i) (sym (take-length (pad s f) (length s))) hi)) (sym (nth-eq-none s i hi))

drop : {A : Set} → ℕ → List A → List A
drop zero l = l
drop (suc k) [] = []
drop (suc k) (x ∷ l) = drop k l

take-drop : {A : Set} (k : ℕ) (l : List A) → take k l ++ drop k l ≡ l
take-drop zero l = refl
take-drop (suc k) [] = refl
take-drop (suc k) (x ∷ l) = cong (x ∷_) (take-drop k l)

-- LAWLESS STAGE = GLOBAL SUPERVALUATION: for a property read off the horizon-H segment, the stage court at s is
-- exactly the quantifier over all finite completions of s to length H.
stage-eq-super : (s : List Bool) (H : ℕ) → length s ≤ H → (Q : List Bool → Set) →
  Forces s (λ α → Q (take' α H)) ↔ ((w : List Bool) → length w ≡ H → Prefix s w → Q w)
stage-eq-super s H hsH Q = mk↔ fwd bwd
  where
  fwd : Forces s (λ α → Q (take' α H)) → (w : List Bool) → length w ≡ H → Prefix s w → Q w
  fwd h w hw hsw = subst Q htw (h (pad w (λ _ → false)) (through-mono hsw (pad-through w (λ _ → false))))
    where
    htw : take' (pad w (λ _ → false)) H ≡ w
    htw = subst (λ j → take' (pad w (λ _ → false)) j ≡ w) hw (pad-through w (λ _ → false))
  bwd : ((w : List Bool) → length w ≡ H → Prefix s w → Q w) → Forces s (λ α → Q (take' α H))
  bwd h α hα = h (take' α H) (take-length α H) (drop (length s) (take' α H) , trans (sym (take-drop (length s) (take' α H))) (cong (_++ drop (length s) (take' α H)) hs))
    where
    hs : take (length s) (take' α H) ≡ s
    hs = trans (take-take-branch α H (length s) hsH) hα

-- Apartness of branches: a disagreement earned at a finite index.
Apart : Branch → Branch → Set
Apart α β = Σ ℕ (λ n → ¬ (α n ≡ β n))

-- EQUALITY OF BRANCHES IS NEVER FORCED at a finite stage: stream identity is Z-permanent.
eq-never-forced : (s : List Bool) → ¬ ((α β : Branch) → Through α s → Through β s → α ≡ β)
eq-never-forced s h with trans (sym (pad-at-length s (λ _ → false))) (trans (cong (λ γ → γ (length s)) (h (pad s (λ _ → false)) (pad s (λ _ → true)) (pad-through s _) (pad-through s _))) (pad-at-length s (λ _ → true)))
... | ()

-- A branch through a node agrees with the node pointwise.
through-nth : {α : Branch} {s : List Bool} → Through α s → (i : ℕ) → suc i ≤ length s → nth s i ≡ just (α i)
through-nth {α} {s} h i hi = subst (λ l → nth l i ≡ just (α i)) h (nth-take α (length s) i hi)

through-pointwise : {α : Branch} {s : List Bool} → Through α s → (i : ℕ) → suc i ≤ length s → just (α i) ≡ nth s i
through-pointwise h i hi = sym (through-nth h i hi)

-- APARTNESS IS EARNED BY ONE DISAGREEING REVEAL, and persists under all growth.
apart-earned : {s : List Bool} {α β : Branch} → Through α (s ++ (true ∷ [])) → Through β (s ++ (false ∷ [])) → Apart α β
apart-earned {s} {α} {β} hα hβ = length s , (λ e → tf (trans (sym h1) (trans e h2)))
  where
  hl : (b : Bool) → suc (length s) ≤ length (s ++ (b ∷ []))
  hl b = subst (λ j → suc (length s) ≤ j) (sym (length-append-singleton b s)) ≤-refl
  h1 : α (length s) ≡ true
  h1 = just-inj (trans (sym (through-nth hα (length s) (hl true))) (nth-append-length true s))
  h2 : β (length s) ≡ false
  h2 = just-inj (trans (sym (through-nth hβ (length s) (hl false))) (nth-append-length false s))
  tf : ¬ (true ≡ false)
  tf ()
