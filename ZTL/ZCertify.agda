-- ZTL.ZCertify — the rule zcertify.py checks a brought certificate by. Twin of ../ZTL/lean/ZCertify.lean (2026-11-27).
-- A certificate is a bisection tree over the box; every leaf is an INTERVAL leaf (a reading over the piece lies under
-- the bound) or a MONOTONE leaf (a sign per quantity, the bound checked at ONE corner). Proved for any orders:
-- cut-cover, accepts-sound, corner-bound, monotone-leaf, certificate-sound. PREMISES, as parameters (not hidden):
-- iv-sound (the interval reading encloses the value) and deriv-sound (a derivative read with a sign makes the value
-- monotone). Pure logic over orders given by their laws: no VR, so it lives in ZTL/. --safe --without-K, no
-- postulates. Written with AI.
module ZTL.ZCertify where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; subst)
open import Prelude.List

-- a total preorder, given by its laws
record Ord (A : Set) : Set₁ where
  field
    le : A → A → Set
    le-refl : (a : A) → le a a
    le-trans : {a b c : A} → le a b → le b c → le a c
    le-total : (a b : A) → le a b ⊎ le b a
open Ord

-- a point gives every quantity (by index) a value; a box gives each an interval
Point : Set → Set
Point A = ℕ → A

Box : Set → Set
Box A = ℕ → A × A

InBox : {A : Set} → Ord A → Box A → Point A → Set
InBox O B p = (i : ℕ) → le O (fst (B i)) (p i) × le O (p i) (snd (B i))

pickD : {A : Set} {P : Set} → Dec P → A → A → A
pickD (yes _) a b = a
pickD (no _) a b = b

-- the point with quantity i moved to v
upd : {A : Set} → Point A → ℕ → A → Point A
upd p i v j = pickD (j ≟ℕ i) v (p j)

-- the lower half of a cut at i = t (its top becomes t) and the upper half
cutLo cutHi : {A : Set} → Box A → ℕ → A → Box A
cutLo B i t j = pickD (j ≟ℕ i) (fst (B j) , t) (B j)
cutHi B i t j = pickD (j ≟ℕ i) (t , snd (B j)) (B j)

-- a cut piece is covered by its halves: a point lies in one of them
cut-cover : {A : Set} (O : Ord A) {B : Box A} {p : Point A} (i : ℕ) (t : A) → InBox O B p →
  InBox O (cutLo B i t) p ⊎ InBox O (cutHi B i t) p
cut-cover {A} O {B} {p} i t h with le-total O (p i) t
... | inl hle = inl (λ j → lo j (j ≟ℕ i))
  where
  lo : (j : ℕ) (d : Dec (j ≡ i)) → le O (fst (pickD d (fst (B j) , t) (B j))) (p j) × le O (p j) (snd (pickD d (fst (B j) , t) (B j)))
  lo j (yes refl) = fst (h j) , hle
  lo j (no _) = h j
... | inr hge = inr (λ j → hi j (j ≟ℕ i))
  where
  hi : (j : ℕ) (d : Dec (j ≡ i)) → le O (fst (pickD d (t , snd (B j)) (B j))) (p j) × le O (p j) (snd (pickD d (t , snd (B j)) (B j)))
  hi j (yes refl) = hge , snd (h j)
  hi j (no _) = h j

-- a certificate: cuts, and leaves carrying a payload
data Tree (A L : Set) : Set where
  leaf : L → Tree A L
  split : ℕ → A → Tree A L → Tree A L → Tree A L

-- the kernel's walk: every leaf accepted on the piece it is reached at
Accepts : {A L : Set} → (Box A → L → Set) → Box A → Tree A L → Set
Accepts ok B (leaf l) = ok B l
Accepts ok B (split i t lo hi) = Accepts ok (cutLo B i t) lo × Accepts ok (cutHi B i t) hi

-- an accepted tree carries any property its leaves carry, over the whole box
accepts-sound : {A L : Set} (O : Ord A) (ok : Box A → L → Set) (P : Point A → Set) →
  ((B : Box A) (l : L) → ok B l → (p : Point A) → InBox O B p → P p) →
  (t : Tree A L) (B : Box A) → Accepts ok B t → (p : Point A) → InBox O B p → P p
accepts-sound O ok P hleaf (leaf l) B hacc p hp = hleaf B l hacc p hp
accepts-sound O ok P hleaf (split i t lo hi) B hacc p hp with cut-cover O {B} {p} i t hp
... | inl h1 = accepts-sound O ok P hleaf lo (cutLo B i t) (fst hacc) p h1
... | inr h2 = accepts-sound O ok P hleaf hi (cutHi B i t) (snd hacc) p h2

-- ── the monotone leaf: one corner bounds the piece ──────────────────────────
-- the end of quantity i's interval its sign points to (true: the top)
endOf : {A : Set} → Box A → Bool → ℕ → A
endOf B true i = snd (B i)
endOf B false i = fst (B i)

-- monotone toward the sign on the piece: moving quantity i to its end never lowers the value (in the value order V)
Mono : {A Bv : Set} → Ord A → Ord Bv → (Point A → Bv) → Box A → ℕ → Bool → Set
Mono O V f B i s = (p : Point _) → InBox O B p → le V (f p) (f (upd p i (endOf B s i)))

-- moving one quantity to an end of its interval stays in the piece
upd-end-inbox : {A : Set} (O : Ord A) {B : Box A} {p : Point A} (i : ℕ) (s : Bool) → InBox O B p → InBox O B (upd p i (endOf B s i))
upd-end-inbox {A} O {B} {p} i s h j = go s j (j ≟ℕ i)
  where
  go : (s' : Bool) (j : ℕ) (d : Dec (j ≡ i)) → le O (fst (B j)) (pickD d (endOf B s' i) (p j)) × le O (pickD d (endOf B s' i) (p j)) (snd (B j))
  go true j (yes refl) = le-trans O (fst (h j)) (snd (h j)) , le-refl O (snd (B j))
  go false j (yes refl) = le-refl O (fst (B j)) , le-trans O (fst (h j)) (snd (h j))
  go true j (no _) = h j
  go false j (no _) = h j

-- the corner reached by moving the listed quantities, one at a time
cornerOn : {A : Set} → Box A → (ℕ → Bool) → List ℕ → Point A → Point A
cornerOn B sg [] p = p
cornerOn B sg (i ∷ ns) p = cornerOn B sg ns (upd p i (endOf B (sg i) i))

-- every point of the piece is below the corner its signs point to
corner-bound : {A Bv : Set} (O : Ord A) (V : Ord Bv) (f : Point A → Bv) (B : Box A) (sg : ℕ → Bool) (ns : List ℕ) →
  ((i : ℕ) → i ∈ ns → Mono O V f B i (sg i)) → (p : Point A) → InBox O B p → le V (f p) (f (cornerOn B sg ns p))
corner-bound O V f B sg [] hm p hp = le-refl V (f p)
corner-bound O V f B sg (i ∷ ns) hm p hp =
  le-trans V (hm i here p hp) (corner-bound O V f B sg ns (λ j hj → hm j (there hj)) (upd p i (endOf B (sg i) i)) (upd-end-inbox O i (sg i) hp))

-- the full corner: every quantity at the end its sign names
corner : {A : Set} → Box A → (ℕ → Bool) → Point A
corner B sg j = endOf B (sg j) j

-- upd at its own index gives the new value
upd-at : {A : Set} (p : Point A) (i : ℕ) (v : A) → upd p i v i ≡ v
upd-at p i v with i ≟ℕ i
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

-- walking further keeps a quantity already at its corner value there
cornerOn-keeps : {A : Set} (B : Box A) (sg : ℕ → Bool) (ns : List ℕ) (q : Point A) (j : ℕ) →
  q j ≡ endOf B (sg j) j → cornerOn B sg ns q j ≡ corner B sg j
cornerOn-keeps B sg [] q j h = h
cornerOn-keeps B sg (k ∷ ns) q j h = cornerOn-keeps B sg ns (upd q k (endOf B (sg k) k)) j (keep (j ≟ℕ k))
  where
  keep : (d : Dec (j ≡ k)) → pickD d (endOf B (sg k) k) (q j) ≡ endOf B (sg j) j
  keep (yes refl) = refl
  keep (no _) = h

-- on the listed quantities the walked corner IS the full corner, whatever the start
cornerOn-agrees : {A : Set} (B : Box A) (sg : ℕ → Bool) (ns : List ℕ) (p : Point A) (j : ℕ) → j ∈ ns →
  cornerOn B sg ns p j ≡ corner B sg j
cornerOn-agrees B sg (i ∷ ns) p .i here = cornerOn-keeps B sg ns (upd p i (endOf B (sg i) i)) i (upd-at p i (endOf B (sg i) i))
cornerOn-agrees B sg (i ∷ ns) p j (there hj) = cornerOn-agrees B sg ns (upd p i (endOf B (sg i) i)) j hj

-- THE MONOTONE LEAF: the value depends on the listed quantities only, is monotone toward each one's sign on the
-- piece, and is under the bound at the one full corner — then it is under the bound on the whole piece
monotone-leaf : {A Bv : Set} (O : Ord A) (V : Ord Bv) (f : Point A → Bv) (B : Box A) (sg : ℕ → Bool) (ns : List ℕ) (c : Bv) →
  ((p q : Point A) → ((j : ℕ) → j ∈ ns → p j ≡ q j) → f p ≡ f q) →
  ((i : ℕ) → i ∈ ns → Mono O V f B i (sg i)) → le V (f (corner B sg)) c →
  (p : Point A) → InBox O B p → le V (f p) c
monotone-leaf O V f B sg ns c dep mono at-corner p hp =
  le-trans V (subst (λ z → le V (f p) z) (dep (cornerOn B sg ns p) (corner B sg) (λ j hj → cornerOn-agrees B sg ns p j hj))
               (corner-bound O V f B sg ns mono p hp)) at-corner

-- ── the certificate, both leaf kinds ────────────────────────────────────────
data Leaf : Set where
  interval : Leaf
  monotone : (ℕ → Bool) → Leaf

-- what the kernel checks at a leaf (IvOK, DerivOK computed by the kernel; their meaning is the premise)
LeafOK : {A Bv : Set} → Ord Bv → (Point A → Bv) → List ℕ → Bv → (Box A → Set) → (Box A → ℕ → Bool → Set) → Box A → Leaf → Set
LeafOK V f ns c IvOK DerivOK B interval = IvOK B
LeafOK V f ns c IvOK DerivOK B (monotone sg) = ((i : ℕ) → i ∈ ns → DerivOK B i (sg i)) × le V (f (corner B sg)) c

-- THE RULE IS SOUND: given sound readings, an accepted certificate shows the bound on every point of the box
certificate-sound : {A Bv : Set} (O : Ord A) (V : Ord Bv) (f : Point A → Bv) (ns : List ℕ) (c : Bv) →
  ((p q : Point A) → ((j : ℕ) → j ∈ ns → p j ≡ q j) → f p ≡ f q) →
  (IvOK : Box A → Set) (DerivOK : Box A → ℕ → Bool → Set) →
  ((B : Box A) → IvOK B → (p : Point A) → InBox O B p → le V (f p) c) →
  ((B : Box A) (i : ℕ) (s : Bool) → DerivOK B i s → Mono O V f B i s) →
  (t : Tree A Leaf) (B : Box A) → Accepts (LeafOK V f ns c IvOK DerivOK) B t → (p : Point A) → InBox O B p → le V (f p) c
certificate-sound O V f ns c dep IvOK DerivOK iv-sound deriv-sound = accepts-sound O (LeafOK V f ns c IvOK DerivOK) (λ p → le V (f p) c) hleaf
  where
  hleaf : (B : Box _) (l : Leaf) → LeafOK V f ns c IvOK DerivOK B l → (p : Point _) → InBox O B p → le V (f p) c
  hleaf B interval hok p hp = iv-sound B hok p hp
  hleaf B (monotone sg) hok p hp = monotone-leaf O V f B sg ns c dep (λ i hi → deriv-sound B i (sg i) (fst hok i hi)) (snd hok) p hp

-- the lower bound f p ≥ c is the same theorem in the dual value order
dual : {Bv : Set} → Ord Bv → Ord Bv
dual V = record { le = λ a b → le V b a ; le-refl = le-refl V ; le-trans = λ h1 h2 → le-trans V h2 h1 ; le-total = λ a b → le-total V b a }

-- ── nonvacuity: the order exists on the naturals ────────────────────────────
nat-total : (a b : ℕ) → (a ≤ b) ⊎ (b ≤ a)
nat-total zero b = inl z≤n
nat-total (suc a) zero = inr z≤n
nat-total (suc a) (suc b) with nat-total a b
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

natOrd : Ord ℕ
natOrd = record { le = _≤_ ; le-refl = λ a → ≤-refl ; le-trans = ≤-trans ; le-total = nat-total }

-- the point 7 of [0, 10] lies in a half of the cut at 5
example-cover : InBox natOrd (cutLo (λ _ → (0 , 10)) 0 5) (λ _ → 7) ⊎ InBox natOrd (cutHi (λ _ → (0 , 10)) 0 5) (λ _ → 7)
example-cover = cut-cover natOrd {λ _ → (0 , 10)} {λ _ → 7} 0 5 (λ _ → z≤n , s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
