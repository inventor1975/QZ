-- ZTL.ZOne — everything from one Z. (1) One atom occurrence gives a chain ¬…¬p, whose values under doubt run
-- Z, F, T, F, T, …; every binary connective reads two occurrences. (2) Under pure doubt the values do not depend on
-- which atoms: every formula has the value of its one-atom version. (3) Two readings of p ⋆ p: the table reads the
-- occurrences independently (the dirty rule); the stable reading (one value at both) differs exactly on functions
-- true on the diagonal and false off it — of the five, → and ↔. (4) A flipping value is a case the dirty reading
-- already contains. (5) Only Z flips; with n reads, the dirty reading earns only what both earn, the converse holds
-- for two reads and fails from three; the liar's revisions flip, the truth-teller's stay. (6) The model of reads is
-- the forced reading (reads-exact, model-is-forced) and implies the decisive table's T, not conversely.
-- PRIOR ART (as in the Lean file): occurrence-wise reading = strong Kleene is Spector 2025; revision theory is Gupta
-- and Belnap 1993. Twin of ../ZTL/lean/ZOne.lean. Lean's `m + 3` is written suc (suc (suc m)) (Agda's _+_ recurses
-- on the left); its `decide` over sixteen tables is a Boolean checker (module All4) or sixteen refl clauses.
module ZTL.ZOne where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import ZTL.Origin using (Pure; AllZ)
open import ZTL.ZGames using (combE; not-not)
open import ZTL.ZSpeaks using (iff-trans; ×-iff; and-iff; eqV-iff; boolCase)

------------------------------------------------------------------------
-- 1. One occurrence only mutates

occ : Fm → ℕ
occ (atom _) = 1
occ top = 0
occ bot = 0
occ (neg φ) = occ φ
occ (conj φ ψ) = occ φ + occ ψ
occ (disj φ ψ) = occ φ + occ ψ
occ (imp φ ψ) = occ φ + occ ψ
occ (xor φ ψ) = occ φ + occ ψ
occ (xnor φ ψ) = occ φ + occ ψ

occ-pos : (φ : Fm) → Pure φ → 1 ≤ occ φ
occ-pos (atom _) _ = ≤-refl
occ-pos top ()
occ-pos bot ()
occ-pos (neg φ) hp = occ-pos φ hp
occ-pos (conj φ ψ) hp = ≤-trans (occ-pos φ (fst hp)) (≤-+-r (occ φ) (occ ψ))
occ-pos (disj φ ψ) hp = ≤-trans (occ-pos φ (fst hp)) (≤-+-r (occ φ) (occ ψ))
occ-pos (imp φ ψ) hp = ≤-trans (occ-pos φ (fst hp)) (≤-+-r (occ φ) (occ ψ))
occ-pos (xor φ ψ) hp = ≤-trans (occ-pos φ (fst hp)) (≤-+-r (occ φ) (occ ψ))
occ-pos (xnor φ ψ) hp = ≤-trans (occ-pos φ (fst hp)) (≤-+-r (occ φ) (occ ψ))

two-le : {a b : ℕ} → 1 ≤ a → 1 ≤ b → 2 ≤ a + b
two-le {suc a} {suc b} (s≤s _) (s≤s _) = s≤s (≤-trans (s≤s z≤n) (≤-+-l a (suc b)))

-- A binary step over pure parts reads at least two occurrences.
bin-two : (φ ψ : Fm) → Pure φ → Pure ψ → 2 ≤ occ φ + occ ψ
bin-two φ ψ h1 h2 = two-le (occ-pos φ h1) (occ-pos ψ h2)

negs : ℕ → Fm → Fm
negs zero φ = φ
negs (suc k) φ = neg (negs k φ)

Chain : Fm → Set
Chain φ = Σ ℕ (λ n → Σ ℕ (λ k → φ ≡ negs k (atom n)))

no-bin : (φ ψ : Fm) → Pure φ → Pure ψ → occ φ + occ ψ ≡ 1 → {A : Set} → A
no-bin φ ψ h1 h2 h = ⊥-elim (suc≰ (subst (λ m → 2 ≤ m) h (bin-two φ ψ h1 h2)))

single-is-chain : (φ : Fm) → Pure φ → occ φ ≡ 1 → Chain φ
single-is-chain (atom n) _ _ = n , 0 , refl
single-is-chain top ()
single-is-chain bot ()
single-is-chain (neg φ) hp h with single-is-chain φ hp h
... | n , k , e = n , suc k , cong neg e
single-is-chain (conj φ ψ) hp h = no-bin φ ψ (fst hp) (snd hp) h
single-is-chain (disj φ ψ) hp h = no-bin φ ψ (fst hp) (snd hp) h
single-is-chain (imp φ ψ) hp h = no-bin φ ψ (fst hp) (snd hp) h
single-is-chain (xor φ ψ) hp h = no-bin φ ψ (fst hp) (snd hp) h
single-is-chain (xnor φ ψ) hp h = no-bin φ ψ (fst hp) (snd hp) h

nn-classical : (x : V) → (x ≡ T) ⊎ (x ≡ F) → znot (znot x) ≡ x
nn-classical .T (inl refl) = refl
nn-classical .F (inr refl) = refl

-- The chain from one dirty occurrence: Z, then F, then T, then it alternates.
chain-alternates : (v : ℕ → V) (n : ℕ) → v n ≡ Z →
  (evalF v (negs 0 (atom n)) ≡ Z) × (evalF v (negs 1 (atom n)) ≡ F) × (evalF v (negs 2 (atom n)) ≡ T) ×
  ((k : ℕ) → evalF v (negs (suc (suc (suc k))) (atom n)) ≡ evalF v (negs (suc k) (atom n)))
chain-alternates v n hz = hz , cong znot hz , cong (λ x → znot (znot x)) hz ,
  (λ k → nn-classical (znot (evalF v (negs k (atom n)))) (lift1-classical not (evalF v (negs k (atom n)))))

------------------------------------------------------------------------
-- 2. One atom is enough

toOne : Fm → Fm
toOne (atom _) = atom 0
toOne top = top
toOne bot = bot
toOne (neg φ) = neg (toOne φ)
toOne (conj φ ψ) = conj (toOne φ) (toOne ψ)
toOne (disj φ ψ) = disj (toOne φ) (toOne ψ)
toOne (imp φ ψ) = imp (toOne φ) (toOne ψ)
toOne (xor φ ψ) = xor (toOne φ) (toOne ψ)
toOne (xnor φ ψ) = xnor (toOne φ) (toOne ψ)

-- Under pure doubt, any formula has the value of its one-atom version.
all-from-one : (v : ℕ → V) → AllZ v → (φ : Fm) → evalF v φ ≡ evalF v (toOne φ)
all-from-one v hz (atom n) = trans (hz n) (sym (hz 0))
all-from-one v hz top = refl
all-from-one v hz bot = refl
all-from-one v hz (neg φ) = cong znot (all-from-one v hz φ)
all-from-one v hz (conj φ ψ) = cong₂ zand (all-from-one v hz φ) (all-from-one v hz ψ)
all-from-one v hz (disj φ ψ) = cong₂ zor (all-from-one v hz φ) (all-from-one v hz ψ)
all-from-one v hz (imp φ ψ) = cong₂ zimp (all-from-one v hz φ) (all-from-one v hz ψ)
all-from-one v hz (xor φ ψ) = cong₂ zxor (all-from-one v hz φ) (all-from-one v hz ψ)
all-from-one v hz (xnor φ ψ) = cong₂ zxnor (all-from-one v hz φ) (all-from-one v hz ψ)

-- The table reads one dirty atom used twice exactly as two different dirty atoms.
table-reads-two : (v : ℕ → V) → v 0 ≡ Z → v 1 ≡ Z →
  (evalF v (conj (atom 0) (atom 0)) ≡ evalF v (conj (atom 0) (atom 1))) ×
  (evalF v (disj (atom 0) (atom 0)) ≡ evalF v (disj (atom 0) (atom 1))) ×
  (evalF v (imp (atom 0) (atom 0)) ≡ evalF v (imp (atom 0) (atom 1))) ×
  (evalF v (xor (atom 0) (atom 0)) ≡ evalF v (xor (atom 0) (atom 1))) ×
  (evalF v (xnor (atom 0) (atom 0)) ≡ evalF v (xnor (atom 0) (atom 1)))
table-reads-two v h0 h1 = cong (zand (v 0)) e , cong (zor (v 0)) e , cong (zimp (v 0)) e , cong (zxor (v 0)) e , cong (zxnor (v 0)) e
  where
  e : v 0 ≡ v 1
  e = trans h0 (sym h1)

------------------------------------------------------------------------
-- 3. One Z is a stipulation

-- The stable reading of x ⋆ x: one classical value at both occurrences.
liftS : (Bool → Bool → Bool) → V → V
liftS f x = if all (λ a → f a a) (subs x) then T else F

-- A binary Boolean function by its four cells.
tbl : Bool → Bool → Bool → Bool → Bool → Bool → Bool
tbl a b c d x y = if x then (if y then a else b) else (if y then c else d)

-- Sixteen tables, three values: a Boolean checker.
module All4 (P : Bool → Bool → Bool → Bool → V → Bool) where
  A4 : Bool → Bool → Bool → Bool → Bool
  A4 a b c d = allV (P a b c d)
  A3 : Bool → Bool → Bool → Bool
  A3 a b c = allB (A4 a b c)
  A2 : Bool → Bool → Bool
  A2 a b = allB (A3 a b)
  A1 : Bool → Bool
  A1 a = allB (A2 a)
  check : Bool
  check = allB A1
  sound : check ≡ true → (a b c d : Bool) (x : V) → P a b c d x ≡ true
  sound h a b c d x = allV-sound (P a b c d) (allB-sound (A4 a b c) (allB-sound (A3 a b) (allB-sound (A2 a) (allB-sound A1 h a) b) c) d) x

-- One Z and two Z differ exactly on functions true on the diagonal and not everywhere.
one-vs-two : (a b c d : Bool) → (¬ (liftS (tbl a b c d) Z ≡ lift2 (tbl a b c d) Z Z)) ↔ (((a && d) ≡ true) × ((b && c) ≡ false))
one-vs-two true true true true = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (snd p)))
one-vs-two true true true false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two true true false true = mk↔ (λ _ → refl , refl) (λ _ ())
one-vs-two true true false false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two true false true true = mk↔ (λ _ → refl , refl) (λ _ ())
one-vs-two true false true false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two true false false true = mk↔ (λ _ → refl , refl) (λ _ ())
one-vs-two true false false false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false true true true = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false true true false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false true false true = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false true false false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false false true true = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false false true false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false false false true = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))
one-vs-two false false false false = mk↔ (λ h → ⊥-elim (h refl)) (λ p → ⊥-elim (true≢false (sym (fst p))))

-- Of the five binary connectives, exactly → and ↔ split: the laws of identity.
five-split : (liftS (λ a b → not a || b) Z ≡ T) × (zimp Z Z ≡ F) × (liftS _==B_ Z ≡ T) × (zxnor Z Z ≡ F) ×
  (liftS _&&_ Z ≡ zand Z Z) × (liftS _||_ Z ≡ zor Z Z) × (liftS _!=B_ Z ≡ zxor Z Z)
five-split = refl , refl , refl , refl , refl , refl , refl

PTwoOne : Bool → Bool → Bool → Bool → V → Bool
PTwoOne a b c d x = not (lift2 (tbl a b c d) x x ==V T) || (liftS (tbl a b c d) x ==V T)

-- What the table (two Z) earns, the stable reading (one Z) earns too.
two-earned-one-earned : (a b c d : Bool) (x : V) → lift2 (tbl a b c d) x x ≡ T → liftS (tbl a b c d) x ≡ T
two-earned-one-earned a b c d x h =
  ==V-sound _ _ (impB _ _ (All4.sound PTwoOne refl a b c d x) (from (eqV-iff _ _) h))

PClean : Bool → Bool → Bool → Bool → V → Bool
PClean a b c d x = (x ==V Z) || (liftS (tbl a b c d) x ==V lift2 (tbl a b c d) x x)

neZ : (x : V) → ¬ (x ≡ Z) → (x ==V Z) ≡ false
neZ T _ = refl
neZ F _ = refl
neZ Z h = ⊥-elim (h refl)

or-false-l : (a b : Bool) → a ≡ false → (a || b) ≡ true → b ≡ true
or-false-l false b _ h = h
or-false-l true b () _

-- On clean values the two readings coincide.
clean-coincide : (a b c d : Bool) (x : V) → ¬ (x ≡ Z) → liftS (tbl a b c d) x ≡ lift2 (tbl a b c d) x x
clean-coincide a b c d x hx = ==V-sound _ _ (or-false-l _ _ (neZ x hx) (All4.sound PClean refl a b c d x))

excluded : (a : Bool) → (a || not a) ≡ true
excluded true = refl
excluded false = refl

-- Beyond p ⋆ p: p ∨ ¬p at Z is F read independently, and true at each stable reading.
beyond-pp : (zor Z (znot Z) ≡ F) × ((a : Bool) → (a || not a) ≡ true)
beyond-pp = refl , excluded

------------------------------------------------------------------------
-- 4. The value flips at the second read: a case of the dirty reading

liftA : (Bool → Bool → Bool) → V → V
liftA f Z = if all (λ a → f a (not a)) (true ∷ false ∷ []) then T else F
liftA f T = lift2 f T T
liftA f F = lift2 f F F

PFlip : Bool → Bool → Bool → Bool → V → Bool
PFlip a b c d x = not (lift2 (tbl a b c d) x x ==V T) || (liftA (tbl a b c d) x ==V T)

-- What the dirty reading earns, the flipping reading earns too.
dirty-earned-flip-earned : (a b c d : Bool) (x : V) → lift2 (tbl a b c d) x x ≡ T → liftA (tbl a b c d) x ≡ T
dirty-earned-flip-earned a b c d x h =
  ==V-sound _ _ (impB _ _ (All4.sound PFlip refl a b c d x) (from (eqV-iff _ _) h))

PBoth : Bool → Bool → Bool → Bool → V → Bool
PBoth a b c d _ = (lift2 (tbl a b c d) Z Z ==V T) ==B ((liftS (tbl a b c d) Z ==V T) && (liftA (tbl a b c d) Z ==V T))

==B-true : (p q : Bool) → (p ==B q) ≡ true → p ≡ q
==B-true true true _ = refl
==B-true false false _ = refl
==B-true true false ()
==B-true false true ()

-- At Z, for p ⋆ p, the dirty reading earns exactly what both the same-value and the flipping reading earn.
dirty-is-both : (a b c d : Bool) → (lift2 (tbl a b c d) Z Z ≡ T) ↔ ((liftS (tbl a b c d) Z ≡ T) × (liftA (tbl a b c d) Z ≡ T))
dirty-is-both a b c d =
  iff-trans (iff-trans (sym-iff (eqV-iff _ _)) (mk↔ (λ h → trans (sym e) h) (λ h → trans e h)))
    (iff-trans (and-iff _ _) (×-iff (eqV-iff _ _) (eqV-iff _ _)))
  where
  sym-iff : {A B : Set} → A ↔ B → B ↔ A
  sym-iff p = mk↔ (from p) (to p)
  e : (lift2 (tbl a b c d) Z Z ==V T) ≡ ((liftS (tbl a b c d) Z ==V T) && (liftA (tbl a b c d) Z ==V T))
  e = ==B-true _ _ (All4.sound PBoth refl a b c d Z)

-- The flipping reading makes p ∨ p and p ⊕ p true and p ↔ p false; the dirty reading earns none of the three.
flip-table : (liftA _||_ Z ≡ T) × (liftA _!=B_ Z ≡ T) × (liftA _==B_ Z ≡ F) × (liftA _&&_ Z ≡ F) ×
  (liftA (λ a b → not a || b) Z ≡ F) × (zor Z Z ≡ F) × (zxor Z Z ≡ F) × (zxnor Z Z ≡ F)
flip-table = refl , refl , refl , refl , refl , refl , refl , refl

------------------------------------------------------------------------
-- 5. Closing the boundaries of section 4

-- Only Z can flip: a value with both a reading and its negation is Z.
flip-needs-dirty : (x : V) (a : Bool) → containsB a (subs x) ≡ true → containsB (not a) (subs x) ≡ true → x ≡ Z
flip-needs-dirty T true _ ()
flip-needs-dirty T false () _
flip-needs-dirty F true () _
flip-needs-dirty F false _ ()
flip-needs-dirty Z _ _ _ = refl

rep : ℕ → Bool → List Bool
rep zero _ = []
rep (suc n) a = a ∷ rep n a

alt : ℕ → Bool → List Bool
alt zero _ = []
alt (suc n) a = a ∷ alt n (not a)

rep-length : (n : ℕ) (a : Bool) → length (rep n a) ≡ n
rep-length zero _ = refl
rep-length (suc n) a = cong suc (rep-length n a)

alt-length : (n : ℕ) (a : Bool) → length (alt n a) ≡ n
alt-length zero _ = refl
alt-length (suc n) a = cong suc (alt-length n (not a))

DirtyN StableN FlipN : ℕ → (List Bool → Bool) → Set
DirtyN n f = (s : List Bool) → length s ≡ n → f s ≡ true
StableN n f = (a : Bool) → f (rep n a) ≡ true
FlipN n f = (a : Bool) → f (alt n a) ≡ true

dirtyN-both : (n : ℕ) (f : List Bool → Bool) → DirtyN n f → StableN n f × FlipN n f
dirtyN-both n f h = (λ a → h (rep n a) (rep-length n a)) , (λ a → h (alt n a) (alt-length n a))

-- With two reads, "the same" and "the opposite" are all there is.
two-reads : (f : List Bool → Bool) → DirtyN 2 f ↔ (StableN 2 f × FlipN 2 f)
two-reads f = mk↔ (dirtyN-both 2 f) bwd
  where
  bwd : StableN 2 f × FlipN 2 f → DirtyN 2 f
  bwd hsf [] ()
  bwd hsf (x ∷ []) ()
  bwd hsf (false ∷ false ∷ []) _ = fst hsf false
  bwd hsf (false ∷ true ∷ []) _ = snd hsf false
  bwd hsf (true ∷ false ∷ []) _ = snd hsf true
  bwd hsf (true ∷ true ∷ []) _ = fst hsf true
  bwd hsf (x ∷ y ∷ z ∷ t) ()

-- From three reads on, they are not: an owner who is neither.
three : List Bool → Bool
three [] = true
three (_ ∷ []) = true
three (_ ∷ _ ∷ []) = true
three (x ∷ y ∷ z ∷ _) = (x ==B y) || (y !=B z)

three-reads : (m : ℕ) → StableN (suc (suc (suc m))) three × FlipN (suc (suc (suc m))) three × ¬ DirtyN (suc (suc (suc m))) three
three-reads m = st , fl , (λ h → true≢false (sym (h (true ∷ false ∷ false ∷ rep m false) (cong (λ k → suc (suc (suc k))) (rep-length m false)))))
  where
  st : StableN (suc (suc (suc m))) three
  st true = refl
  st false = refl
  fl : FlipN (suc (suc (suc m))) three
  fl true = refl
  fl false = refl

-- Self-reference, minimally (revision theory of truth: Gupta and Belnap 1993).
revise : (Bool → Bool) → ℕ → Bool → List Bool
revise L zero _ = []
revise L (suc n) a = a ∷ revise L n (L a)

-- The liar's revisions are exactly the flipping pattern.
liar-flips : (n : ℕ) (a : Bool) → revise not n a ≡ alt n a
liar-flips zero _ = refl
liar-flips (suc n) a = cong (a ∷_) (liar-flips n (not a))

-- The truth-teller's revisions are exactly the same-value pattern.
truthteller-stable : (n : ℕ) (a : Bool) → revise (λ v → v) n a ≡ rep n a
truthteller-stable zero _ = refl
truthteller-stable (suc n) a = cong (a ∷_) (truthteller-stable n a)

-- The liar has no stable value; the truth-teller has two, and nothing picks between them.
liar-no-fixed : ((a : Bool) → ¬ (not a ≡ a)) × ((a : Bool) → (λ v → v) a ≡ a)
liar-no-fixed = nf , (λ _ → refl)
  where
  nf : (a : Bool) → ¬ (not a ≡ a)
  nf true ()
  nf false ()

------------------------------------------------------------------------
-- 6. The model of reads is ZTL's cautious register

tk : ℕ → List Bool → List Bool
tk zero _ = []
tk (suc _) [] = []
tk (suc n) (a ∷ l) = a ∷ tk n l

dp : ℕ → List Bool → List Bool
dp zero l = l
dp (suc _) [] = []
dp (suc n) (_ ∷ l) = dp n l

len-app : (s t : List Bool) → length (s ++ t) ≡ length s + length t
len-app = length-++

tk-app : (s t : List Bool) → tk (length s) (s ++ t) ≡ s
tk-app [] _ = refl
tk-app (a ∷ s) t = cong (a ∷_) (tk-app s t)

dp-app : (s t : List Bool) → dp (length s) (s ++ t) ≡ t
dp-app [] _ = refl
dp-app (_ ∷ s) t = dp-app s t

tk-len : (a b : ℕ) (s : List Bool) → length s ≡ a + b → length (tk a s) ≡ a
tk-len zero _ _ _ = refl
tk-len (suc a) b [] ()
tk-len (suc a) b (x ∷ l) h = cong suc (tk-len a b l (suc-inj h))

dp-len : (a b : ℕ) (s : List Bool) → length s ≡ a + b → length (dp a s) ≡ b
dp-len zero b s h = h
dp-len (suc a) b [] ()
dp-len (suc a) b (x ∷ l) h = dp-len a b l (suc-inj h)

-- The classical value of φ when its occurrences are read, left to right, as the list s.
rval : Fm → List Bool → Bool
rval (atom _) [] = false
rval (atom _) (r ∷ _) = r
rval top _ = true
rval bot _ = false
rval (neg φ) s = not (rval φ s)
rval (conj φ ψ) s = rval φ (tk (occ φ) s) && rval ψ (dp (occ φ) s)
rval (disj φ ψ) s = rval φ (tk (occ φ) s) || rval ψ (dp (occ φ) s)
rval (imp φ ψ) s = not (rval φ (tk (occ φ) s)) || rval ψ (dp (occ φ) s)
rval (xor φ ψ) s = rval φ (tk (occ φ) s) !=B rval ψ (dp (occ φ) s)
rval (xnor φ ψ) s = rval φ (tk (occ φ) s) ==B rval ψ (dp (occ φ) s)

Reads : Fm → Bool → Set
Reads φ b = Σ (List Bool) (λ s → (length s ≡ occ φ) × (rval φ s ≡ b))

Pick : (Bool → Bool → Bool) → Pair → Pair → Bool → Set
Pick g p q b = Σ Bool (λ a → Σ Bool (λ c → (ok a p ≡ true) × (ok c q ≡ true) × (g a c ≡ b)))

-- comb_true / comb_false / comb_ok: the readings of a binary connective are the pairs of readings.
comb-ok : (g : Bool → Bool → Bool) (p q : Pair) (b : Bool) → (ok b (comb g p q) ≡ true) ↔ Pick g p q b
comb-ok g p q b = mk↔ (combE g b p q)
  (λ r → subst (λ t → ok t (comb g p q) ≡ true) (snd (snd (snd (snd r)))) (ok-comb g (fst r) (fst (snd r)) p q (fst (snd (snd r))) (fst (snd (snd (snd r))))))

-- The binary step: the readings of φ ⋆ ψ are exactly the pairs of readings of φ and ψ, split by position.
bin-reads : (g : Bool → Bool → Bool) (φ ψ : Fm) (p q : Pair) →
  ((b : Bool) → (ok b p ≡ true) ↔ Reads φ b) → ((b : Bool) → (ok b q ≡ true) ↔ Reads ψ b) → (b : Bool) →
  Pick g p q b ↔ Σ (List Bool) (λ s → (length s ≡ occ φ + occ ψ) × (g (rval φ (tk (occ φ) s)) (rval ψ (dp (occ φ) s)) ≡ b))
bin-reads g φ ψ p q ihφ ihψ b = mk↔ fwd bwd
  where
  fwd : Pick g p q b → Σ (List Bool) (λ s → (length s ≡ occ φ + occ ψ) × (g (rval φ (tk (occ φ) s)) (rval ψ (dp (occ φ) s)) ≡ b))
  fwd (a , c , ha , hc , hg) with to (ihφ a) ha | to (ihψ c) hc
  ... | s1 , l1 , v1 | s2 , l2 , v2 = s1 ++ s2 , trans (len-app s1 s2) (cong₂ _+_ l1 l2) ,
        trans (cong₂ g (trans (cong (rval φ) tkE) v1) (trans (cong (rval ψ) dpE) v2)) hg
    where
    tkE : tk (occ φ) (s1 ++ s2) ≡ s1
    tkE = subst (λ k → tk k (s1 ++ s2) ≡ s1) l1 (tk-app s1 s2)
    dpE : dp (occ φ) (s1 ++ s2) ≡ s2
    dpE = subst (λ k → dp k (s1 ++ s2) ≡ s2) l1 (dp-app s1 s2)
  bwd : Σ (List Bool) (λ s → (length s ≡ occ φ + occ ψ) × (g (rval φ (tk (occ φ) s)) (rval ψ (dp (occ φ) s)) ≡ b)) → Pick g p q b
  bwd (s , l , hg) = rval φ (tk (occ φ) s) , rval ψ (dp (occ φ) s) ,
    from (ihφ _) (tk (occ φ) s , tk-len (occ φ) (occ ψ) s l , refl) ,
    from (ihψ _) (dp (occ φ) s , dp-len (occ φ) (occ ψ) s l , refl) , hg

okTT : (b : Bool) → ok b (true , true) ≡ true
okTT true = refl
okTT false = refl

negR : (φ : Fm) (b : Bool) → Reads φ (not b) ↔ Reads (neg φ) b
negR φ b = mk↔ (λ r → fst r , fst (snd r) , trans (cong not (snd (snd r))) (not-not b))
                (λ r → fst r , fst (snd r) , trans (sym (not-not (rval φ (fst r)))) (cong not (snd (snd r))))

-- Under pure doubt, the readings of φ are exactly the values rval φ takes over all lists of occ φ reads.
reads-exact : (v : ℕ → V) → AllZ v → (φ : Fm) (b : Bool) → (ok b (rd v φ) ≡ true) ↔ Reads φ b
reads-exact v hz (atom n) b = mk↔ (λ _ → b ∷ [] , refl , refl) (λ _ → trans (cong (ok b) (cong atomR (hz n))) (okTT b))
reads-exact v hz top true = mk↔ (λ _ → [] , refl , refl) (λ _ → refl)
reads-exact v hz top false = mk↔ (λ ()) (λ r → ⊥-elim (true≢false (snd (snd r))))
reads-exact v hz bot true = mk↔ (λ ()) (λ r → ⊥-elim (true≢false (sym (snd (snd r)))))
reads-exact v hz bot false = mk↔ (λ _ → [] , refl , refl) (λ _ → refl)
reads-exact v hz (neg φ) true = iff-trans (reads-exact v hz φ false) (negR φ true)
reads-exact v hz (neg φ) false = iff-trans (reads-exact v hz φ true) (negR φ false)
reads-exact v hz (conj φ ψ) b = iff-trans (comb-ok _&&_ (rd v φ) (rd v ψ) b) (bin-reads _&&_ φ ψ (rd v φ) (rd v ψ) (reads-exact v hz φ) (reads-exact v hz ψ) b)
reads-exact v hz (disj φ ψ) b = iff-trans (comb-ok _||_ (rd v φ) (rd v ψ) b) (bin-reads _||_ φ ψ (rd v φ) (rd v ψ) (reads-exact v hz φ) (reads-exact v hz ψ) b)
reads-exact v hz (imp φ ψ) b = iff-trans (comb-ok (λ a c → not a || c) (rd v φ) (rd v ψ) b) (bin-reads (λ a c → not a || c) φ ψ (rd v φ) (rd v ψ) (reads-exact v hz φ) (reads-exact v hz ψ) b)
reads-exact v hz (xor φ ψ) b = iff-trans (comb-ok _!=B_ (rd v φ) (rd v ψ) b) (bin-reads _!=B_ φ ψ (rd v φ) (rd v ψ) (reads-exact v hz φ) (reads-exact v hz ψ) b)
reads-exact v hz (xnor φ ψ) b = iff-trans (comb-ok _==B_ (rd v φ) (rd v ψ) b) (bin-reads _==B_ φ ψ (rd v φ) (rd v ψ) (reads-exact v hz φ) (reads-exact v hz ψ) b)

-- THE MODEL OF READS IS THE FORCED READING: under pure doubt, φ is true at every list of reads exactly when EARNED.
model-is-forced : (v : ℕ → V) → AllZ v → (φ : Fm) → earnedR v φ ↔ DirtyN (occ φ) (rval φ)
model-is-forced v hz φ = mk↔ fwd (λ hd → bwd hd (snd (rd v φ)) refl)
  where
  fwd : earnedR v φ → DirtyN (occ φ) (rval φ)
  fwd h s l = boolCase (rval φ s) (λ e → e)
    (λ e → ⊥-elim (true≢false (trans (sym (from (reads-exact v hz φ false) (s , l , e))) h)))
  bwd : DirtyN (occ φ) (rval φ) → (b : Bool) → snd (rd v φ) ≡ b → earnedR v φ
  bwd hd false e = e
  bwd hd true e with to (reads-exact v hz φ false) e
  ... | s , l , hs = ⊥-elim (true≢false (trans (sym (hd s l)) hs))

-- True at every list of reads ⇒ the decisive table grants T.
model-implies-decisive : (v : ℕ → V) → AllZ v → (φ : Fm) → DirtyN (occ φ) (rval φ) → evalF v φ ≡ T
model-implies-decisive v hz φ h = never-stricter v φ (from (model-is-forced v hz φ) h)

-- (p ∧ p) → p: three reads; true at every same-value and every flipping list, false at (T, T, F); not forced T;
-- the decisive table grants it.
p3 : Fm
p3 = imp (conj (atom 0) (atom 0)) (atom 0)

three-reads-in-ztl : (occ p3 ≡ 3) × StableN 3 (rval p3) × FlipN 3 (rval p3) × (rval p3 (true ∷ true ∷ false ∷ []) ≡ false) ×
  ¬ earnedR (λ _ → Z) p3 × (evalF (λ _ → Z) p3 ≡ T)
three-reads-in-ztl = refl , st , fl , refl , (λ ()) , refl
  where
  st : StableN 3 (rval p3)
  st true = refl
  st false = refl
  fl : FlipN 3 (rval p3)
  fl true = refl
  fl false = refl
