-- ZTL.ZTime — the temporal layer: ZTL's only clock is verification (one tick = one act resolving a mark Z into an
-- earned value); a moment is a marking, the future the tree of refinements. Three laws, structural (every formula,
-- marking, tick): (1) a hereditary verdict survives any tick with its grade; (2) a fully verified marking is
-- hereditary (the arrow of logical time); (3) hereditary ⟹ sound. Then SENTENCES: a system of rows whose ground is a
-- formula over rows; when no ending is admissible the credit is UNREDEEMABLE and stays so under every tick (Law 4);
-- relativising soundness to admissible endings is a TRAP (it vacuously promotes the liar); the U rung stated
-- positively (Flippable) and its false promise (flip-only-where-forbidden). The liar admits no ending; a grounded
-- system does. The strict ladder U → S → H realised by a witness (the birth-grade conjecture refuted).
-- Twin of ../ZTL/lean/ZTime.lean (which is self-contained; here the one ZTL kernel is reused: same V, lifts, Fm).
module ZTL.ZTime where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

Marking : Set
Marking = ℕ → V

-- m' refines m: all earned ground is kept; only marks may resolve.
Refines : Marking → Marking → Set
Refines m' m = (n : ℕ) → ¬ (m n ≡ Z) → m' n ≡ m n

refines-refl : (m : Marking) → Refines m m
refines-refl m _ _ = refl

refines-trans : {m₂ m₁ m : Marking} → Refines m₂ m₁ → Refines m₁ m → Refines m₂ m
refines-trans {m₂} {m₁} {m} h₂ h₁ n hn = trans (h₂ n (λ z → hn (trans (sym (h₁ n hn)) z))) (h₁ n hn)

-- The tick of logical time: one act of verification at atom a.
verify : Marking → ℕ → V → Marking
verify m a v n = if eqb n a then v else m n

-- A tick is a refinement — verification never overwrites earned ground.
verify-refines : {m : Marking} {a : ℕ} {v : V} → m a ≡ Z → Refines (verify m a v) m
verify-refines {m} {a} {v} h n hn = go (eqb n a) refl
  where
  go : (b : Bool) → eqb n a ≡ b → verify m a v n ≡ m n
  go true e = ⊥-elim (hn (trans (cong m (eqb-true n a e)) h))
  go false e rewrite e = refl

-- HEREDITARY: the verdict is invariant under every refinement.
Hereditary : Fm → Marking → Set
Hereditary φ m = (m' : Marking) → Refines m' m → evalF m' φ ≡ evalF m φ

-- A completion: a refinement with no marks left (an ending of time).
Completion : Marking → Marking → Set
Completion c m = Refines c m × ((n : ℕ) → ¬ (c n ≡ Z))

-- SOUND: all completions agree with the verdict.
Sound : Fm → Marking → Set
Sound φ m = (c : Marking) → Completion c m → evalF c φ ≡ evalF m φ

-- Law 1: a hereditary verdict survives any tick, value and grade both.
hereditary-absorbing : {φ : Fm} {m : Marking} {a : ℕ} {v : V} → Hereditary φ m → m a ≡ Z →
  (evalF (verify m a v) φ ≡ evalF m φ) × Hereditary φ (verify m a v)
hereditary-absorbing {φ} {m} {a} {v} hH ha =
  hH _ hr , (λ m'' h'' → trans (hH _ (refines-trans h'' hr)) (sym (hH _ hr)))
  where
  hr : Refines (verify m a v) m
  hr = verify-refines ha

-- Law 2: every completed verification path ends hereditary.
grounded-hereditary : {φ : Fm} {m : Marking} → ((n : ℕ) → ¬ (m n ≡ Z)) → Hereditary φ m
grounded-hereditary {φ} hg m' hr = evalF-congr (λ n → hr n (hg n)) φ

-- Law 3: hereditary ⟹ sound.
hereditary-sound : {φ : Fm} {m : Marking} → Hereditary φ m → Sound φ m
hereditary-sound hH c hc = hH c (fst hc)

------------------------------------------------------------------------
-- The system: sentences, not only marks

System : Set
System = ℕ → Maybe Fm

-- ADMISSIBLE: every defined name carries exactly the value of its own sentence.
Admissible : System → Marking → Set
Admissible S m = (n : ℕ) (φ : Fm) → S n ≡ just φ → m n ≡ evalF m φ

-- COMPLETABLE: some ending of time is admissible.
Completable : System → Marking → Set
Completable S m = Σ Marking (λ c → Completion c m × Admissible S c)

-- The unredeemable credit.
credit-never-redeemed : {S : System} {m : Marking} → ¬ Completable S m → {c : Marking} → Completion c m → ¬ Admissible S c
credit-never-redeemed h {c} hc ha = h (c , hc , ha)

-- Law 4: unredeemability is absorbing.
not-completable-persists : {S : System} {m m' : Marking} → Refines m' m → ¬ Completable S m → ¬ Completable S m'
not-completable-persists hr h (c , (hcr , hcz) , ha) = h (c , (refines-trans hcr hr , hcz) , ha)

znot-no-fixed-point : (v : V) → ¬ (znot v ≡ v)
znot-no-fixed-point T ()
znot-no-fixed-point F ()
znot-no-fixed-point Z ()

-- Sound RELATIVE to a system — and why it is a trap.
SoundIn : System → Fm → Marking → Set
SoundIn S φ m = (c : Marking) → Completion c m → Admissible S c → evalF c φ ≡ evalF m φ

-- THE TRAP: with no admissible ending, EVERY formula is sound-in-the-system — vacuously.
vacuous-soundness : {S : System} {m : Marking} → ¬ Completable S m → (φ : Fm) → SoundIn S φ m
vacuous-soundness h φ c hc ha = ⊥-elim (h (c , hc , ha))

-- The U rung, stated POSITIVELY: some ending disagrees with the verdict.
Flippable : Fm → Marking → Set
Flippable φ m = Σ Marking (λ c → Completion c m × ¬ (evalF c φ ≡ evalF m φ))

flippable-not-sound : {φ : Fm} {m : Marking} → Flippable φ m → ¬ Sound φ m
flippable-not-sound (c , hc , hne) hs = hne (hs c hc)

-- THE MISSING LINK: when the system admits no ending, the promised flip lies only where the sentences forbid.
flip-only-where-forbidden : {S : System} {φ : Fm} {m : Marking} → ¬ Completable S m → Flippable φ m →
  Σ Marking (λ c → Completion c m × ¬ (evalF c φ ≡ evalF m φ) × ¬ Admissible S c)
flip-only-where-forbidden h (c , hc , hne) = c , hc , hne , credit-never-redeemed h hc

-- The liar as a system: row 0 says "row 0 is false".
liarSys : System
liarSys zero = just (neg (atom 0))
liarSys (suc _) = nothing

-- The liar admits no ending, from any marking.
liar-not-completable : (m : Marking) → ¬ Completable liarSys m
liar-not-completable m (c , _ , ha) = znot-no-fixed-point (c 0) (sym (ha 0 (neg (atom 0)) refl))

-- A grounded system: row 0 says "true".
groundedSys : System
groundedSys zero = just top
groundedSys (suc _) = nothing

-- A grounded system DOES admit an ending.
grounded-completable : (m : Marking) → ((n : ℕ) → m n ≡ Z) → Completable groundedSys m
grounded-completable m hm = (λ _ → T) , ((λ n hn → ⊥-elim (hn (hm n))) , (λ n ())) , adm
  where
  adm : Admissible groundedSys (λ _ → T)
  adm zero .top refl = refl
  adm (suc _) φ ()

------------------------------------------------------------------------
-- The witness: sound IS earned (the refutation)

module Witness where
  ref1 comp1 : V → List V
  ref1 T = T ∷ []
  ref1 F = F ∷ []
  ref1 Z = Z ∷ T ∷ F ∷ []
  comp1 T = T ∷ []
  comp1 F = F ∷ []
  comp1 Z = T ∷ F ∷ []

  -- The selector over the insured cell: φ = (a ∧ (¬¬p ∨ (q ∨ ¬q))) ∨ (¬a ∧ p).
  eval3 : V → V → V → V
  eval3 a p q = zor (zand a (zor (znot (znot p)) (zor q (znot q)))) (zand (znot a) p)

  hered3 sound3 : V → V → V → Bool
  hered3 a p q = all (λ a' → all (λ p' → all (λ q' → eval3 a' p' q' ==V eval3 a p q) (ref1 q)) (ref1 p)) (ref1 a)
  sound3 a p q = all (λ a' → all (λ p' → all (λ q' → eval3 a' p' q' ==V eval3 a p q) (comp1 q)) (comp1 p)) (comp1 a)

  -- THE STRICT LADDER, rung by rung — and the entry into sound.
  strict-ladder : ((sound3 Z Z Z ≡ false) × (hered3 Z Z Z ≡ false)) × ((sound3 T Z Z ≡ true) × (hered3 T Z Z ≡ false)) × (hered3 T T Z ≡ true)
  strict-ladder = (refl , refl) , (refl , refl) , refl
