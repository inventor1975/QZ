-- ZTL.EpochBoundary — the boundary theorem of epochs: an assertion survives every walk of verify/expire steps iff its
-- verdict is constant over all markings; hereditary is not epoch-blind (epochs matter).
-- Twin of ../ZTL/lean/EpochBoundary.lean (Logik2, 2026-11-28). Lean's file carries its own copy of V and Fm; here the
-- shared ZTL.Values / ZTL.Formula are used (identified: the same definitions). update by eqb (Lean: if n = a).
module ZTL.EpochBoundary where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; suc≰; ≤-split; ≤-+-r; ≤-+-l; subst)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (_≟V_)
open import ZTL.ContextClosure using (eqb; eqb-refl; eqb-true)
open import ZTL.LabelExact using (eqb-false)

Marking : Set
Marking = ℕ → V

occursB : ℕ → Fm → Bool
occursB n (atom k) = eqb n k
occursB n top = false
occursB n bot = false
occursB n (neg φ) = occursB n φ
occursB n (conj φ ψ) = occursB n φ || occursB n ψ
occursB n (disj φ ψ) = occursB n φ || occursB n ψ
occursB n (imp φ ψ) = occursB n φ || occursB n ψ
occursB n (xor φ ψ) = occursB n φ || occursB n ψ
occursB n (xnor φ ψ) = occursB n φ || occursB n ψ

or-true-elim : {a b : Bool} → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
or-true-elim {true} _ = inl refl
or-true-elim {false} h = inr h

or-intro-left : {a : Bool} (b : Bool) → a ≡ true → (a || b) ≡ true
or-intro-left b refl = refl

or-intro-right : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
or-intro-right true _ = refl
or-intro-right false h = h

evalF-congr-on : {m1 m2 : Marking} (φ : Fm) → ((n : ℕ) → occursB n φ ≡ true → m1 n ≡ m2 n) → evalF m1 φ ≡ evalF m2 φ
evalF-congr-on (atom k) h = h k (eqb-refl k)
evalF-congr-on top h = refl
evalF-congr-on bot h = refl
evalF-congr-on (neg φ) h = cong znot (evalF-congr-on φ h)
evalF-congr-on (conj φ ψ) h = cong₂ zand (evalF-congr-on φ (λ n hn → h n (or-intro-left (occursB n ψ) hn))) (evalF-congr-on ψ (λ n hn → h n (or-intro-right (occursB n φ) hn)))
evalF-congr-on (disj φ ψ) h = cong₂ zor (evalF-congr-on φ (λ n hn → h n (or-intro-left (occursB n ψ) hn))) (evalF-congr-on ψ (λ n hn → h n (or-intro-right (occursB n φ) hn)))
evalF-congr-on (imp φ ψ) h = cong₂ zimp (evalF-congr-on φ (λ n hn → h n (or-intro-left (occursB n ψ) hn))) (evalF-congr-on ψ (λ n hn → h n (or-intro-right (occursB n φ) hn)))
evalF-congr-on (xor φ ψ) h = cong₂ zxor (evalF-congr-on φ (λ n hn → h n (or-intro-left (occursB n ψ) hn))) (evalF-congr-on ψ (λ n hn → h n (or-intro-right (occursB n φ) hn)))
evalF-congr-on (xnor φ ψ) h = cong₂ zxnor (evalF-congr-on φ (λ n hn → h n (or-intro-left (occursB n ψ) hn))) (evalF-congr-on ψ (λ n hn → h n (or-intro-right (occursB n φ) hn)))

atomBound : Fm → ℕ
atomBound (atom n) = n
atomBound top = 0
atomBound bot = 0
atomBound (neg φ) = atomBound φ
atomBound (conj φ ψ) = atomBound φ + atomBound ψ
atomBound (disj φ ψ) = atomBound φ + atomBound ψ
atomBound (imp φ ψ) = atomBound φ + atomBound ψ
atomBound (xor φ ψ) = atomBound φ + atomBound ψ
atomBound (xnor φ ψ) = atomBound φ + atomBound ψ

two : {n : ℕ} (φ ψ : Fm) → (occursB n φ ≡ true → n ≤ atomBound φ) → (occursB n ψ ≡ true → n ≤ atomBound ψ) →
      (occursB n φ || occursB n ψ) ≡ true → n ≤ atomBound φ + atomBound ψ
two {n} φ ψ iφ iψ h with or-true-elim {occursB n φ} {occursB n ψ} h
... | inl hl = ≤-trans (iφ hl) (≤-+-r (atomBound φ) (atomBound ψ))
... | inr hr = ≤-trans (iψ hr) (≤-+-l (atomBound φ) (atomBound ψ))

occurs-le-bound : {n : ℕ} (φ : Fm) → occursB n φ ≡ true → n ≤ atomBound φ
occurs-le-bound {n} (atom k) h = subst (λ x → n ≤ x) (eqb-true n k h) ≤-refl
occurs-le-bound top ()
occurs-le-bound bot ()
occurs-le-bound (neg φ) h = occurs-le-bound φ h
occurs-le-bound (conj φ ψ) h = two φ ψ (occurs-le-bound φ) (occurs-le-bound ψ) h
occurs-le-bound (disj φ ψ) h = two φ ψ (occurs-le-bound φ) (occurs-le-bound ψ) h
occurs-le-bound (imp φ ψ) h = two φ ψ (occurs-le-bound φ) (occurs-le-bound ψ) h
occurs-le-bound (xor φ ψ) h = two φ ψ (occurs-le-bound φ) (occurs-le-bound ψ) h
occurs-le-bound (xnor φ ψ) h = two φ ψ (occurs-le-bound φ) (occurs-le-bound ψ) h

update : Marking → ℕ → V → Marking
update m a t n = if eqb n a then t else m n

data Step : Marking → Marking → Set where
  verify : (m : Marking) (a : ℕ) (t : V) → m a ≡ Z → ¬ (t ≡ Z) → Step m (update m a t)
  expire : (m : Marking) (a : ℕ) → ¬ (m a ≡ Z) → Step m (update m a Z)

data Reach : Marking → Marking → Set where
  rrefl : (m : Marking) → Reach m m
  tail : {m1 m2 m3 : Marking} → Reach m1 m2 → Step m2 m3 → Reach m1 m3

update-at : (m : Marking) (a : ℕ) (t : V) → update m a t a ≡ t
update-at m a t rewrite eqb-refl a = refl

update-ne : (m : Marking) {a n : ℕ} (t : V) → ¬ (n ≡ a) → update m a t n ≡ m n
update-ne m t h rewrite eqb-false h = refl

EpochBlind : Fm → Marking → Set
EpochBlind φ m = (m' : Marking) → Reach m m' → evalF m' φ ≡ evalF m φ

Refines : Marking → Marking → Set
Refines m' m = (n : ℕ) → ¬ (m n ≡ Z) → m' n ≡ m n

Hereditary : Fm → Marking → Set
Hereditary φ m = (m' : Marking) → Refines m' m → evalF m' φ ≡ evalF m φ

reach-trans : {m1 m2 m3 : Marking} → Reach m1 m2 → Reach m2 m3 → Reach m1 m3
reach-trans r (rrefl _) = r
reach-trans r (tail r2 s) = tail (reach-trans r r2) s

walk-one : (m : Marking) (a : ℕ) (t : V) →
           Σ Marking (λ mm → Reach m mm × (mm a ≡ t) × ((n : ℕ) → ¬ (n ≡ a) → mm n ≡ m n))
walk-one m a t with m a ≟V t | t ≟V Z | m a ≟V Z
... | yes h0 | _ | _ = m , rrefl m , h0 , (λ _ _ → refl)
... | no h0 | yes hz | _ =
  update m a Z , tail (rrefl m) (expire m a (λ hc → h0 (trans hc (sym hz)))) , trans (update-at m a Z) (sym hz) ,
  (λ n hn → update-ne m Z hn)
... | no h0 | no hz | yes hmz =
  update m a t , tail (rrefl m) (verify m a t hmz hz) , update-at m a t , (λ n hn → update-ne m t hn)
... | no h0 | no hz | no hmz =
  update (update m a Z) a t ,
  tail (tail (rrefl m) (expire m a hmz)) (verify (update m a Z) a t (update-at m a Z) hz) ,
  update-at (update m a Z) a t ,
  (λ n hn → trans (update-ne (update m a Z) t hn) (update-ne m Z hn))

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s h) = h

walk-below : (m target : Marking) (k : ℕ) → Σ Marking (λ mm → Reach m mm × ((n : ℕ) → suc n ≤ k → mm n ≡ target n))
walk-below m target zero = m , rrefl m , (λ n ())
walk-below m target (suc k) with walk-below m target k
... | mm , hr , hag with walk-one mm k (target k)
...   | mm2 , hr2 , hat , hkeep = mm2 , reach-trans hr hr2 , agree
  where
  agree : (n : ℕ) → suc n ≤ suc k → mm2 n ≡ target n
  agree n hn with ≤-split (unsuc hn)
  ... | inl refl = hat
  ... | inr hlt = trans (hkeep n (λ e → suc≰ (subst (λ x → suc x ≤ k) e hlt))) (hag n hlt)

blind-to-const : (φ : Fm) (m : Marking) → EpochBlind φ m → (m' : Marking) → evalF m' φ ≡ evalF m φ
blind-to-const φ m h m' with walk-below m m' (suc (atomBound φ))
... | mm , hr , hag = trans (sym (evalF-congr-on φ (λ n hn → hag n (s≤s (occurs-le-bound φ hn))))) (h mm hr)

epoch-boundary-iff : (φ : Fm) (m : Marking) → EpochBlind φ m ↔ ((m' : Marking) → evalF m' φ ≡ evalF m φ)
epoch-boundary-iff φ m = mk↔ (blind-to-const φ m) (λ h m' _ → h m')

epochs-matter : Σ Fm (λ φ → Σ Marking (λ m → Hereditary φ m × ¬ EpochBlind φ m))
epochs-matter = atom 0 , (λ _ → T) , her , notblind
  where
  her : Hereditary (atom 0) (λ _ → T)
  her m' href = href 0 (λ ())
  ZT : ¬ (Z ≡ T)
  ZT ()
  notblind : ¬ EpochBlind (atom 0) (λ _ → T)
  notblind h = ZT (h (update (λ _ → T) 0 Z) (tail (rrefl (λ _ → T)) (expire (λ _ → T) 0 (λ ()))))
