-- ZTL.ZCombine — combining evidence: two intervals meet as their intersection, an empty meet is an earned exclusion,
-- verifying a value is a meet with a point (and can conflict); and Zadeh's counterexample, read with ZDempster: Dempster's
-- rule says "certain" only because it discards the conflict, while keeping the conflict is not a proper mass.
-- Twin of ../ZTL/lean/ZCombine.lean (Logik2, 2026-11-28). Nat.ble is ble (below); Option is Maybe.
module ZTL.ZCombine where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-pred; suc≰; subst)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb)
open import ZTL.ZDempster using (Sub; focal; Mass; anyOn; allOk; verdict; bel; total; verdict-is-threshold)

record Iv : Set where
  constructor iv
  field
    lo hi : ℕ
open Iv

inIv : Iv → ℕ → Set
inIv a v = (lo a ≤ v) × (v ≤ hi a)

ble : ℕ → ℕ → Bool
ble zero _ = true
ble (suc _) zero = false
ble (suc a) (suc b) = ble a b

mx mn : ℕ → ℕ → ℕ
mx a b = if ble a b then b else a
mn a b = if ble a b then a else b

meet : Iv → Iv → Maybe Iv
meet a b = if ble (mx (lo a) (lo b)) (mn (hi a) (hi b)) then just (iv (mx (lo a) (lo b)) (mn (hi a) (hi b))) else nothing

le-of-ble : (a b : ℕ) → ble a b ≡ true → a ≤ b
le-of-ble zero b _ = z≤n
le-of-ble (suc _) zero ()
le-of-ble (suc a) (suc b) h = s≤s (le-of-ble a b h)

lt-of-ble-false : (a b : ℕ) → ble a b ≡ false → suc b ≤ a
lt-of-ble-false zero _ ()
lt-of-ble-false (suc _) zero _ = s≤s z≤n
lt-of-ble-false (suc a) (suc b) h = s≤s (lt-of-ble-false a b h)

ble-false-of-lt : (a b : ℕ) → suc b ≤ a → ble a b ≡ false
ble-false-of-lt zero _ ()
ble-false-of-lt (suc _) zero _ = refl
ble-false-of-lt (suc a) (suc b) (s≤s h) = ble-false-of-lt a b h

ble-true-of-le : (a b : ℕ) → a ≤ b → ble a b ≡ true
ble-true-of-le zero _ _ = refl
ble-true-of-le (suc a) zero ()
ble-true-of-le (suc a) (suc b) (s≤s h) = ble-true-of-le a b h

mx-le : (a b c : ℕ) → a ≤ c → b ≤ c → mx a b ≤ c
mx-le a b c ha hb with ble a b
... | true = hb
... | false = ha

le-mx-left : (a b : ℕ) → a ≤ mx a b
le-mx-left a b with ble a b | le-of-ble a b
... | true | f = f refl
... | false | _ = ≤-refl

le-mx-right : (a b : ℕ) → b ≤ mx a b
le-mx-right a b with ble a b | lt-of-ble-false a b
... | true | _ = ≤-refl
... | false | g = ≤-pred (g refl)

mn-le-left : (a b : ℕ) → mn a b ≤ a
mn-le-left a b with ble a b | lt-of-ble-false a b
... | true | _ = ≤-refl
... | false | g = ≤-pred (g refl)

mn-le-right : (a b : ℕ) → mn a b ≤ b
mn-le-right a b with ble a b | le-of-ble a b
... | true | f = f refl
... | false | _ = ≤-refl

le-mn : (a b c : ℕ) → c ≤ a → c ≤ b → c ≤ mn a b
le-mn a b c ha hb with ble a b
... | true = ha
... | false = hb

meet-shape : (a b c : Iv) → meet a b ≡ just c → iv (mx (lo a) (lo b)) (mn (hi a) (hi b)) ≡ c
meet-shape a b c h with ble (mx (lo a) (lo b)) (mn (hi a) (hi b))
... | true = just-inj h
... | false = ⊥-elim (nj h)
  where nj : ¬ (nothing ≡ just c)
        nj ()

meet-is-intersection : (a b c : Iv) → meet a b ≡ just c → (v : ℕ) → inIv c v ↔ (inIv a v × inIv b v)
meet-is-intersection a b c h v = subst (λ c' → inIv c' v ↔ (inIv a v × inIv b v)) (meet-shape a b c h) core
  where
  core : inIv (iv (mx (lo a) (lo b)) (mn (hi a) (hi b))) v ↔ (inIv a v × inIv b v)
  core = mk↔ (λ hh → (≤-trans (le-mx-left (lo a) (lo b)) (fst hh) , ≤-trans (snd hh) (mn-le-left (hi a) (hi b))) ,
                     (≤-trans (le-mx-right (lo a) (lo b)) (fst hh) , ≤-trans (snd hh) (mn-le-right (hi a) (hi b))))
             (λ hh → mx-le (lo a) (lo b) v (fst (fst hh)) (fst (snd hh)) , le-mn (hi a) (hi b) v (snd (fst hh)) (snd (snd hh)))

meet-none-lt : (a b : Iv) → meet a b ≡ nothing → suc (mn (hi a) (hi b)) ≤ mx (lo a) (lo b)
meet-none-lt a b h with ble (mx (lo a) (lo b)) (mn (hi a) (hi b)) | lt-of-ble-false (mx (lo a) (lo b)) (mn (hi a) (hi b))
... | true | _ = ⊥-elim (jn h)
  where jn : ¬ (just (iv (mx (lo a) (lo b)) (mn (hi a) (hi b))) ≡ nothing)
        jn ()
... | false | g = g refl

meet-none-is-earned : (a b : Iv) → meet a b ≡ nothing → (v : ℕ) → ¬ (inIv a v × inIv b v)
meet-none-is-earned a b h v ((ha1 , ha2) , (hb1 , hb2)) =
  suc≰ (≤-trans (meet-none-lt a b h) (≤-trans (mx-le (lo a) (lo b) v ha1 hb1) (le-mn (hi a) (hi b) v ha2 hb2)))

≤-antisym : {a b : ℕ} → a ≤ b → b ≤ a → a ≡ b
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s h) (s≤s g) = cong suc (≤-antisym h g)

verify-lo : (a : Iv) (v : ℕ) → inIv a v → mx (lo a) v ≡ v
verify-lo a v hv rewrite ble-true-of-le (lo a) v (fst hv) = refl

verify-hi : (a : Iv) (v : ℕ) → inIv a v → mn (hi a) v ≡ v
verify-hi a v hv with ble (hi a) v | le-of-ble (hi a) v
... | true | f = ≤-antisym (f refl) (snd hv)
... | false | _ = refl

verify-is-meet : (a : Iv) (v : ℕ) → inIv a v → meet a (iv v v) ≡ just (iv v v)
verify-is-meet a v hv rewrite verify-lo a v hv | verify-hi a v hv | ble-true-of-le v v ≤-refl = refl

verify-can-conflict : (a : Iv) (v : ℕ) → suc (hi a) ≤ v → meet a (iv v v) ≡ nothing
verify-can-conflict a v h
  rewrite ble-false-of-lt (mx (lo a) v) (mn (hi a) v) (≤-trans (s≤s (mn-le-left (hi a) v)) (≤-trans h (le-mx-right (lo a) v))) = refl

frame : List ℕ
frame = 0 ∷ 1 ∷ 2 ∷ []

tumour meningitis concussion emptySet : Sub
tumour n = eqb n 0
meningitis n = eqb n 1
concussion n = eqb n 2
emptySet _ = false

doc1 doc2 : Mass
doc1 = focal meningitis 99 ∷ focal tumour 1 ∷ []
doc2 = focal concussion 99 ∷ focal tumour 1 ∷ []

conflictWeight survivingWeight : ℕ
conflictWeight = 99 * 99 + 99 * 1 + 1 * 99
survivingWeight = 1 * 1

zadeh-arithmetic : (conflictWeight ≡ 9999) × (survivingWeight ≡ 1)
zadeh-arithmetic = refl , refl

dempsterKept : Mass
dempsterKept = focal tumour 1 ∷ []

dempsterKept-proper : allOk frame dempsterKept
dempsterKept-proper = (s≤s z≤n , refl) , tt

zadeh-dempster-says-certain : verdict frame tumour dempsterKept ≡ T
zadeh-dempster-says-certain = refl

zadeh-belief-is-full : bel frame tumour dempsterKept ≡ total dempsterKept
zadeh-belief-is-full = _↔_.to (fst (verdict-is-threshold frame tumour (focal tumour 1) [] dempsterKept-proper)) zadeh-dempster-says-certain

retained : Mass
retained = focal emptySet conflictWeight ∷ focal tumour survivingWeight ∷ []

zadeh-retained-is-improper : ¬ allOk frame retained
zadeh-retained-is-improper ((_ , ()) , _)

zadeh-two-readings : (verdict frame tumour dempsterKept ≡ T) × (conflictWeight ≡ 9999) × ¬ allOk frame retained
zadeh-two-readings = zadeh-dempster-says-certain , refl , zadeh-retained-is-improper
