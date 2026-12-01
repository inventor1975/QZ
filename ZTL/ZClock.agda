-- ZTL.ZClock — logical time: a tick of verification never takes a permit back; only revocation (expiry) can.
-- Twin of ../ZTL/lean/ZClock.lean (Logik2, 2026-11-28).
module ZTL.ZClock where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-refl)
open import ZTL.ZTime

expire : Marking → ℕ → Marking
expire m a n = if eqb n a then Z else m n

clock-tick-refines : {m : Marking} {d : ℕ} {v : V} → m d ≡ Z → Refines (verify m d v) m
clock-tick-refines {m} {d} {v} h = verify-refines {m} {d} {v} h

zand-Z-left-ne-T : (x : V) → ¬ (zand Z x ≡ T)
zand-Z-left-ne-T T ()
zand-Z-left-ne-T F ()
zand-Z-left-ne-T Z ()

open-window-blocks : {m : Marking} {d : ℕ} → m d ≡ Z → (ψ : Fm) → ¬ (evalF m (conj (atom d) ψ) ≡ T)
open-window-blocks {m} {d} h ψ e = zand-Z-left-ne-T (evalF m ψ) (trans (cong (λ x → zand x (evalF m ψ)) (sym h)) e)

verify-at : (m : Marking) (d : ℕ) (v : V) → verify m d v d ≡ v
verify-at m d v rewrite eqb-refl d = refl

closed-window-stays : {m m' : Marking} {d : ℕ} {v : V} → ¬ (v ≡ Z) → Refines m' (verify m d v) → m' d ≡ v
closed-window-stays {m} {m'} {d} {v} hv hr =
  trans (hr d (λ e → hv (trans (sym (verify-at m d v)) e))) (verify-at m d v)

run : Marking → List (ℕ × V) → Marking
run m [] = m
run m ((a , v) ∷ t) = run (verify m a v) t

Ticks : Marking → List (ℕ × V) → Set
Ticks _ [] = ⊤
Ticks m ((a , v) ∷ t) = (m a ≡ Z) × Ticks (verify m a v) t

run-refines : {m : Marking} {l : List (ℕ × V)} → Ticks m l → Refines (run m l) m
run-refines {m} {[]} _ = refines-refl m
run-refines {m} {(a , v) ∷ t} (ha , ht) =
  refines-trans {run (verify m a v) t} {verify m a v} {m} (run-refines {verify m a v} {t} ht) (verify-refines {m} {a} {v} ha)

permit-survives-clock : {φ : Fm} {m : Marking} {l : List (ℕ × V)} → Hereditary φ m → Ticks m l → evalF (run m l) φ ≡ evalF m φ
permit-survives-clock {φ} {m} {l} hH ht = hH (run m l) (run-refines {m} {l} ht)

only-revocation-takes-back : {φ : Fm} {m m' : Marking} → Hereditary φ m → ¬ (evalF m' φ ≡ evalF m φ) → ¬ Refines m' m
only-revocation-takes-back {φ} {m} {m'} hH hne hr = hne (hH m' hr)

revocation-breaks-hereditary : Hereditary (atom 0) (λ _ → T)
                             × ¬ (evalF (expire (λ _ → T) 0) (atom 0) ≡ evalF (λ _ → T) (atom 0))
                             × ¬ Refines (expire (λ _ → T) 0) (λ _ → T)
revocation-breaks-hereditary = grounded-hereditary {atom 0} {λ _ → T} (λ _ ()) , (λ ()) , (λ hr → ZT (hr 0 (λ ())))
  where ZT : ¬ (Z ≡ T)
        ZT ()
