-- Q.QZ1 — QZ theorem 1, on MO2, on the KERNEL'S OWN reading: what the smallest quantum lattice knows beyond the
-- kernel's strict verdict, and where it refutes what the kernel earns only IF STABLE.
-- Twin of ../ZTL/lean/QZ1.lean (rewritten 2026-12-13). Version 1 (2026-11-28) read the strict verdict through strong
-- Kleene (K, from Q.QZ2); the curator (2026-11-22 "only ZTL"; 2026-12-13: Kleene is not ZTL) — both Q.QZ2 and the
-- Kleene reading are gone. Every verdict here is ZTL.ZRead's: earnedR / refutedR (the dirty reading rd) and stableT
-- (one value per atom, every cleaning). MO2 is Q.MO2.mo2 (ZTL.QuantumWitness's Q), the lattice reading Q.Bridge's qe.
-- The run: a asked and answered yes (atom 0 marked T, element a), b not asked (atom 1 marked Z, element b); state a.
module Q.QZ1 where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
import ZTL.QuantumWitness as QW
open import Q.Bridge using (NLat; module Bridge)
open import Q.MO2 using (mo2)
open Bridge mo2

mk : ℕ → V
mk zero = T
mk (suc _) = Z

val : ℕ → QW.Q
val zero = QW.a
val (suc _) = QW.b

A B : Fm
A = atom 0
B = atom 1

-- the run agrees with the state a
run-a-yes : Agrees QW.a mk val
run-a-yes zero = (λ _ → refl) , (λ ())
run-a-yes (suc n) = (λ ()) , (λ ())

-- on MO2, the kernel's strict verdicts are the lattice's (Q.Bridge on mo2)
strict-sound : (s : QW.Q) (v : ℕ → V) (w : ℕ → QW.Q) → Agrees s v w → (φ : Fm) →
  (earnedR v φ → QW.leq s (qe w φ) ≡ true) × (refutedR v φ → QW.leq s (QW.neg (qe w φ)) ≡ true)
strict-sound s v w h φ = earned-sound s v w h φ , refuted-sound s v w h φ

-- in a cleaning of the run, a is true
a-clean : (c : ℕ → Bool) → cleans mk c → c 0 ≡ true
a-clean c hc with c 0 | hc 0
... | true | _ = refl
... | false | ()

-- The converse fails: the lattice refutes a ∧ b in the state a; the kernel neither earns nor refutes it.
converse-fails : QW.leq QW.a (QW.neg (qe val (conj A B))) ≡ true × ¬ earnedR mk (conj A B) × ¬ refutedR mk (conj A B)
converse-fails = refl , (λ ()) , (λ ())

stab1 : (c : ℕ → Bool) → cleans mk c → clEval c (disj (neg B) (conj A B)) ≡ true
stab1 c hc with c 0 | a-clean c hc | c 1
... | .true | refl | true = refl
... | .true | refl | false = refl

-- Where "true in every cleaning" is not the lattice's truth.
stable-is-not-lattice : stableT mk (disj (neg B) (conj A B)) × ¬ earnedR mk (disj (neg B) (conj A B)) ×
  qe val (disj (neg B) (conj A B)) ≡ QW.b' × ¬ (QW.leq QW.a QW.b' ≡ true) × ¬ (QW.leq QW.a (QW.neg QW.b') ≡ true)
stable-is-not-lattice = stab1 , (λ ()) , refl , (λ ()) , (λ ())

stab2 : (c : ℕ → Bool) → cleans mk c → clEval c (conj (disj (conj A B) (neg B)) A) ≡ true
stab2 c hc with c 0 | a-clean c hc | c 1
... | .true | refl | true = refl
... | .true | refl | false = refl

-- The lattice can REFUTE what every cleaning makes true.
stable-refuted-by-lattice : stableT mk (conj (disj (conj A B) (neg B)) A) ×
  ¬ earnedR mk (conj (disj (conj A B) (neg B)) A) × qe val (conj (disj (conj A B) (neg B)) A) ≡ QW.bot ×
  QW.leq QW.a (QW.neg (qe val (conj (disj (conj A B) (neg B)) A))) ≡ true
stable-refuted-by-lattice = stab2 , (λ ()) , refl , refl
