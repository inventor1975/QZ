-- ZTL.ZSequent — the sequent reading: cut, weakening, identity — admissible. The tableau engine read bottom-up is a
-- cut-free sequent calculus for the refutability judgment ⊢ S ("S is jointly unsatisfiable"); it is complete
-- (closes-iff); cut on a covering sign pair is sound; hence cut is admissible — semantic cut elimination over the
-- certified engine. Twin of ../ZTL/lean/ZSequent.lean (Lean's fuel `wsize ws + 1` is `suc (wsize ws)` here).
module ZTL.ZSequent where

open import Prelude.Base
open import Prelude.Nat
open import ZTL.Values
open import ZTL.Formula
open import ZTL.TableauCert

-- The signs T and N cover all values, and they are disjoint; F and P cover too.
signTN-total : (x : V) → (SignT x ≡ true) ⊎ (SignN x ≡ true)
signTN-total T = inl refl
signTN-total F = inr refl
signTN-total Z = inr refl

signTN-disjoint : (x : V) → ¬ ((SignT x ≡ true) × (SignN x ≡ true))
signTN-disjoint T (_ , ())
signTN-disjoint F (() , _)
signTN-disjoint Z (() , _)

signFP-total : (x : V) → (SignF x ≡ true) ⊎ (SignP x ≡ true)
signFP-total T = inr refl
signFP-total F = inl refl
signFP-total Z = inr refl

-- A satisfying valuation satisfies one of the two cut premises.
SAT-cut-split : {e : Env} {ws : List Node} (φ : Fm) → SAT e ws → SAT e ((SignT , φ) ∷ ws) ⊎ SAT e ((SignN , φ) ∷ ws)
SAT-cut-split φ (v , hOK , hs) with signTN-total (evalF v φ)
... | inl h = inl (v , hOK , h , hs)
... | inr h = inr (v , hOK , h , hs)

CL : Env → List Node → Set
CL e ws = closes (suc (wsize ws)) e ws ≡ true

-- CUT ADMISSIBILITY (semantic cut elimination): if both premises of the cut close, the conclusion closes.
cut-admissible : (e : Env) (ws : List Node) (φ : Fm) → ((n : ℕ) → sIsEmpty (e n) ≡ false) →
  CL e ((SignT , φ) ∷ ws) → CL e ((SignN , φ) ∷ ws) → CL e ws
cut-admissible e ws φ he h1 h2 = from (closes-iff _ e ws ≤-refl he) unsat
  where
  k1 = to (closes-iff _ e ((SignT , φ) ∷ ws) ≤-refl he) h1
  k2 = to (closes-iff _ e ((SignN , φ) ∷ ws) ≤-refl he) h2
  unsat : ¬ SAT e ws
  unsat hS with SAT-cut-split {e} {ws} φ hS
  ... | inl h = k1 h
  ... | inr h = k2 h

-- WEAKENING is admissible: a closed sequent stays closed under any extra signed formula.
weakening-admissible : (e : Env) (ws : List Node) (nd : Node) → ((n : ℕ) → sIsEmpty (e n) ≡ false) →
  CL e ws → CL e (nd ∷ ws)
weakening-admissible e ws nd he h =
  from (closes-iff _ e (nd ∷ ws) ≤-refl he) (λ s → to (closes-iff _ e ws ≤-refl he) h (fst s , fst (snd s) , snd (snd (snd s))))

-- IDENTITY: the sequent {T:φ, N:φ} is always derivable.
identity-refutable : (e : Env) (φ : Fm) → ((n : ℕ) → sIsEmpty (e n) ≡ false) → CL e ((SignT , φ) ∷ (SignN , φ) ∷ [])
identity-refutable e φ he =
  from (closes-iff _ e ((SignT , φ) ∷ (SignN , φ) ∷ []) ≤-refl he) (λ s → signTN-disjoint (evalF (fst s) φ) (fst (snd (snd s)) , fst (snd (snd (snd s)))))
