-- VR.Continuum.Cover — one-step soundness of the spread cover for branches. Twin of ../VR/VRCycle/VR/Continuum/Cover.lean
-- (Branch.take_succ lives in VR.Continuum.Branch).
module VR.Continuum.Cover where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred
open import VR.Continuum.ListCore
open import VR.Continuum.Spread
open import VR.Continuum.Branch

child-of : (s x : List Bool) (b : Bool) → x ≡ s ++ (b ∷ []) → children s x
child-of s x false e = inl e
child-of s x true e = inr e

-- A branch through s meets the basic cover children s.
through-meets-children : (α : Branch) (s : List Bool) → Through α s → Meets α (children s)
through-meets-children α s h = suc (length s) ,
  child-of s (take' α (suc (length s))) (α (length s)) (trans (take-succ α (length s)) (cong (_++ (α (length s) ∷ [])) h))

Meets-mono : {α : Branch} {B B' : Pred (List Bool)} → B ⊆ B' → Meets α B → Meets α B'
Meets-mono hBB' (n , h) = n , hBB' h
