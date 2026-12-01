-- VR.Continuum.Spread — the binary spread: nodes are finite Bool-lists (performed segments), ordered by extension,
-- each covered by its two children; nodes are enumerable (encode/decode). Twin of
-- ../VR/VRCycle/VR/Continuum/Spread.lean.
-- ONE DEVIATION, stated: Lean's basic cover is an EQUATION of predicates, `U = children s`. In Agda an equation
-- between predicates is unusable without funext/propext — exactly what the propext line refuses — so the basic
-- cover here is POINTWISE equivalence, (c : List Bool) → U c ↔ children s c. Nothing downstream eliminates it
-- (BarSound goes through the BarInduction hypothesis), and cover-children holds as in Lean.
module VR.Continuum.Spread where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred
open import VR.Continuum.ListCore
open import VR.Topology.FormalTopology
open import VR.Topology.Operational

-- s refines t: t is a prefix of s.
nodeLe : List Bool → List Bool → Set
nodeLe s t = Σ (List Bool) (λ x → t ++ x ≡ s)

nodeLe-refl : (s : List Bool) → nodeLe s s
nodeLe-refl s = [] , append-nil' s

nodeLe-trans : (s t u : List Bool) → nodeLe s t → nodeLe t u → nodeLe s u
nodeLe-trans s t u (x , hx) (y , hy) = (y ++ x) , trans (sym (++-assoc u y x)) (trans (cong (_++ x) hy) hx)

children : List Bool → Pred (List Bool)
children s c = (c ≡ s ++ (false ∷ [])) ⊎ (c ≡ s ++ (true ∷ []))

spreadBasicCov : List Bool → Pred (List Bool) → Set
spreadBasicCov s U = (c : List Bool) → U c ↔ children s c

binarySpread : FormalTopology
binarySpread = ofPresentation (List Bool) nodeLe nodeLe-refl nodeLe-trans (λ s U → Lift₁ (spreadBasicCov s U))

IsBar : Pred (List Bool) → Set₁
IsBar B = FormalTopology.cov binarySpread [] B

-- Every node is covered by its two children.
cover-children : (s : List Bool) → FormalTopology.cov binarySpread s (children s)
cover-children s = basic (lift₁ (λ c → mk↔ (λ h → h) (λ h → h)))

cover-self : {s : List Bool} {U : Pred (List Bool)} → U s → FormalTopology.cov binarySpread s U
cover-self h = mem h

bar-root-self : FormalTopology.cov binarySpread [] ⟦ [] ⟧
bar-root-self = cover-self refl

-- Nodes are enumerable.
encodeNode : List Bool → ℕ
encodeNode [] = 0
encodeNode (false ∷ l) = suc (encodeNode l + encodeNode l)
encodeNode (true ∷ l) = suc (suc (encodeNode l + encodeNode l))

decodeAux : ℕ → ℕ → List Bool
decodeAux zero n = []
decodeAux (suc f) zero = []
decodeAux (suc f) (suc n) = snd (halve n) ∷ decodeAux f (fst (halve n))

decodeNode : ℕ → List Bool
decodeNode n = decodeAux n n

decodeAux-fuel : (f g n : ℕ) → n ≤ f → n ≤ g → decodeAux f n ≡ decodeAux g n
decodeAux-fuel zero zero zero _ _ = refl
decodeAux-fuel zero (suc g) zero _ _ = refl
decodeAux-fuel (suc f) zero zero _ _ = refl
decodeAux-fuel (suc f) (suc g) zero _ _ = refl
decodeAux-fuel (suc f) (suc g) (suc n) (s≤s hf) (s≤s hg) =
  cong (snd (halve n) ∷_) (decodeAux-fuel f g (fst (halve n)) (≤-trans (halve-fst-le n) hf) (≤-trans (halve-fst-le n) hg))

-- Round trip: decodeNode is a left inverse of encodeNode.
decodeNode-encodeNode : (l : List Bool) → decodeNode (encodeNode l) ≡ l
decodeNode-encodeNode [] = refl
decodeNode-encodeNode (false ∷ l) rewrite halve-double (encodeNode l) =
  cong (false ∷_) (trans (decodeAux-fuel (encodeNode l + encodeNode l) (encodeNode l) (encodeNode l) (≤-+-r (encodeNode l) (encodeNode l)) ≤-refl)
                         (decodeNode-encodeNode l))
decodeNode-encodeNode (true ∷ l) rewrite halve-double-succ (encodeNode l) =
  cong (true ∷_) (trans (decodeAux-fuel (suc (encodeNode l + encodeNode l)) (encodeNode l) (encodeNode l)
                           (≤-trans (≤-+-r (encodeNode l) (encodeNode l)) ≤-suc) ≤-refl)
                         (decodeNode-encodeNode l))

nodes-describable : IsDescribable {List Bool} univ
nodes-describable = record
  { enumerator = λ n → just (decodeNode n) ; enumerator-some-mem = λ n a _ → tt
  ; enumerator-surj = λ x _ → encodeNode x , cong just (decodeNode-encodeNode x) }
