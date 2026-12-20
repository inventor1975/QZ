-- VR.Continuum.BarFree — full cover soundness of the binary spread, FREE (no bar induction).
-- Twin of ../VR/VRCycle/VR/Continuum/BarFree.lean (Logik2, 2026-12-17). After the locality repair (the postulated
-- local' removed from VR.Topology.FormalTopology the same day), soundness `IsBar B → every branch meets B` follows by
-- induction on the cover derivation: basic, mem, trans', ref-mono, meet (two meeting segments of one branch are
-- comparable — the longer lies below both; ≤-total' on ℕ, no LEM). Bar induction is needed only for COMPLETENESS.
-- Indices are written k + n here (Agda's + recurses on the left; Lean: n + k).
-- Prediction frozen before the Lean file: ZTL dilemmas/girard_ztl.PREDICTION.md, addendum 31 (4a5c745).
-- --safe --without-K, no postulates.
module VR.Continuum.BarFree where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Prelude.Pred
open import VR.Topology.FormalTopology
open import VR.Continuum.ListCore
open import VR.Continuum.Spread
open import VR.Continuum.Branch
open import VR.Continuum.Cover

≤-total' : (m n : ℕ) → (m ≤ n) ⊎ (n ≤ m)
≤-total' zero n = inl z≤n
≤-total' (suc m) zero = inr z≤n
≤-total' (suc m) (suc n) with ≤-total' m n
... | inl h = inl (s≤s h)
... | inr h = inr (s≤s h)

le-ex' : {m n : ℕ} → m ≤ n → Σ ℕ (λ k → n ≡ k + m)
le-ex' {zero} {n} z≤n = n , sym (+-zero n)
le-ex' {suc m} {suc n} (s≤s h) with le-ex' h
... | k , e = k , trans (cong suc e) (sym (+-suc k m))

length-take : (α : Branch) (n : ℕ) → length (take' α n) ≡ n
length-take α n = trans (length-map' α (range n)) (length-range' n)

take-prefix : (α : Branch) (n k : ℕ) → nodeLe (take' α (k + n)) (take' α n)
take-prefix α n zero = nodeLe-refl (take' α n)
take-prefix α n (suc k) with take-prefix α n k
... | x , hx = (x ++ (α (k + n) ∷ [])) ,
  trans (sym (++-assoc (take' α n) x (α (k + n) ∷ []))) (trans (cong (_++ (α (k + n) ∷ [])) hx) (sym (take-succ α (k + n))))

hd : List Bool → Bool → Bool
hd [] d = d
hd (h ∷ _) _ = h

tl : List Bool → List Bool
tl [] = []
tl (_ ∷ t) = t

append-eq-left : (l1 l2 r1 r2 : List Bool) → length l1 ≡ length l2 → l1 ++ r1 ≡ l2 ++ r2 → l1 ≡ l2
append-eq-left [] [] r1 r2 hl h = refl
append-eq-left [] (b ∷ bs) r1 r2 () h
append-eq-left (a ∷ as) [] r1 r2 () h
append-eq-left (a ∷ as) (b ∷ bs) r1 r2 hl h =
  trans (cong (_∷ as) (cong (λ l → hd l a) h))
    (cong (b ∷_) (append-eq-left as bs r1 r2 (cong pred hl) (cong tl h)))
  where
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n

through-prefix : (α : Branch) (s t : List Bool) → Through α s → nodeLe s t → Through α t
through-prefix α s t hs (x , hx) with take-prefix α (length t) (length x)
... | y , hy = append-eq-left (take' α (length t)) t y x (length-take α (length t)) (trans hy e1)
  where
  hl : length x + length t ≡ length s
  hl = trans (+-comm (length x) (length t)) (trans (sym (length-++ t x)) (cong length hx))
  e1 : take' α (length x + length t) ≡ t ++ x
  e1 = trans (cong (take' α) hl) (trans hs (sym hx))

BC : List Bool → Pred (List Bool) → Set₁
BC s U = Lift₁ (spreadBasicCov s U)

cov-sound-free : {s : List Bool} {U : Pred (List Bool)} → CoverGen nodeLe BC s U → (α : Branch) → Through α s → Meets α U
cov-sound-free {s} (basic (lift₁ hb)) α hα with through-meets-children α s hα
... | n , h = n , from (hb (take' α n)) h
cov-sound-free {s} {U} (mem hm) α hα = length s , subst U (sym hα) hm
cov-sound-free (trans' h1 h2) α hα with cov-sound-free h1 α hα
... | n , hn = cov-sound-free (h2 (take' α n) hn) α (cong (take' α) (length-take α n))
cov-sound-free {s} (ref-mono {a} {b} hab h) α hα = cov-sound-free h α (through-prefix α s b hα hab)
cov-sound-free (meet h1 h2) α hα with cov-sound-free h1 α hα | cov-sound-free h2 α hα
... | n , hn | m , hm with ≤-total' n m
... | inl hnm with le-ex' hnm
... | k , refl = (k + n) , (take' α n , hn , take' α (k + n) , hm , take-prefix α n k , nodeLe-refl (take' α (k + n)))
cov-sound-free (meet h1 h2) α hα | n , hn | m , hm | inr hmn with le-ex' hmn
... | k , refl = (k + m) , (take' α (k + m) , hn , take' α m , hm , nodeLe-refl (take' α (k + m)) , take-prefix α m k)

bar-sound-free : {B : Pred (List Bool)} → IsBar B → (α : Branch) → Meets α B
bar-sound-free hB α = cov-sound-free hB α refl
