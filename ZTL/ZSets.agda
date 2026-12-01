-- ZTL.ZSets — sets with dirty elements. Element equality is an atom (T/F for verified, Z with any mark); membership and
-- inclusion are zor / zand folds. A mark earns membership NOWHERE (not even in {itself}); a marked set does not fit
-- into itself (S ⊆ S and S = S fall); on mark-free lists ⊆ and = are reflexive — the inheritance boundary drawn exactly
-- at the mark. Cardinality is an interval: |{Z}| = [1,1] — cardinality without identity (forcedness: Collections.Card).
-- Twin of ../ZTL/lean/ZSets.lean (Lean's `example`s are named ex-… here).
module ZTL.ZSets where

open import Prelude.Base
open import Prelude.Nat using (_+_; min)
open import Prelude.List using (_++_)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb; eqb-refl)

data El : Set where
  v z : ℕ → El

-- The equality atom: mark identity is never earned (not even with itself).
eqAtom : El → El → V
eqAtom (v a) (v b) = if eqb a b then T else F
eqAtom (v _) (z _) = Z
eqAtom (z _) (v _) = Z
eqAtom (z _) (z _) = Z

-- Membership: an ∃-fold (a strict witness); inclusion: an ∀-fold.
memL : El → List El → V
memL x [] = F
memL x (e ∷ es) = zor (eqAtom x e) (memL x es)

subL : List El → List El → V
subL [] S₂ = T
subL (e ∷ es) S₂ = zand (memL e S₂) (subL es S₂)

seteq : List El → List El → V
seteq S₁ S₂ = zand (subL S₁ S₂) (subL S₂ S₁)

zandXF : (x : V) → zand x F ≡ F
zandXF T = refl
zandXF F = refl
zandXF Z = refl

zandFX : (y : V) → zand F y ≡ F
zandFX T = refl
zandFX F = refl
zandFX Z = refl

memL-classical : (x : El) (es : List El) → (memL x es ≡ T) ⊎ (memL x es ≡ F)
memL-classical x [] = inr refl
memL-classical x (e ∷ es) = lift2-classical _||_ (eqAtom x e) (memL x es)

-- THEOREM 1: a mark earns membership NOWHERE.
memZ : (i : ℕ) (es : List El) → memL (z i) es ≡ F
memZ i [] = refl
memZ i (e ∷ es) = trans (cong (zor (eqAtom (z i) e)) (memZ i es)) (zZ e)
  where
  zZ : (e : El) → zor (eqAtom (z i) e) F ≡ F
  zZ (v _) = refl
  zZ (z _) = refl

-- THEOREM 2: a marked set does not fit even into itself.
sub-marked-false : (i : ℕ) (pre S : List El) → subL (pre ++ (z i ∷ [])) S ≡ F
sub-marked-false i [] S = trans (cong (λ x → zand x T) (memZ i S)) refl
sub-marked-false i (e ∷ pre) S = trans (cong (zand (memL e S)) (sub-marked-false i pre S)) (zandXF (memL e S))

-- Corollary: reflexivity of set equality falls on marked sets.
seteq-self-marked : (i : ℕ) (pre : List El) → seteq (pre ++ (z i ∷ [])) (pre ++ (z i ∷ [])) ≡ F
seteq-self-marked i pre = trans (cong (λ x → zand x (subL (pre ++ (z i ∷ [])) (pre ++ (z i ∷ [])))) (sub-marked-false i pre (pre ++ (z i ∷ []))))
  (zandFX (subL (pre ++ (z i ∷ [])) (pre ++ (z i ∷ []))))

-- Concrete facts, by computation.
ex-merge-not-earned : seteq (z 1 ∷ z 1 ∷ []) (z 1 ∷ []) ≡ F
ex-merge-not-earned = refl
ex-mark-not-member-of-itself : memL (z 1) (z 1 ∷ []) ≡ F
ex-mark-not-member-of-itself = refl
ex-verified-member : memL (v 1) (v 1 ∷ v 2 ∷ z 7 ∷ []) ≡ T
ex-verified-member = refl
ex-verified-nonmember : memL (v 3) (v 1 ∷ v 2 ∷ z 7 ∷ []) ≡ F
ex-verified-nonmember = refl
ex-clean-refl : seteq (v 1 ∷ v 2 ∷ []) (v 1 ∷ v 2 ∷ []) ≡ T
ex-clean-refl = refl
ex-marked-refl-falls : seteq (v 1 ∷ v 2 ∷ z 7 ∷ []) (v 1 ∷ v 2 ∷ z 7 ∷ []) ≡ F
ex-marked-refl-falls = refl

-- Cardinality: an interval.
cardLo cardHi : ℕ → ℕ → ℕ
cardLo zero quar = min quar 1
cardLo (suc c) quar = suc c
cardHi core quar = core + quar

ex-card : ((cardLo 2 0 ≡ 2) × (cardHi 2 0 ≡ 2)) × ((cardLo 2 1 ≡ 2) × (cardHi 2 1 ≡ 3)) ×
          ((cardLo 0 1 ≡ 1) × (cardHi 0 1 ≡ 1)) × ((cardLo 0 2 ≡ 1) × (cardHi 0 2 ≡ 2))
ex-card = (refl , refl) , (refl , refl) , (refl , refl) , (refl , refl)

------------------------------------------------------------------------
-- C-extension: clean sets behave classically

cleanL : List El → Bool
cleanL [] = true
cleanL (v _ ∷ es) = cleanL es
cleanL (z _ ∷ es) = false

zorTX : (x : V) → zor T x ≡ T
zorTX T = refl
zorTX F = refl
zorTX Z = refl

zorXT : (x : V) → zor x T ≡ T
zorXT T = refl
zorXT F = refl
zorXT Z = refl

beqRefl : (n : ℕ) → eqb n n ≡ true
beqRefl = eqb-refl

eqAtom-refl-v : (a : ℕ) → eqAtom (v a) (v a) ≡ T
eqAtom-refl-v a rewrite eqb-refl a = refl

-- A verified element certifies its membership wherever it stands.
memL-self : (a : ℕ) (pre post : List El) → memL (v a) (pre ++ (v a ∷ post)) ≡ T
memL-self a [] post = trans (cong (λ x → zor x (memL (v a) post)) (eqAtom-refl-v a)) (zorTX (memL (v a) post))
memL-self a (e ∷ pre) post = trans (cong (zor (eqAtom (v a) e)) (memL-self a pre post)) (zorXT (eqAtom (v a) e))

append-cons-el : (pre : List El) (x : El) (S : List El) → (pre ++ (x ∷ [])) ++ S ≡ pre ++ (x ∷ S)
append-cons-el [] x S = refl
append-cons-el (e ∷ pre) x S = cong (e ∷_) (append-cons-el pre x S)

-- Reflexivity of inclusion on clean lists (with an accumulator).
subL-refl-aux : (S pre : List El) → cleanL S ≡ true → subL S (pre ++ S) ≡ T
subL-refl-aux [] pre _ = refl
subL-refl-aux (z i ∷ S) pre ()
subL-refl-aux (v a ∷ S) pre hc =
  cong₂ zand (memL-self a pre S) (trans (cong (subL S) (sym (append-cons-el pre (v a) S))) (subL-refl-aux S (pre ++ (v a ∷ [])) hc))

-- S ⊆ S and S = S hold on every clean list.
subL-refl-clean : (S : List El) → cleanL S ≡ true → subL S S ≡ T
subL-refl-clean S h = subL-refl-aux S [] h

seteq-refl-clean : (S : List El) → cleanL S ≡ true → seteq S S ≡ T
seteq-refl-clean S h = cong₂ zand (subL-refl-clean S h) (subL-refl-clean S h)
