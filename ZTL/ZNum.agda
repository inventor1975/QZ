-- ZTL.ZNum — arithmetic with marks: a quantity known only to an interval is read as every value in it; a comparison is
-- FORCED when it holds for every reading, and a forced comparison survives every narrowing (it is hereditary).
-- Twin of ../ZTL/lean/ZNum.lean (Logik2, 2026-11-28). Int is Prelude.Int's ℤ with its order _≤ℤ_ (Lean: Int.le);
-- endpoint-narrows takes transitivity as a hypothesis, as in Lean.
module ZTL.ZNum where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl)
open import Prelude.Int

record Iv : Set where
  constructor iv
  field
    lo hi : ℤ
open Iv

mem : Iv → ℤ → Set
mem i v = (lo i ≤ℤ v) × (v ≤ℤ hi i)

data Expr : Set where
  const : ℤ → Expr
  qty : ℕ → Expr
  add sub mul : Expr → Expr → Expr

Marking : Set
Marking = ℕ → Iv

data Reads (m : Marking) : Expr → ℤ → Set where
  rconst : {c : ℤ} → Reads m (const c) c
  rqty : {i : ℕ} {v : ℤ} → mem (m i) v → Reads m (qty i) v
  radd : {a b : Expr} {x y : ℤ} → Reads m a x → Reads m b y → Reads m (add a b) (x +ℤ y)
  rsub : {a b : Expr} {x y : ℤ} → Reads m a x → Reads m b y → Reads m (sub a b) (x -ℤ y)
  rmul : {a b : Expr} {x y : ℤ} → Reads m a x → Reads m b y → Reads m (mul a b) (x *ℤ y)

Narrows : Marking → Marking → Set
Narrows m' m = (i : ℕ) (v : ℤ) → mem (m' i) v → mem (m i) v

reads-mono : {m' m : Marking} → Narrows m' m → {e : Expr} {v : ℤ} → Reads m' e v → Reads m e v
reads-mono h rconst = rconst
reads-mono h (rqty hv) = rqty (h _ _ hv)
reads-mono h (radd ra rb) = radd (reads-mono h ra) (reads-mono h rb)
reads-mono h (rsub ra rb) = rsub (reads-mono h ra) (reads-mono h rb)
reads-mono h (rmul ra rb) = rmul (reads-mono h ra) (reads-mono h rb)

ForcedLE ForcedNotLE ForcedLT ForcedNotLT ForcedEQ ForcedNE : Marking → Expr → Expr → Set
ForcedLE m a b = (x y : ℤ) → Reads m a x → Reads m b y → x ≤ℤ y
ForcedNotLE m a b = (x y : ℤ) → Reads m a x → Reads m b y → y <ℤ x
ForcedLT m a b = (x y : ℤ) → Reads m a x → Reads m b y → x <ℤ y
ForcedNotLT m a b = (x y : ℤ) → Reads m a x → Reads m b y → y ≤ℤ x
ForcedEQ m a b = (x y : ℤ) → Reads m a x → Reads m b y → x ≡ y
ForcedNE m a b = (x y : ℤ) → Reads m a x → Reads m b y → ¬ (x ≡ y)

forcedLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedLE m a b → ForcedLE m' a b
forcedLE-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)
forcedNotLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNotLE m a b → ForcedNotLE m' a b
forcedNotLE-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)
forcedLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedLT m a b → ForcedLT m' a b
forcedLT-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)
forcedNotLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNotLT m a b → ForcedNotLT m' a b
forcedNotLT-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)
forcedEQ-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedEQ m a b → ForcedEQ m' a b
forcedEQ-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)
forcedNE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNE m a b → ForcedNE m' a b
forcedNE-hereditary h f x y ra rb = f x y (reads-mono h ra) (reads-mono h rb)

endpoint-narrows : {m' m : Marking} → ({a b c : ℤ} → a ≤ℤ b → b ≤ℤ c → a ≤ℤ c) →
                   ((i : ℕ) → (lo (m i) ≤ℤ lo (m' i)) × (hi (m' i) ≤ℤ hi (m i))) → Narrows m' m
endpoint-narrows htrans h i v hv = htrans (fst (h i)) (fst hv) , htrans (snd hv) (snd (h i))

narrows-trans : {m'' m' m : Marking} → Narrows m'' m' → Narrows m' m → Narrows m'' m
narrows-trans h1 h2 i v hv = h2 i v (h1 i v hv)

reads-exists : {m : Marking} → ((i : ℕ) → Σ ℤ (λ v → mem (m i) v)) → (e : Expr) → Σ ℤ (λ v → Reads m e v)
reads-exists wf (const c) = c , rconst
reads-exists wf (qty i) = fst (wf i) , rqty (snd (wf i))
reads-exists wf (add a b) = (fst (reads-exists wf a) +ℤ fst (reads-exists wf b)) , radd (snd (reads-exists wf a)) (snd (reads-exists wf b))
reads-exists wf (sub a b) = (fst (reads-exists wf a) -ℤ fst (reads-exists wf b)) , rsub (snd (reads-exists wf a)) (snd (reads-exists wf b))
reads-exists wf (mul a b) = (fst (reads-exists wf a) *ℤ fst (reads-exists wf b)) , rmul (snd (reads-exists wf a)) (snd (reads-exists wf b))

-- the same quantity read twice is read independently: q − q can be 9
nine-le-nine : 9 ≤ 9
nine-le-nine = ≤-refl

decorrelation-witness : Reads (λ _ → iv (pos 0) (pos 9)) (sub (qty 0) (qty 0)) (pos 9)
decorrelation-witness = rsub (rqty (+≤+ z≤n , +≤+ nine-le-nine)) (rqty (+≤+ z≤n , +≤+ z≤n))
