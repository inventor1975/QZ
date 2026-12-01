-- ZTL.ZNumCoherent — the coherent reading: one value per quantity for the whole expression (an assignment in the box).
-- It is hereditary like the independent reading of ZTL.ZNum, it is finer (q − q reads only 0), and a comparison forced
-- under the independent reading is forced under the coherent one.
-- Twin of ../ZTL/lean/ZNumCoherent.lean, namespace Coherent (Logik2, 2026-11-28).
module ZTL.ZNumCoherent where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; subst)
open import Prelude.Int
import ZTL.ZNum as N
open N using (Iv; iv; mem; Expr; const; qty; add; sub; mul; Marking; Reads; rconst; rqty; radd; rsub; rmul; Narrows)

Assign : Set
Assign = ℕ → ℤ

InBox : Marking → Assign → Set
InBox m a = (i : ℕ) → mem (m i) (a i)

eval : Assign → Expr → ℤ
eval a (const c) = c
eval a (qty i) = a i
eval a (add x y) = eval a x +ℤ eval a y
eval a (sub x y) = eval a x -ℤ eval a y
eval a (mul x y) = eval a x *ℤ eval a y

CReads : Marking → Expr → ℤ → Set
CReads m e v = Σ Assign (λ a → InBox m a × (eval a e ≡ v))

creads-mono : {m' m : Marking} → Narrows m' m → (e : Expr) (v : ℤ) → CReads m' e v → CReads m e v
creads-mono h e v (a , hin , hv) = a , (λ i → h i (a i) (hin i)) , hv

ForcedLE ForcedNotLE ForcedLT ForcedNotLT ForcedEQ ForcedNE : Marking → Expr → Expr → Set
ForcedLE m a b = (x y : ℤ) → CReads m a x → CReads m b y → x ≤ℤ y
ForcedNotLE m a b = (x y : ℤ) → CReads m a x → CReads m b y → y <ℤ x
ForcedLT m a b = (x y : ℤ) → CReads m a x → CReads m b y → x <ℤ y
ForcedNotLT m a b = (x y : ℤ) → CReads m a x → CReads m b y → y ≤ℤ x
ForcedEQ m a b = (x y : ℤ) → CReads m a x → CReads m b y → x ≡ y
ForcedNE m a b = (x y : ℤ) → CReads m a x → CReads m b y → ¬ (x ≡ y)

forcedLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedLE m a b → ForcedLE m' a b
forcedLE-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)
forcedNotLE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNotLE m a b → ForcedNotLE m' a b
forcedNotLE-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)
forcedLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedLT m a b → ForcedLT m' a b
forcedLT-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)
forcedNotLT-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNotLT m a b → ForcedNotLT m' a b
forcedNotLT-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)
forcedEQ-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedEQ m a b → ForcedEQ m' a b
forcedEQ-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)
forcedNE-hereditary : {m' m : Marking} {a b : Expr} → Narrows m' m → ForcedNE m a b → ForcedNE m' a b
forcedNE-hereditary {a = a} {b = b} h f x y ra rb = f x y (creads-mono h a x ra) (creads-mono h b y rb)

coherent-refines : {m : Marking} (e : Expr) (a : Assign) → InBox m a → Reads m e (eval a e)
coherent-refines (const c) a hin = rconst
coherent-refines (qty i) a hin = rqty (hin i)
coherent-refines (add x y) a hin = radd (coherent-refines x a hin) (coherent-refines y a hin)
coherent-refines (sub x y) a hin = rsub (coherent-refines x a hin) (coherent-refines y a hin)
coherent-refines (mul x y) a hin = rmul (coherent-refines x a hin) (coherent-refines y a hin)

forced-sample-implies-coherent : {m : Marking} {a b : Expr} → N.ForcedLE m a b → ForcedLE m a b
forced-sample-implies-coherent {m} {a} {b} f x y (p , hp , hx) (q , hq , hy) =
  subst (λ z → z ≤ℤ y) hx (subst (λ z → eval p a ≤ℤ z) hy (f (eval p a) (eval q b) (coherent-refines a p hp) (coherent-refines b q hq)))

⊖-self : (n : ℕ) → n ⊖ n ≡ pos 0
⊖-self zero = refl
⊖-self (suc n) = ⊖-self n

int-sub-self : (a : ℤ) → a -ℤ a ≡ pos 0
int-sub-self (pos zero) = refl
int-sub-self (pos (suc n)) = ⊖-self n
int-sub-self (negsuc n) = ⊖-self n

coherent-strictly-finer : ((v : ℤ) → CReads (λ _ → iv (pos 0) (pos 3)) (sub (qty 0) (qty 0)) v → v ≡ pos 0)
                        × Reads (λ _ → iv (pos 0) (pos 3)) (sub (qty 0) (qty 0)) (pos 3)
coherent-strictly-finer = (λ v c → trans (sym (snd (snd c))) (int-sub-self (fst c 0))) ,
                          rsub (rqty (+≤+ z≤n , +≤+ ≤-refl)) (rqty (+≤+ z≤n , +≤+ z≤n))
