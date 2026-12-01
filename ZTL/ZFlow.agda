-- ZTL.ZFlow — information flow: Denning's two-level lattice, the taint of Perl (which launders by a regex capture) and
-- ZTL's (which does not), and the one place ZTL is finer than Denning: 0 · mark is forced 0, so it flows LOW.
-- Twin of ../ZTL/lean/ZFlow.lean (Logik2, 2026-11-28). Lean's `decide` over Lvl: one clause per case, refl.
-- decide (a = 0) is ZNaN's isZero.
module ZTL.ZFlow where

open import Prelude.Base
open import Prelude.Int
open import ZTL.Values
import ZTL.ZSets as S
open import ZTL.ZExped using (taint)
open import ZTL.ZTaint using (taints; no-laundering)
open import ZTL.ZNaN using (ZQ; val; mark; zadd; zsub; zmul; isZero)
open import ZTL.TableauCert using (SignT)

data Lvl : Set where
  L H : Lvl

join : Lvl → Lvl → Lvl
join L L = L
join L H = H
join H L = H
join H H = H

le : Lvl → Lvl → Bool
le L L = true
le L H = true
le H L = false
le H H = true

flowOK : Lvl → Lvl → Bool
flowOK a b = le a b

join-comm : (a b : Lvl) → join a b ≡ join b a
join-comm L L = refl
join-comm L H = refl
join-comm H L = refl
join-comm H H = refl

join-assoc : (a b c : Lvl) → join (join a b) c ≡ join a (join b c)
join-assoc L L L = refl
join-assoc L L H = refl
join-assoc L H L = refl
join-assoc L H H = refl
join-assoc H L L = refl
join-assoc H L H = refl
join-assoc H H L = refl
join-assoc H H H = refl

join-idem : (a : Lvl) → join a a ≡ a
join-idem L = refl
join-idem H = refl

join-lub : (a b c : Lvl) → le (join a b) c ≡ (le a c && le b c)
join-lub L L L = refl
join-lub L L H = refl
join-lub L H L = refl
join-lub L H H = refl
join-lub H L L = refl
join-lub H L H = refl
join-lub H H L = refl
join-lub H H H = refl

join-absorbs-H : (a : Lvl) → (join a H ≡ H) × (join H a ≡ H)
join-absorbs-H L = refl , refl
join-absorbs-H H = refl , refl

data Datum : Set where
  clean dirty : ℕ → Datum

lvlP : Datum → Lvl
lvlP (clean _) = L
lvlP (dirty _) = H

payload : Datum → ℕ
payload (clean n) = n
payload (dirty n) = n

perlOp : (ℕ → ℕ → ℕ) → Datum → Datum → Datum
perlOp f (clean a) (clean b) = clean (f a b)
perlOp f (clean a) (dirty b) = dirty (f a b)
perlOp f (dirty a) (clean b) = dirty (f a b)
perlOp f (dirty a) (dirty b) = dirty (f a b)

perlSink : Datum → Bool
perlSink (clean _) = true
perlSink (dirty _) = false

regexCapture : Datum → Datum
regexCapture (clean n) = clean n
regexCapture (dirty n) = clean n

lvl-perlOp : (f : ℕ → ℕ → ℕ) (x y : Datum) → lvlP (perlOp f x y) ≡ join (lvlP x) (lvlP y)
lvl-perlOp f (clean _) (clean _) = refl
lvl-perlOp f (clean _) (dirty _) = refl
lvl-perlOp f (dirty _) (clean _) = refl
lvl-perlOp f (dirty _) (dirty _) = refl

perlSink-flow : (x : Datum) → perlSink x ≡ flowOK (lvlP x) L
perlSink-flow (clean _) = refl
perlSink-flow (dirty _) = refl

perl-launders : (n : ℕ) → (lvlP (regexCapture (dirty n)) ≡ L) × (payload (regexCapture (dirty n)) ≡ payload (dirty n))
              × (le (lvlP (dirty n)) (lvlP (regexCapture (dirty n))) ≡ false)
perl-launders n = refl , refl , refl

lvlE : S.El → Lvl
lvlE (S.v _) = L
lvlE (S.z _) = H

lvlQ : ZQ → Lvl
lvlQ (val _) = L
lvlQ mark = H

lvl-taint : (f : ℕ → ℕ) (x : S.El) → lvlE (taint f x) ≡ join (lvlE x) L
lvl-taint f (S.v _) = refl
lvl-taint f (S.z _) = refl

lvl-zadd : (x y : ZQ) → lvlQ (zadd x y) ≡ join (lvlQ x) (lvlQ y)
lvl-zadd (val _) (val _) = refl
lvl-zadd (val _) mark = refl
lvl-zadd mark (val _) = refl
lvl-zadd mark mark = refl

lvl-zsub : (x y : ZQ) → lvlQ (zsub x y) ≡ join (lvlQ x) (lvlQ y)
lvl-zsub (val _) (val _) = refl
lvl-zsub (val _) mark = refl
lvl-zsub mark (val _) = refl
lvl-zsub mark mark = refl

isVer : S.El → V
isVer (S.v _) = T
isVer (S.z _) = Z

sink-signT : (x : S.El) → flowOK (lvlE x) L ≡ SignT (isVer x)
sink-signT (S.v _) = refl
sink-signT (S.z _) = refl

ztl-no-laundering : (fs : List (ℕ → ℕ)) (i : ℕ) → lvlE (taints fs (S.z i)) ≡ H
ztl-no-laundering fs i with no-laundering fs i
... | j , hj = cong lvlE hj

ztl-clears-forced : lvlQ (zmul (val (pos 0)) mark) ≡ L
ztl-clears-forced = refl

zero-forced : (n : ℤ) → pos 0 *ℤ n ≡ pos 0
zero-forced (pos m) = refl
zero-forced (negsuc m) = refl

denning-overtaints-forced : (join (lvlQ (val (pos 0))) (lvlQ mark) ≡ H) × (lvlQ (zmul (val (pos 0)) mark) ≡ L)
denning-overtaints-forced = refl , refl

lvl-zmul-nonzero : (a : ℤ) → isZero a ≡ false → lvlQ (zmul (val a) mark) ≡ join (lvlQ (val a)) (lvlQ mark)
lvl-zmul-nonzero a h rewrite h = refl

lvl-zmul-vals : (a b : ℤ) → lvlQ (zmul (val a) (val b)) ≡ join (lvlQ (val a)) (lvlQ (val b))
lvl-zmul-vals a b = refl
