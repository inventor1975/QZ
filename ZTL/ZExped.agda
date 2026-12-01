-- ZTL.ZExped — the expedition facts: streams never earn equality (Cantor's diagonal is never a member), a tainted
-- injectivity certificate is F, the mark's self-identity is not earned, the atom thresholds, and Russell's nine facts
-- grounded by the certified lfp.
-- Twin of ../ZTL/lean/ZExped.lean (Logik2, 2026-11-28). x t = y t is eqb; Nat < is ltB (ZTL.ZBackward).
-- NOT PORTED: the Int-interval block (Iv, addI, subI, ltAtomI, eqAtomI) — definitions with examples only, no theorem.
-- ZGround and ZSets are imported qualified: their constructors t f n / v z would capture variable names.
module ZTL.ZExped where

open import Prelude.Base
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-pred; suc≰; ≤-split; subst)
open import Prelude.List using (length)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide)
open import ZTL.ContextClosure using (eqb; eqb-refl; eqb-true)
open import ZTL.LabelExact using (eqb-false)
open import ZTL.ZBackward using (ltB)
import ZTL.ZSets as S
import ZTL.ZGround as G
open import ZTL.TableauCert using (tproves)

Str : Set
Str = ℕ → ℕ

eqStream : Str → Str → ℕ → V
eqStream x y zero = Z
eqStream x y (suc k) = if eqb (x k) (y k) then eqStream x y k else F

eqStream-never-T : (x y : Str) (k : ℕ) → ¬ (eqStream x y k ≡ T)
eqStream-never-T x y zero ()
eqStream-never-T x y (suc k) with eqb (x k) (y k)
... | true = eqStream-never-T x y k
... | false = λ ()

eqStream-self : (x : Str) (k : ℕ) → eqStream x x k ≡ Z
eqStream-self x zero = refl
eqStream-self x (suc k) rewrite eqb-refl (x k) = eqStream-self x k

eqStream-F-mono : (x y : Str) (k : ℕ) → eqStream x y k ≡ F → eqStream x y (suc k) ≡ F
eqStream-F-mono x y k hf with eqb (x k) (y k)
... | true = hf
... | false = refl

unsuc : {a b : ℕ} → suc a ≤ suc b → a ≤ b
unsuc (s≤s h) = h

eqStream-F-persist : (x y : Str) (u k : ℕ) → k ≤ u → eqStream x y k ≡ F → eqStream x y u ≡ F
eqStream-F-persist x y zero zero z≤n hf = hf
eqStream-F-persist x y (suc u) k h hf with ≤-split h
... | inl refl = hf
... | inr hlt = eqStream-F-mono x y u (eqStream-F-persist x y u k (unsuc hlt) hf)

eqStream-apart : (x y : Str) (k i : ℕ) → suc i ≤ k → ¬ (x i ≡ y i) → eqStream x y k ≡ F
eqStream-apart x y zero i () hne
eqStream-apart x y (suc k) i hi hne with eqb (x k) (y k) | eqb-true (x k) (y k)
... | false | _ = refl
... | true | et with ≤-split (unsuc hi)
...   | inl refl = ⊥-elim (hne (et refl))
...   | inr hlt = eqStream-apart x y k i hlt hne

nthS : List Str → ℕ → Str
nthS [] _ = λ _ → 0
nthS (x ∷ _) zero = x
nthS (_ ∷ r) (suc k) = nthS r k

diag : List Str → Str
diag reg i = suc (nthS reg i i)

memIdx : Str → List Str → ℕ → ℕ → V
memIdx x reg k zero = F
memIdx x reg k (suc j) = zor (eqStream x (nthS reg j) k) (memIdx x reg k j)

zor-no-T : (a b : V) → ¬ (a ≡ T) → ¬ (b ≡ T) → ¬ (zor a b ≡ T)
zor-no-T = decide

mem-never-T : (x : Str) (reg : List Str) (k j : ℕ) → ¬ (memIdx x reg k j ≡ T)
mem-never-T x reg k zero ()
mem-never-T x reg k (suc j) = zor-no-T _ _ (eqStream-never-T x (nthS reg j) k) (mem-never-T x reg k j)

suc-ne-self : (m : ℕ) → ¬ (suc m ≡ m)
suc-ne-self zero ()
suc-ne-self (suc m) e = suc-ne-self m (suc-inj e)

diag-not-member : (reg : List Str) (k : ℕ) → length reg ≤ k → (j : ℕ) → j ≤ length reg → memIdx (diag reg) reg k j ≡ F
diag-not-member reg k ht zero _ = refl
diag-not-member reg k ht (suc j) hj =
  cong₂ zor (eqStream-apart (diag reg) (nthS reg j) k j (≤-trans hj ht) (suc-ne-self (nthS reg j j)))
            (diag-not-member reg k ht j (≤-pred hj))

taint : (ℕ → ℕ) → S.El → S.El
taint f (S.v n) = S.v (f n)
taint f (S.z i) = S.z (suc i)

eqAtom-z-right : (x : S.El) (i : ℕ) → S.eqAtom x (S.z i) ≡ Z
eqAtom-z-right (S.v _) i = refl
eqAtom-z-right (S.z _) i = refl

injFold : (S.El → S.El) → List (S.El × S.El) → V
injFold f [] = T
injFold f ((a , b) ∷ r) = zand (zimp (S.eqAtom (f a) (f b)) (S.eqAtom a b)) (injFold f r)

inj-cert-marked : (f : ℕ → ℕ) (a : S.El) (i : ℕ) (r : List (S.El × S.El)) → injFold (taint f) ((a , S.z i) ∷ r) ≡ F
inj-cert-marked f a i r =
  trans (cong (λ q → zand (zimp q (S.eqAtom a (S.z i))) (injFold (taint f) r)) (eqAtom-z-right (taint f a) (suc i)))
        (trans (cong (λ q → zand (zimp Z q) (injFold (taint f) r)) (eqAtom-z-right a i)) (S.zandFX (injFold (taint f) r)))

_ : injFold (taint (λ k → k)) ((S.v 1 , S.v 2) ∷ []) ≡ T
_ = refl
_ : injFold (taint (λ k → k)) ((S.v 1 , S.z 7) ∷ []) ≡ F
_ = refl

record IvN : Set where
  constructor ivn
  field
    lo hi : ℕ
open IvN

eqAtomN : IvN → IvN → V
eqAtomN x y = if (ltB (hi x) (lo y) || ltB (hi y) (lo x)) then F
              else (if (eqb (lo x) (hi x) && (eqb (lo x) (lo y) && eqb (lo y) (hi y))) then T else Z)

ltB-false-of-le : {a b : ℕ} → b ≤ a → ltB a b ≡ false
ltB-false-of-le z≤n = refl
ltB-false-of-le (s≤s h) = ltB-false-of-le h

mark-self-not-earned : (l h : ℕ) → suc l ≤ h → eqAtomN (ivn l h) (ivn l h) ≡ Z
mark-self-not-earned l h p rewrite ltB-false-of-le (≤-pred p) | eqb-false {l} {h} (λ e → suc≰ (subst (λ x → suc l ≤ x) (sym e) p)) = refl

dsV : ℕ → ℕ → ℕ → V
dsV bel pl total = if eqb bel total then T else (if eqb pl 0 then F else Z)

_ : dsV 2 2 2 ≡ T
_ = refl
_ : dsV 1 2 2 ≡ Z
_ = refl
_ : dsV 0 1 2 ≡ Z
_ = refl
_ : dsV 0 0 2 ≡ F
_ = refl

anyB : {A : Set} → (A → Bool) → List A → Bool
anyB p [] = false
anyB p (x ∷ xs) = p x || anyB p xs

boxA diaA : V → Bool
boxA x = all (λ b → b) (subs x)
diaA x = anyB (λ b → b) (subs x)

atom-thresholds : (x : V) → ((x ≡ T) ↔ (boxA x ≡ true)) × ((x ≡ F) ↔ (diaA x ≡ false)) × ((x ≡ Z) ↔ ((boxA x ≡ false) × (diaA x ≡ true)))
atom-thresholds = decide

box-dia-duality : (x : V) → diaA x ≡ not (all (λ b → not b) (subs x))
box-dia-duality = decide

supDN : V → V
supDN x = if all (λ b → not (not b)) (subs x) then T else (if anyB (λ b → not (not b)) (subs x) then Z else F)

ladder-vs-global : (znot (znot Z) ≡ T) × (supDN Z ≡ Z) × (supDN T ≡ T) × (supDN F ≡ F)
ladder-vs-global = refl , refl , refl , refl

RUSSELL : G.Sys
RUSSELL = bot ∷ bot ∷ neg (atom 0) ∷ bot ∷ top ∷ neg (atom 4) ∷ bot ∷ bot ∷ neg (atom 8) ∷ []

russell-grounded : G.lfp RUSSELL ≡ G.f ∷ G.f ∷ G.t ∷ G.f ∷ G.t ∷ G.f ∷ G.f ∷ G.f ∷ G.n ∷ []
russell-grounded = refl

russell-verdicts : (G.getP (G.lfp RUSSELL) 2 ≡ G.t) × (G.getP (G.lfp RUSSELL) 5 ≡ G.f) × (G.getP (G.lfp RUSSELL) 8 ≡ G.n)
russell-verdicts = refl , refl , refl

_ : tproves [] top ≡ true
_ = refl
_ : tproves (bot ∷ []) (atom 0) ≡ true
_ = refl
_ : tproves [] bot ≡ false
_ = refl
