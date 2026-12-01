{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Realise — Stage N16: the bridge completed. A naive term REALISES a carrier set when its verdicts at
-- every carrier probe are the carrier's. Unique up to bisimulation; the naive segment realises vn n; {x : x ≈ Ω}
-- realises Ω; every carrier set is realised. The identification is meta-level: the in-language atom with a naive side
-- stays Z. Twin of ../VR/VRCycle/VR/SetsNaive/Realise.lean.
module VR.Sets.Naive.Realise where

open import Prelude.Base hiding (all)
open import Prelude.Level using (lzero; ⊥ℓ-elim; ttℓ; Σℓ; _×ℓ_; _⊎ℓ_; _↔ℓ_; mk↔ℓ; _,_; inl; inr) renaming (to to toℓ; from to fromℓ; fst to fstℓ; snd to sndℓ)
open import VR.Sets.Op.Pointed using (OpSet; Mem; Equiv; equiv-symm; quine)
open import VR.Sets.Op.Builder using (not-mem-emptySup)
open import VR.Sets.Op.Closure using (mem-congr; mem-succ)
open import VR.Sets.Op.Omega using (vn)
open import VR.Sets.Op.Extensionality using (ext)
open import VR.Sets.Naive.Named

-- t realises the carrier set X at every carrier probe.
Realises : NTm → OpSet lzero → Set₁
Realises t X = (Y : OpSet lzero) → (NVal true (nmem (nm Y) t) ↔ℓ Mem Y X) ×ℓ (NVal false (nmem (nm Y) t) ↔ℓ (¬ Mem Y X))

-- REALISATION IS UNIQUE up to the carrier's identity.
realise-unique : {t : NTm} {X X' : OpSet lzero} → Realises t X → Realises t X' → Equiv X X'
realise-unique h h' = ext (λ Y → mk↔ℓ (λ hy → toℓ (fstℓ (h' Y)) (fromℓ (fstℓ (h Y)) hy)) (λ hy → toℓ (fstℓ (h Y)) (fromℓ (fstℓ (h' Y)) hy)))

-- Bisimilar carrier sets share their realisers.
realise-congr : {t : NTm} {X X' : OpSet lzero} → Equiv X X' → Realises t X → Realises t X'
realise-congr e h Y =
  mk↔ℓ (λ hy → mem-congr e (toℓ (fstℓ (h Y)) hy)) (λ hy → fromℓ (fstℓ (h Y)) (mem-congr (equiv-symm e) hy)) ,
  mk↔ℓ (λ hy hm → toℓ (sndℓ (h Y)) hy (mem-congr (equiv-symm e) hm)) (λ hn → fromℓ (sndℓ (h Y)) (λ hm → hn (mem-congr e hm)))

-- Disjunction in the named language, both polarities.
nor-true : {A B : NFm} → NVal true (nor A B) ↔ℓ (NVal true A ⊎ℓ NVal true B)
nor-true = mk↔ℓ (λ { (negT (andFl (negF h))) → inl h ; (negT (andFr (negF h))) → inr h }) (λ { (inl h) → negT (andFl (negF h)) ; (inr h) → negT (andFr (negF h)) })

nor-false : {A B : NFm} → NVal false (nor A B) ↔ℓ (NVal false A ×ℓ NVal false B)
nor-false = mk↔ℓ (λ { (negF (andT (negT h1) (negT h2))) → h1 , h2 }) (λ { (h1 , h2) → negF (andT (negT h1) (negT h2)) })

-- THE NAIVE SEGMENT REALISES THE CARRIER NUMERAL at every carrier probe.
seg-realises : (n : ℕ) → Realises (seg n) (vn n)
seg-realises zero Y = mk↔ℓ (λ { (memT (negT ())) }) (λ h → ⊥ℓ-elim (not-mem-emptySup Y h)) ,
                      mk↔ℓ (λ _ h → ⊥ℓ-elim (not-mem-emptySup Y h)) (λ _ → memF (negF top))
seg-realises (suc n) Y = mk↔ℓ t1 f1 , mk↔ℓ t2 f2
  where
  ih = seg-realises n Y
  hsucc = mem-succ Y (vn n)
  t1 : NVal true (nmem (nm Y) (seg (suc n))) → Mem Y (vn (suc n))
  t1 (memT h') with toℓ nor-true h'
  ... | inl hA = fromℓ hsucc (inl (toℓ (fstℓ ih) (memT hA)))
  ... | inr hB = fromℓ hsucc (inr (toℓ (fstℓ (reflect-eq Y (vn n))) hB))
  f1 : Mem Y (vn (suc n)) → NVal true (nmem (nm Y) (seg (suc n)))
  f1 hm with toℓ hsucc hm
  ... | inl hA = memT (fromℓ nor-true (inl (toℓ (ncomprehension true (nm Y) (segBody n)) (fromℓ (fstℓ ih) hA))))
  ... | inr hB = memT (fromℓ nor-true (inr (eqNT hB)))
  t2 : NVal false (nmem (nm Y) (seg (suc n))) → ¬ Mem Y (vn (suc n))
  t2 (memF h') hm with toℓ nor-false h' | toℓ hsucc hm
  ... | hA , hB | inl hm' = toℓ (sndℓ ih) (memF hA) hm'
  ... | hA , hB | inr he = toℓ (sndℓ (reflect-eq Y (vn n))) hB he
  f2 : ¬ Mem Y (vn (suc n)) → NVal false (nmem (nm Y) (seg (suc n)))
  f2 hn = memF (fromℓ nor-false (toℓ (ncomprehension false (nm Y) (segBody n)) (fromℓ (sndℓ ih) (λ hm → hn (fromℓ hsucc (inl hm)))) ,
                                  eqNF (λ he → hn (fromℓ hsucc (inr he)))))

-- Membership in Ω is identity with Ω.
mem-quine-iff : (Y : OpSet lzero) → Mem Y (quine {lzero}) ↔ℓ Equiv Y (quine {lzero})
mem-quine-iff Y = mk↔ℓ (λ { (a , _ , h) → h }) (λ h → ttℓ , ttℓ , h)

quineT : NTm
quineT = nabs (neq (nvar 0) Om)

-- {x : x ≈ Ω} REALISES Ω ITSELF — "Ω = {Ω}" across the bridge.
quine-realised : Realises quineT (quine {lzero})
quine-realised Y =
  mk↔ℓ (λ { (memT h) → fromℓ (mem-quine-iff Y) (toℓ (fstℓ (reflect-eq Y (quine {lzero}))) h) }) (λ h → memT (eqNT (toℓ (mem-quine-iff Y) h))) ,
  mk↔ℓ (λ { (memF h) hm → toℓ (sndℓ (reflect-eq Y (quine {lzero}))) h (toℓ (mem-quine-iff Y) hm) }) (λ h → memF (eqNF (λ he → h (fromℓ (mem-quine-iff Y) he))))

-- EVERY CARRIER SET IS REALISED — by {x : x ∈ nm X}.
names-realise : (X : OpSet lzero) → Realises (nabs (nmem (nvar 0) (nm X))) X
names-realise X Y =
  mk↔ℓ (λ { (memT h) → toℓ (fstℓ (reflect-mem Y X)) h }) (λ h → memT (memNT h)) ,
  mk↔ℓ (λ { (memF h) → toℓ (sndℓ (reflect-mem Y X)) h }) (λ h → memF (memNF h))

-- THE BOUNDARY: the naive ∅ realises vn 0, yet the in-language atom ∅ ≈ 0 is not examined.
realised-but-atom-silent : Realises NE (vn 0) ×ℓ ((b : Bool) → NVal b (neq NE (N 0)) → ⊥)
realised-but-atom-silent = r , (λ { true () ; false () })
  where
  r : Realises NE (vn 0)
  r Y = mk↔ℓ (λ { (memT (negT ())) }) (λ h → ⊥ℓ-elim (not-mem-emptySup Y h)) ,
        mk↔ℓ (λ _ h → ⊥ℓ-elim (not-mem-emptySup Y h)) (λ _ → memF (negF top))
