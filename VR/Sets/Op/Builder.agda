{-# OPTIONS --guardedness #-}
-- VR.Sets.Op.Builder — sup (the set whose members are exactly the c i), ∅, {a}, {a, b}.
-- Twin of ../VR/VRCycle/VR/SetsOp/Builder.lean.
module VR.Sets.Op.Builder where

open import Prelude.Level
open import VR.Sets.Op.Pointed

-- A fresh root (nothing) reveals each component's point; inside each component its own edges are kept.
module _ {ℓ : Level} {I : Set ℓ} (c : I → OpSet ℓ) where
  supV : Set ℓ
  supV = Maybeℓ (Σℓ I (λ i → V (c i)))

  supE : supV → supV → Set ℓ
  supE a nothing = Σℓ I (λ i → a ≡ just (i , pt (c i)))
  supE a (just (i , v)) = Σℓ (V (c i)) (λ w → (a ≡ just (i , w)) ×ℓ E (c i) w v)

  sup : OpSet ℓ
  sup = opset supV supE nothing

  -- The subgraph of sup c at component i's point is c i (R a v := a ≡ just (i , v)).
  sup-child-equiv : (i : I) → Equiv (child sup (just (i , pt (c i)))) (c i)
  sup-child-equiv i = bisim-of-rel {R = λ a v → a ≡ just (i , v)} hR refl
    where
    hR : IsBisim (child sup (just (i , pt (c i)))) (c i) (λ a v → a ≡ just (i , v))
    hR .(just (i , v)) v refl = (λ { a' (w , refl , e) → w , e , refl }) , (λ v' e → just (i , v') , (v' , refl , e) , refl)

  -- Membership law of sup: z ∈ sup c ⇔ z ≈ c i for some i.
  mem-sup : {a : Level} (z : OpSet a) → Mem z sup ↔ℓ Σℓ I (λ i → Equiv z (c i))
  mem-sup z = mk↔ℓ fwd' bwd'
    where
    fwd' : Mem z sup → Σℓ I (λ i → Equiv z (c i))
    fwd' (.(just (i , pt (c i))) , (i , refl) , hz) = i , equiv-trans hz (sup-child-equiv i)
    bwd' : Σℓ I (λ i → Equiv z (c i)) → Mem z sup
    bwd' (i , hz) = just (i , pt (c i)) , (i , refl) , equiv-trans hz (equiv-symm (sup-child-equiv i))

emptySup : {ℓ : Level} → OpSet ℓ
emptySup {ℓ} = sup {I = ⊥ℓ {ℓ}} (λ ())

not-mem-emptySup : {a ℓ : Level} (z : OpSet a) → ¬ℓ (Mem z (emptySup {ℓ}))
not-mem-emptySup {ℓ = ℓ} z h with to (mem-sup {I = ⊥ℓ {ℓ}} (λ ()) z) h
... | () , _

singleton : {ℓ : Level} → OpSet ℓ → OpSet ℓ
singleton {ℓ} a = sup {I = ⊤ℓ {ℓ}} (λ _ → a)

mem-singleton : {b ℓ : Level} (z : OpSet b) (a : OpSet ℓ) → Mem z (singleton a) ↔ℓ Equiv z a
mem-singleton {ℓ = ℓ} z a = ↔ℓ-trans (mem-sup {I = ⊤ℓ {ℓ}} (λ _ → a) z) (mk↔ℓ snd (λ h → ttℓ , h))

pairF : {ℓ : Level} → OpSet ℓ → OpSet ℓ → (⊤ℓ {ℓ} ⊎ℓ ⊤ℓ {ℓ}) → OpSet ℓ
pairF a b (inl _) = a
pairF a b (inr _) = b

pair : {ℓ : Level} → OpSet ℓ → OpSet ℓ → OpSet ℓ
pair a b = sup (pairF a b)

mem-pair : {c ℓ : Level} (z : OpSet c) (a b : OpSet ℓ) → Mem z (pair a b) ↔ℓ (Equiv z a ⊎ℓ Equiv z b)
mem-pair z a b = ↔ℓ-trans (mem-sup (pairF a b) z) (mk↔ℓ f g)
  where
  f : Σℓ _ (λ i → Equiv z (pairF a b i)) → Equiv z a ⊎ℓ Equiv z b
  f (inl _ , h) = inl h
  f (inr _ , h) = inr h
  g : Equiv z a ⊎ℓ Equiv z b → Σℓ _ (λ i → Equiv z (pairF a b i))
  g (inl h) = inl ttℓ , h
  g (inr h) = inr ttℓ , h
