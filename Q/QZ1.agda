-- Q.QZ1 — the first QZ theorem, on MO2 itself: the strict (strong Kleene) verdict is sound in the smallest quantum
-- lattice, the converse fails, and the stable reading is not the lattice's.
-- Twin of ../ZTL/lean/QZ1.lean (Logik2, 2026-11-28). MO2 is ZTL.QuantumWitness's Q (the same six elements and tables);
-- K and its lemmas are Q.QZ2's (the same tables). Lean's `decide` over Q is one Boolean table per fact, read by
-- Q.MO2's all2-sound / all3-sound and imp1 / imp2.
module Q.QZ1 where

open import Prelude.Base
open import ZTL.QuantumWitness
open import Q.MO2 using (all2-sound; all3-sound; imp1; imp2)
open import Q.QZ2 using (K; kT; kF; kU; kneg; kand; kor; kneg-T; kneg-F; kand-T; kand-F; kor-T; kor-F)

meet-glb : (s x y : Q) → leq s x ≡ true → leq s y ≡ true → leq s (meet x y) ≡ true
meet-glb s x y = imp2 (leq s x) (leq s y) (leq s (meet x y))
  (all3-sound (λ s x y → not (leq s x) || (not (leq s y) || leq s (meet x y))) refl s x y)

neg-meet-l : (s x y : Q) → leq s (neg x) ≡ true → leq s (neg (meet x y)) ≡ true
neg-meet-l s x y = imp1 (leq s (neg x)) (leq s (neg (meet x y)))
  (all3-sound (λ s x y → not (leq s (neg x)) || leq s (neg (meet x y))) refl s x y)

neg-meet-r : (s x y : Q) → leq s (neg y) ≡ true → leq s (neg (meet x y)) ≡ true
neg-meet-r s x y = imp1 (leq s (neg y)) (leq s (neg (meet x y)))
  (all3-sound (λ s x y → not (leq s (neg y)) || leq s (neg (meet x y))) refl s x y)

join-ub-l : (s x y : Q) → leq s x ≡ true → leq s (join x y) ≡ true
join-ub-l s x y = imp1 (leq s x) (leq s (join x y))
  (all3-sound (λ s x y → not (leq s x) || leq s (join x y)) refl s x y)

join-ub-r : (s x y : Q) → leq s y ≡ true → leq s (join x y) ≡ true
join-ub-r s x y = imp1 (leq s y) (leq s (join x y))
  (all3-sound (λ s x y → not (leq s y) || leq s (join x y)) refl s x y)

neg-join : (s x y : Q) → leq s (neg x) ≡ true → leq s (neg y) ≡ true → leq s (neg (join x y)) ≡ true
neg-join s x y = imp2 (leq s (neg x)) (leq s (neg y)) (leq s (neg (join x y)))
  (all3-sound (λ s x y → not (leq s (neg x)) || (not (leq s (neg y)) || leq s (neg (join x y)))) refl s x y)

neg-neg : (s x : Q) → leq s x ≡ true → leq s (neg (neg x)) ≡ true
neg-neg s x = imp1 (leq s x) (leq s (neg (neg x))) (all2-sound (λ s x → not (leq s x) || leq s (neg (neg x))) refl s x)

data Fm : Set where
  A B : Fm
  fnot : Fm → Fm
  fand for : Fm → Fm → Fm

qe : Fm → Q
qe A = a
qe B = b
qe (fnot f) = neg (qe f)
qe (fand f g) = meet (qe f) (qe g)
qe (for f g) = join (qe f) (qe g)

ke : K → K → Fm → K
ke ka kb A = ka
ke ka kb B = kb
ke ka kb (fnot f) = kneg (ke ka kb f)
ke ka kb (fand f g) = kand (ke ka kb f) (ke ka kb g)
ke ka kb (for f g) = kor (ke ka kb f) (ke ka kb g)

Agrees : Q → K → Q → Set
Agrees s k x = ((k ≡ kT) → leq s x ≡ true) × ((k ≡ kF) → leq s (neg x) ≡ true)

strict-sound : (s : Q) (ka kb : K) → Agrees s ka a → Agrees s kb b → (f : Fm) → Agrees s (ke ka kb f) (qe f)
strict-sound s ka kb ha hb A = ha
strict-sound s ka kb ha hb B = hb
strict-sound s ka kb ha hb (fnot f) =
  (λ e → snd ih (kneg-T (ke ka kb f) e)) , (λ e → neg-neg s (qe f) (fst ih (kneg-F (ke ka kb f) e)))
  where ih = strict-sound s ka kb ha hb f
strict-sound s ka kb ha hb (fand f g) = tT , tF
  where
  ihf = strict-sound s ka kb ha hb f
  ihg = strict-sound s ka kb ha hb g
  tT : kand (ke ka kb f) (ke ka kb g) ≡ kT → leq s (meet (qe f) (qe g)) ≡ true
  tT e = meet-glb s (qe f) (qe g) (fst ihf (fst (kand-T _ _ e))) (fst ihg (snd (kand-T _ _ e)))
  tF : kand (ke ka kb f) (ke ka kb g) ≡ kF → leq s (neg (meet (qe f) (qe g))) ≡ true
  tF e with kand-F (ke ka kb f) (ke ka kb g) e
  ... | inl h1 = neg-meet-l s (qe f) (qe g) (snd ihf h1)
  ... | inr h2 = neg-meet-r s (qe f) (qe g) (snd ihg h2)
strict-sound s ka kb ha hb (for f g) = tT , tF
  where
  ihf = strict-sound s ka kb ha hb f
  ihg = strict-sound s ka kb ha hb g
  tT : kor (ke ka kb f) (ke ka kb g) ≡ kT → leq s (join (qe f) (qe g)) ≡ true
  tT e with kor-T (ke ka kb f) (ke ka kb g) e
  ... | inl h1 = join-ub-l s (qe f) (qe g) (fst ihf h1)
  ... | inr h2 = join-ub-r s (qe f) (qe g) (fst ihg h2)
  tF : kor (ke ka kb f) (ke ka kb g) ≡ kF → leq s (neg (join (qe f) (qe g))) ≡ true
  tF e = neg-join s (qe f) (qe g) (snd ihf (fst (kor-F _ _ e))) (snd ihg (snd (kor-F _ _ e)))

run-a-yes : Agrees a kT a × Agrees a kU b
run-a-yes = ((λ _ → refl) , (λ ())) , ((λ ()) , (λ ()))

converse-fails : (leq a (neg (qe (fand A B))) ≡ true) × (ke kT kU (fand A B) ≡ kU)
converse-fails = refl , refl

stable-is-not-lattice : (ke kT kT (for (fnot B) (fand A B)) ≡ kT) × (ke kT kF (for (fnot B) (fand A B)) ≡ kT)
                      × (qe (for (fnot B) (fand A B)) ≡ b') × (leq a b' ≡ false) × (leq a (neg b') ≡ false)
stable-is-not-lattice = refl , refl , refl , refl , refl

refutedF : Fm
refutedF = fand (for (fand A B) (fnot B)) A

stable-refuted-by-lattice : (ke kT kT refutedF ≡ kT) × (ke kT kF refutedF ≡ kT) × (ke kT kU refutedF ≡ kU)
                          × (qe refutedF ≡ bot) × (leq a (neg (qe refutedF)) ≡ true)
stable-refuted-by-lattice = refl , refl , refl , refl , refl
