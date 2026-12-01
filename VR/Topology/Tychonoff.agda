-- VR.Topology.Tychonoff — the binary Tychonoff theorem for operational compactness (after Vickers 2006, Thm 19):
-- the product of two compactness witnesses is a compactness witness, with F = prodF (a decomposition predicate).
-- Twin of ../VR/VRCycle/VR/Topology/Tychonoff.lean, ported in parts. Lean's Decidable instances are EXPLICIT
-- arguments here (decidable equality and order of the basic opens).
-- PART T1: prodF, prodF-inhabited, prodF-upper-closed.
module VR.Topology.Tychonoff where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import Prelude.List
open import VR.Prelude.Pred hiding (preimage)
open import VR.Continuum.ListCore
open import VR.Topology.FormalTopology
open import VR.Topology.Operational
open import VR.Topology.Product
open import VR.Topology.Compact

DecEq : Set → Set
DecEq A = (a b : A) → Dec (a ≡ b)

DecRel : {A : Set} → (A → A → Set) → Set
DecRel {A} r = (a b : A) → Dec (r a b)

decPair : {A B : Set} → DecEq A → DecEq B → DecEq (A × B)
decPair dA dB (a₁ , a₂) (b₁ , b₂) with dA a₁ b₁
... | no ne = no (λ e → ne (cong fst e))
... | yes refl with dB a₂ b₂
...   | no ne = no (λ e → ne (cong snd e))
...   | yes refl = yes refl

yes-of-isYes : {P : Set} (d : Dec P) → isYesD d ≡ true → P
yes-of-isYes (yes p) _ = p
yes-of-isYes (no _) ()

module _ (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂)
         (w₁ : CompactWitness T₁ (basicCov O₁)) (w₂ : CompactWitness T₂ (basicCov O₂)) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂

  -- T ∈ prodF iff every splitting of T into two parts has its first part's fst in F₁ or its second part's snd in F₂.
  prodF : Pred (List (S₁ × S₂))
  prodF T = (P₁ P₂ : List (S₁ × S₂)) → ((p : S₁ × S₂) → (p ∈ T) ↔ (p ∈ P₁ ⊎ p ∈ P₂)) →
            F w₁ (map fst P₁) ⊎ F w₂ (map snd P₂)

  -- For a fixed a₁: some a₂ ∈ M with (a₁ , a₂) ∈ P, or none.
  decEx : DecEq (S₁ × S₂) → (P : List (S₁ × S₂)) (a₁ : S₁) (M : List S₂) →
          Σ S₂ (λ a₂ → a₂ ∈ M × (a₁ , a₂) ∈ P) ⊎ ((a₂ : S₂) → a₂ ∈ M → ¬ ((a₁ , a₂) ∈ P))
  decEx dP P a₁ [] = inr (λ a₂ ())
  decEx dP P a₁ (b ∷ M) with decMem dP (a₁ , b) P
  ... | yes h = inl (b , here , h)
  ... | no nh with decEx dP P a₁ M
  ...   | inl (a₂ , hm , h) = inl (a₂ , there hm , h)
  ...   | inr none = inr (λ { a₂ here → nh ; a₂ (there hm) → none a₂ hm })

  -- Every a₁ ∈ L has a partner in P, or some a₁ ∈ L has none.
  allOrMissing : DecEq (S₁ × S₂) → (P : List (S₁ × S₂)) (M : List S₂) (L : List S₁) →
    ((a₁ : S₁) → a₁ ∈ L → Σ S₂ (λ a₂ → a₂ ∈ M × (a₁ , a₂) ∈ P)) ⊎
    Σ S₁ (λ a₁ → a₁ ∈ L × ((a₂ : S₂) → a₂ ∈ M → ¬ ((a₁ , a₂) ∈ P)))
  allOrMissing dP P M [] = inl (λ a ())
  allOrMissing dP P M (a ∷ L) with decEx dP P a M
  ... | inr none = inr (a , here , none)
  ... | inl found with allOrMissing dP P M L
  ...   | inl all = inl (λ { b here → found ; b (there hb) → all b hb })
  ...   | inr (b , hb , nb) = inr (b , there hb , nb)

  prodF-inhabited : DecEq S₁ → DecEq S₂ → Nonempty prodF
  prodF-inhabited d₁ d₂ = Tw , goal
    where
    L₁ = fst (inhabited w₁)
    L₂ = fst (inhabited w₂)
    Tw : List (S₁ × S₂)
    Tw = flatMap (λ a₁ → map (a₁ ,_) L₂) L₁
    goal : prodF Tw
    goal P₁ P₂ hdecomp with allOrMissing (decPair d₁ d₂) P₁ L₂ L₁
    ... | inl all = inl (upper-closed w₁ L₁ (snd (inhabited w₁)) (map fst P₁) lo)
      where
      lo : listLowerOrder (FormalTopology.le T₁) L₁ (map fst P₁)
      lo a₁ ha₁ = a₁ , mem-map-from fst P₁ ((a₁ , fst (all a₁ ha₁)) , snd (snd (all a₁ ha₁)) , refl) , FormalTopology.le-refl T₁ a₁
    ... | inr (a₁ , ha₁ , none) = inr (upper-closed w₂ L₂ (snd (inhabited w₂)) (map snd P₂) lo₂)
      where
      lo₂ : listLowerOrder (FormalTopology.le T₂) L₂ (map snd P₂)
      lo₂ a₂ ha₂ with to (hdecomp (a₁ , a₂)) (mem-flatMap-from (λ b₁ → map (b₁ ,_) L₂) L₁ (a₁ , ha₁ , mem-map-from (a₁ ,_) L₂ (a₂ , ha₂ , refl)))
      ... | inl hin1 = ⊥-elim (none a₂ ha₂ hin1)
      ... | inr hin2 = a₂ , mem-map-from snd P₂ ((a₁ , a₂) , hin2 , refl) , FormalTopology.le-refl T₂ a₂

  -- Some b ∈ B with a ≤ b (product order), or none.
  decAnyLe : DecRel (FormalTopology.le T₁) → DecRel (FormalTopology.le T₂) → (B : List (S₁ × S₂)) (a : S₁ × S₂) →
             Dec (Σ (S₁ × S₂) (λ b → b ∈ B × prodLe T₁ T₂ a b))
  decAnyLe dl₁ dl₂ [] a = no (λ { (b , () , _) })
  decAnyLe dl₁ dl₂ (b ∷ B) a with dl₁ (fst a) (fst b) | dl₂ (snd a) (snd b)
  ... | yes h1 | yes h2 = yes (b , here , h1 , h2)
  ... | yes h1 | no n2 = rest (λ { (h1' , h2') → n2 h2' })
    where
    rest : ¬ prodLe T₁ T₂ a b → Dec (Σ (S₁ × S₂) (λ c → c ∈ (b ∷ B) × prodLe T₁ T₂ a c))
    rest nb with decAnyLe dl₁ dl₂ B a
    ... | yes (c , hc , hle) = yes (c , there hc , hle)
    ... | no nc = no (λ { (c , here , hle) → nb hle ; (c , there hc , hle) → nc (c , hc , hle) })
  ... | no n1 | _ = rest (λ { (h1' , h2') → n1 h1' })
    where
    rest : ¬ prodLe T₁ T₂ a b → Dec (Σ (S₁ × S₂) (λ c → c ∈ (b ∷ B) × prodLe T₁ T₂ a c))
    rest nb with decAnyLe dl₁ dl₂ B a
    ... | yes (c , hc , hle) = yes (c , there hc , hle)
    ... | no nc = no (λ { (c , here , hle) → nb hle ; (c , there hc , hle) → nc (c , hc , hle) })

  prodF-upper-closed : DecRel (FormalTopology.le T₁) → DecRel (FormalTopology.le T₂) →
    (A : List (S₁ × S₂)) → prodF A → (B : List (S₁ × S₂)) → listLowerOrder (prodLe T₁ T₂) A B → prodF B
  prodF-upper-closed dl₁ dl₂ A hA B hAB B₁ B₂ hdecomp with hA A₁ A₂ hAdecomp
    where
    q : S₁ × S₂ → Bool
    q a = isYesD (decAnyLe dl₁ dl₂ B₁ a)
    A₁ A₂ : List (S₁ × S₂)
    A₁ = filter q A
    A₂ = filter (λ a → not (q a)) A
    hAdecomp : (p : S₁ × S₂) → (p ∈ A) ↔ (p ∈ A₁ ⊎ p ∈ A₂)
    hAdecomp p = mk↔ fwd (λ { (inl h) → fst (mem-filter-to q A h) ; (inr h) → fst (mem-filter-to (λ a → not (q a)) A h) })
      where
      fwd : p ∈ A → p ∈ A₁ ⊎ p ∈ A₂
      fwd hp with decAnyLe dl₁ dl₂ B₁ p in eq
      ... | yes _ = inl (mem-filter-from q A hp (cong isYesD eq))
      ... | no _ = inr (mem-filter-from (λ a → not (q a)) A hp (cong (λ d → not (isYesD d)) eq))
  ... | inl hc1 = inl (upper-closed w₁ (map fst (filter q A)) hc1 (map fst B₁) lo₁)
    where
    q : S₁ × S₂ → Bool
    q a = isYesD (decAnyLe dl₁ dl₂ B₁ a)
    lo₁ : listLowerOrder (FormalTopology.le T₁) (map fst (filter q A)) (map fst B₁)
    lo₁ x hx with mem-map-to fst (filter q A) hx
    ... | a , haA1 , hax with yes-of-isYes (decAnyLe dl₁ dl₂ B₁ a) (snd (mem-filter-to q A haA1))
    ...   | b , hbB1 , hle = fst b , mem-map-from fst B₁ (b , hbB1 , refl) , subst (λ t → FormalTopology.le T₁ t (fst b)) hax (fst hle)
  ... | inr hc2 = inr (upper-closed w₂ (map snd (filter (λ a → not (q a)) A)) hc2 (map snd B₂) lo₂)
    where
    q : S₁ × S₂ → Bool
    q a = isYesD (decAnyLe dl₁ dl₂ B₁ a)
    lo₂ : listLowerOrder (FormalTopology.le T₂) (map snd (filter (λ a → not (q a)) A)) (map snd B₂)
    lo₂ y hy with mem-map-to snd (filter (λ a → not (q a)) A) hy
    ... | a , haA2 , hay with hAB a (fst (mem-filter-to (λ a → not (q a)) A haA2))
    ...   | b , hbB , hle with to (hdecomp b) hbB
    ...     | inl hbB1 = ⊥-elim (to (bnot-decide-eq-true-iff (decAnyLe dl₁ dl₂ B₁ a)) (snd (mem-filter-to (λ a → not (q a)) A haA2)) (b , hbB1 , hle))
    ...     | inr hbB2 = snd b , mem-map-from snd B₂ (b , hbB2 , refl) , subst (λ t → FormalTopology.le T₂ t (snd b)) hay (snd hle)

------------------------------------------------------------------------
-- PART T2. Lean's manyMeet quantifies ∀ U ∈ Us over a list of FAMILIES (Set₁); here it is defined by recursion on
-- the list (an equivalent formulation), and "every U ∈ Us covers a" likewise.

manyMeet : {A : Set} → (A → A → Set) → List₁ (Pred A) → Pred A
manyMeet le []₁ w = ⊤
manyMeet {A} le (U ∷₁ Us) w = Σ A (λ u → U u × le w u) × manyMeet le Us w

manyMeet-down : {A : Set} (le : A → A → Set) → ((a b c : A) → le a b → le b c → le a c) → (Us : List₁ (Pred A)) {w m : A} →
                le w m → manyMeet le Us m → manyMeet le Us w
manyMeet-down le tr []₁ _ _ = tt
manyMeet-down le tr (U ∷₁ Us) {w} {m} hwm ((u , hu , hmu) , rest) = (u , hu , tr w m u hwm hmu) , manyMeet-down le tr Us hwm rest

AllCov : (T : FormalTopology) → FormalTopology.S T → List₁ (Pred (FormalTopology.S T)) → Set₁
AllCov T a []₁ = Lift₁ ⊤
AllCov T a (U ∷₁ Us) = FormalTopology.cov T a U ×₁ AllCov T a Us

cov-meet-iter : (T : FormalTopology) (a : FormalTopology.S T) (Us : List₁ (Pred (FormalTopology.S T))) → AllCov T a Us →
                FormalTopology.cov T a (manyMeet (FormalTopology.le T) Us)
cov-meet-iter T a []₁ _ = FT.cov-mono T a ⟦ a ⟧ _ (λ _ → tt) (FT.cov-singleton T a)
cov-meet-iter T a (V ∷₁ rest) (hV ,₁ hrest) =
  FT.cov-mono T a _ _ (λ { (v , hv , m , hm , hwv , hwm) → (v , hv , hwv) , manyMeet-down (FormalTopology.le T) (FormalTopology.le-trans T) rest hwm hm })
    (FormalTopology.cov-meet T a V (manyMeet (FormalTopology.le T) rest) hV (cov-meet-iter T a rest hrest))

cov-product-of-components : (T₁ T₂ : FormalTopology) (g₁ : FormalTopology.S T₁) (g₂ : FormalTopology.S T₂)
  (U : Pred (FormalTopology.S T₁)) (V : Pred (FormalTopology.S T₂)) → FormalTopology.cov T₁ g₁ U → FormalTopology.cov T₂ g₂ V →
  FormalTopology.cov (prod T₁ T₂) (g₁ , g₂) (λ p → U (fst p) × V (snd p))
cov-product-of-components T₁ T₂ g₁ g₂ U V hU hV = basic (U ,₁ (V ,₁ (hU ,₁ (hV ,₁ lift₁ (λ q → mk↔ (λ h → h) (λ h → h))))))

product-decomposition-lemma : (T₁ T₂ : FormalTopology) → DecRel (FormalTopology.le T₁) →
  (S : List (FormalTopology.S T₁ × FormalTopology.S T₂)) (u₁ : FormalTopology.S T₁) (u₂ : FormalTopology.S T₂) →
  ((P₁ P₂ : List (FormalTopology.S T₁ × FormalTopology.S T₂)) → ((p : _) → p ∈ S → p ∈ P₁ ⊎ p ∈ P₂) →
     Σ _ (λ p → p ∈ P₁ × FormalTopology.le T₁ u₁ (fst p)) ⊎ Σ _ (λ p → p ∈ P₂ × FormalTopology.le T₂ u₂ (snd p))) →
  Σ _ (λ p → p ∈ S × (FormalTopology.le T₁ u₁ (fst p) × FormalTopology.le T₂ u₂ (snd p)))
product-decomposition-lemma T₁ T₂ dl₁ S u₁ u₂ hyp with hyp (filter (λ p → not (q p)) S) (filter q S) hdecomp
  where
  q : FormalTopology.S T₁ × FormalTopology.S T₂ → Bool
  q p = isYesD (dl₁ u₁ (fst p))
  hdecomp : (p : _) → p ∈ S → p ∈ filter (λ p → not (q p)) S ⊎ p ∈ filter q S
  hdecomp p hp with dl₁ u₁ (fst p) in eq
  ... | yes _ = inr (mem-filter-from q S hp (cong isYesD eq))
  ... | no _ = inl (mem-filter-from (λ p → not (q p)) S hp (cong (λ d → not (isYesD d)) eq))
... | inl (p , hpmem , hpr) = ⊥-elim (to (bnot-decide-eq-true-iff (dl₁ u₁ (fst p))) (snd (mem-filter-to (λ p → not (isYesD (dl₁ u₁ (fst p)))) S hpmem)) hpr)
... | inr (p , hpmem , hpr) = p , fst (mem-filter-to (λ p → isYesD (dl₁ u₁ (fst p))) S hpmem) ,
        yes-of-isYes (dl₁ u₁ (fst p)) (snd (mem-filter-to (λ p → isYesD (dl₁ u₁ (fst p))) S hpmem)) , hpr

buildVStar : {α β : Set} (le-α : α → α → Set) (le-β : β → β → Set) → ((x : α) → le-α x x) → ((x : β) → le-β x x) →
  (F-α : Pred (List α)) (F-β : Pred (List β)) →
  ((A : List α) → F-α A → (B : List α) → listLowerOrder le-α A B → F-α B) →
  ((A : List β) → F-β A → (B : List β) → listLowerOrder le-β A B → F-β B) →
  (U-α : Pred α) (U-β : Pred β) (L : List (List α × List β)) →
  ((d : List α × List β) → d ∈ L → Σ (List α) (λ V₁ → Σ (List β) (λ V₂ →
      ((x : α) → x ∈ V₁ → U-α x) × ((x : β) → x ∈ V₂ → U-β x) × F-α (V₁ ++ fst d) × F-β (V₂ ++ snd d)))) →
  Σ (List α) (λ Vα → Σ (List β) (λ Vβ → ((x : α) → x ∈ Vα → U-α x) × ((x : β) → x ∈ Vβ → U-β x) ×
      ((d : List α × List β) → d ∈ L → F-α (Vα ++ fst d) × F-β (Vβ ++ snd d))))
buildVStar le-α le-β rα rβ F-α F-β up-α up-β U-α U-β [] h = [] , [] , (λ x ()) , (λ x ()) , (λ d ())
buildVStar le-α le-β rα rβ F-α F-β up-α up-β U-α U-β (d ∷ rest) h with h d here | buildVStar le-α le-β rα rβ F-α F-β up-α up-β U-α U-β rest (λ d' hd' → h d' (there hd'))
... | V₁d , V₂d , hV₁d , hV₂d , hF₁d , hF₂d | V₁s , V₂s , hV₁s , hV₂s , hFs =
  (V₁d ++ V₁s) , (V₂d ++ V₂s) ,
  (λ x hx → case-α hx) , (λ x hx → case-β hx) , allD
  where
  case-α : {x : _} → x ∈ (V₁d ++ V₁s) → U-α x
  case-α {x} hx with mem-++-to V₁d V₁s hx
  ... | inl h' = hV₁d x h'
  ... | inr h' = hV₁s x h'
  case-β : {x : _} → x ∈ (V₂d ++ V₂s) → U-β x
  case-β {x} hx with mem-++-to V₂d V₂s hx
  ... | inl h' = hV₂d x h'
  ... | inr h' = hV₂s x h'
  -- V ++ e lies below (Vd ++ Vs) ++ e when V is Vd or Vs.
  lowL : {A : Set} (le : A → A → Set) → ((x : A) → le x x) → (Vd Vs e : List A) → listLowerOrder le (Vd ++ e) ((Vd ++ Vs) ++ e)
  lowL le r Vd Vs e x hx with mem-++-to Vd e hx
  ... | inl h' = x , mem-++-from (Vd ++ Vs) e (inl (mem-++-from Vd Vs (inl h'))) , r x
  ... | inr h' = x , mem-++-from (Vd ++ Vs) e (inr h') , r x
  lowR : {A : Set} (le : A → A → Set) → ((x : A) → le x x) → (Vd Vs e : List A) → listLowerOrder le (Vs ++ e) ((Vd ++ Vs) ++ e)
  lowR le r Vd Vs e x hx with mem-++-to Vs e hx
  ... | inl h' = x , mem-++-from (Vd ++ Vs) e (inl (mem-++-from Vd Vs (inr h'))) , r x
  ... | inr h' = x , mem-++-from (Vd ++ Vs) e (inr h') , r x
  allD : (d' : List _ × List _) → d' ∈ (d ∷ rest) → F-α ((V₁d ++ V₁s) ++ fst d') × F-β ((V₂d ++ V₂s) ++ snd d')
  allD d' here = up-α (V₁d ++ fst d) hF₁d _ (lowL le-α rα V₁d V₁s (fst d)) , up-β (V₂d ++ snd d) hF₂d _ (lowL le-β rβ V₂d V₂s (snd d))
  allD d' (there hd') = up-α (V₁s ++ fst d') (fst (hFs d' hd')) _ (lowR le-α rα V₁d V₁s (fst d')) ,
                       up-β (V₂s ++ snd d') (snd (hFs d' hd')) _ (lowR le-β rβ V₂d V₂s (snd d'))

cov-via-vL : (T : FormalTopology) (a : FormalTopology.S T) (A B : Pred (FormalTopology.S T)) → FormalTopology.cov T a A →
  ((x : FormalTopology.S T) → A x → Σ (FormalTopology.S T) (λ y → B y × FormalTopology.le T x y)) → FormalTopology.cov T a B
cov-via-vL T a A B hcov hvL = FormalTopology.cov-trans T a A B hcov
  (λ x hx → FormalTopology.cov-ref-mono T x (fst (hvL x hx)) B (snd (snd (hvL x hx))) (FormalTopology.cov-refl T (fst (hvL x hx)) B (fst (snd (hvL x hx)))))

------------------------------------------------------------------------
-- PART T3: prodF-generators-covered.

isYes-of : {P : Set} (d : Dec P) → P → isYesD d ≡ true
isYes-of (yes _) _ = refl
isYes-of (no n) p = ⊥-elim (n p)

-- Covers along a mapped list of families, and reading one meet component back.
allCovMap : (T : FormalTopology) (g : FormalTopology.S T) {A : Set} (fam : A → Pred (FormalTopology.S T)) (L : List A) →
  ((x : A) → x ∈ L → FormalTopology.cov T g (fam x)) → AllCov T g (map₁ fam L)
allCovMap T g fam [] _ = lift₁ tt
allCovMap T g fam (x ∷ L) h = h x here ,₁ allCovMap T g fam L (λ y hy → h y (there hy))

meetAt : {S A : Set} (le : S → S → Set) (fam : A → Pred S) (L : List A) {w : S} {x : A} →
  manyMeet le (map₁ fam L) w → x ∈ L → Σ S (λ u → fam x u × le w u)
meetAt le fam (y ∷ L) (hy , _) here = hy
meetAt le fam (y ∷ L) (_ , rest) (there hx) = meetAt le fam L rest hx

module _ (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂)
         (w₁ : CompactWitness T₁ (basicCov O₁)) (w₂ : CompactWitness T₂ (basicCov O₂))
         (d₁ : DecEq (FormalTopology.S T₁)) (d₂ : DecEq (FormalTopology.S T₂))
         (dl₁ : DecRel (FormalTopology.le T₁)) (dl₂ : DecRel (FormalTopology.le T₂))
         (dF₁ : (L : List (FormalTopology.S T₁)) → Dec (F w₁ L)) (dF₂ : (L : List (FormalTopology.S T₂)) → Dec (F w₂ L)) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂
    le₁ = FormalTopology.le T₁
    le₂ = FormalTopology.le T₂
    dP : DecEq (S₁ × S₂)
    dP = decPair d₁ d₂
    inS : List (S₁ × S₂) → S₁ × S₂ → Bool
    inS L x = isYesD (decMem dP x L)

  prodF-generators-covered : (S : List (S₁ × S₂)) → prodF T₁ T₂ O₁ O₂ w₁ w₂ S → (g : S₁ × S₂) →
    FormalTopology.cov (prod T₁ T₂) g (λ x → x ∈ S)
  prodF-generators-covered S hS g =
    cov-via-vL (prod T₁ T₂) g (λ p → U₁ (fst p) × U₂ (snd p)) (λ x → x ∈ S)
      (cov-product-of-components T₁ T₂ (fst g) (snd g) U₁ U₂ hU₁ hU₂)
      (λ p hp → found p hp (product-decomposition-lemma T₁ T₂ dl₁ S (fst p) (snd p) (hyp p hp)))
    where
    D₀ D₀₀ : List (List (S₁ × S₂))
    D₀ = filter (λ sub → isYesD (dF₁ (map fst sub))) (subl S)
    D₀₀ = filter (λ sub → isYesD (dF₂ (map snd sub))) (subl S)
    fam₁ : List (S₁ × S₂) → Pred S₁
    fam₁ sub x = x ∈ map fst sub
    fam₂ : List (S₁ × S₂) → Pred S₂
    fam₂ sub x = x ∈ map snd sub
    U₁ : Pred S₁
    U₁ = manyMeet le₁ (map₁ fam₁ D₀)
    U₂ : Pred S₂
    U₂ = manyMeet le₂ (map₁ fam₂ D₀₀)
    hU₁ : FormalTopology.cov T₁ (fst g) U₁
    hU₁ = cov-meet-iter T₁ (fst g) (map₁ fam₁ D₀) (allCovMap T₁ (fst g) fam₁ D₀ (λ sub hsub →
            generators-covered w₁ (map fst sub) (yes-of-isYes (dF₁ (map fst sub)) (snd (mem-filter-to (λ sub → isYesD (dF₁ (map fst sub))) (subl S) hsub))) (fst g)))
    hU₂ : FormalTopology.cov T₂ (snd g) U₂
    hU₂ = cov-meet-iter T₂ (snd g) (map₁ fam₂ D₀₀) (allCovMap T₂ (snd g) fam₂ D₀₀ (λ sub hsub →
            generators-covered w₂ (map snd sub) (yes-of-isYes (dF₂ (map snd sub)) (snd (mem-filter-to (λ sub → isYesD (dF₂ (map snd sub))) (subl S) hsub))) (snd g)))
    found : (p : S₁ × S₂) → U₁ (fst p) × U₂ (snd p) → Σ (S₁ × S₂) (λ q → q ∈ S × (le₁ (fst p) (fst q) × le₂ (snd p) (snd q))) →
            Σ (S₁ × S₂) (λ q → q ∈ S × prodLe T₁ T₂ p q)
    found p _ (q , hq , l1 , l2) = q , hq , (l1 , l2)
    hyp : (p : S₁ × S₂) → U₁ (fst p) × U₂ (snd p) → (P₁ P₂ : List (S₁ × S₂)) → ((q : _) → q ∈ S → q ∈ P₁ ⊎ q ∈ P₂) →
          Σ _ (λ q → q ∈ P₁ × le₁ (fst p) (fst q)) ⊎ Σ _ (λ q → q ∈ P₂ × le₂ (snd p) (snd q))
    hyp p (hp1 , hp2) P₁ P₂ hdecomp with hS S₁' S₂' hdecomp-iff
      where
      S₁' S₂' : List (S₁ × S₂)
      S₁' = filter (inS S) P₁
      S₂' = filter (inS S) P₂
      hdecomp-iff : (q : S₁ × S₂) → (q ∈ S) ↔ (q ∈ S₁' ⊎ q ∈ S₂')
      hdecomp-iff q = mk↔ fwd bwd
        where
        fwd : q ∈ S → q ∈ S₁' ⊎ q ∈ S₂'
        fwd hq with hdecomp q hq
        ... | inl h₁ = inl (mem-filter-from (inS S) P₁ h₁ (isYes-of (decMem dP q S) hq))
        ... | inr h₂ = inr (mem-filter-from (inS S) P₂ h₂ (isYes-of (decMem dP q S) hq))
        bwd : q ∈ S₁' ⊎ q ∈ S₂' → q ∈ S
        bwd (inl h) = yes-of-isYes (decMem dP q S) (snd (mem-filter-to (inS S) P₁ h))
        bwd (inr h) = yes-of-isYes (decMem dP q S) (snd (mem-filter-to (inS S) P₂ h))
    ... | inl hF₁ = inl (q , fst (mem-filter-to (inS S) P₁ hq-S₁') , subst (λ t → le₁ (fst p) t) (sym hq-eq) hs-le)
      where
      S₁' : List (S₁ × S₂)
      S₁' = filter (inS S) P₁
      sub : List (S₁ × S₂)
      sub = filter (inS S₁') S
      hFsub : F w₁ (map fst sub)
      hFsub = upper-closed w₁ (map fst S₁') hF₁ (map fst sub) lo
        where
        lo : listLowerOrder le₁ (map fst S₁') (map fst sub)
        lo x hx with mem-map-to fst S₁' hx
        ... | y , hyS₁' , hy-eq = x , mem-map-from fst sub (y , mem-filter-from (inS S₁') S (yes-of-isYes (decMem dP y S) (snd (mem-filter-to (inS S) P₁ hyS₁'))) (isYes-of (decMem dP y S₁') hyS₁') , hy-eq) , FormalTopology.le-refl T₁ x
      hsub-D₀ : sub ∈ D₀
      hsub-D₀ = mem-filter-from (λ sub → isYesD (dF₁ (map fst sub))) (subl S) (filter-mem-subl (inS S₁') S) (isYes-of (dF₁ (map fst sub)) hFsub)
      mt = meetAt le₁ fam₁ D₀ hp1 hsub-D₀
      s = fst mt
      hs-le : le₁ (fst p) s
      hs-le = snd (snd mt)
      mq = mem-map-to fst sub (fst (snd mt))
      q = fst mq
      hq-eq : fst q ≡ s
      hq-eq = snd (snd mq)
      hq-S₁' : q ∈ S₁'
      hq-S₁' = yes-of-isYes (decMem dP q S₁') (snd (mem-filter-to (inS S₁') S (fst (snd mq))))
    ... | inr hF₂ = inr (q , fst (mem-filter-to (inS S) P₂ hq-S₂') , subst (λ t → le₂ (snd p) t) (sym hq-eq) hs-le)
      where
      S₂' : List (S₁ × S₂)
      S₂' = filter (inS S) P₂
      sub : List (S₁ × S₂)
      sub = filter (inS S₂') S
      hFsub : F w₂ (map snd sub)
      hFsub = upper-closed w₂ (map snd S₂') hF₂ (map snd sub) lo
        where
        lo : listLowerOrder le₂ (map snd S₂') (map snd sub)
        lo x hx with mem-map-to snd S₂' hx
        ... | y , hyS₂' , hy-eq = x , mem-map-from snd sub (y , mem-filter-from (inS S₂') S (yes-of-isYes (decMem dP y S) (snd (mem-filter-to (inS S) P₂ hyS₂'))) (isYes-of (decMem dP y S₂') hyS₂') , hy-eq) , FormalTopology.le-refl T₂ x
      hsub-D₀₀ : sub ∈ D₀₀
      hsub-D₀₀ = mem-filter-from (λ sub → isYesD (dF₂ (map snd sub))) (subl S) (filter-mem-subl (inS S₂') S) (isYes-of (dF₂ (map snd sub)) hFsub)
      mt = meetAt le₂ fam₂ D₀₀ hp2 hsub-D₀₀
      s = fst mt
      hs-le : le₂ (snd p) s
      hs-le = snd (snd mt)
      mq = mem-map-to snd sub (fst (snd mt))
      q = fst mq
      hq-eq : snd q ≡ s
      hq-eq = snd (snd mq)
      hq-S₂' : q ∈ S₂'
      hq-S₂' = yes-of-isYes (decMem dP q S₂') (snd (mem-filter-to (inS S₂') S (fst (snd mq))))

------------------------------------------------------------------------
-- PART T4: prodF-cover-closure-head (the head case of the cover closure of prodF).

decAnd : {A B : Set} → Dec A → Dec B → Dec (A × B)
decAnd (yes a) (yes b) = yes (a , b)
decAnd (yes a) (no nb) = no (λ p → nb (snd p))
decAnd (no na) _ = no (λ p → na (fst p))

module _ (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂)
         (w₁ : CompactWitness T₁ (basicCov O₁)) (w₂ : CompactWitness T₂ (basicCov O₂))
         (d₁ : DecEq (FormalTopology.S T₁)) (d₂ : DecEq (FormalTopology.S T₂))
         (dF₁ : (L : List (FormalTopology.S T₁)) → Dec (F w₁ L)) (dF₂ : (L : List (FormalTopology.S T₂)) → Dec (F w₂ L)) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂
    le₁ = FormalTopology.le T₁
    le₂ = FormalTopology.le T₂
    PF = prodF T₁ T₂ O₁ O₂ w₁ w₂
    dP : DecEq (S₁ × S₂)
    dP = decPair d₁ d₂
    inS : List (S₁ × S₂) → S₁ × S₂ → Bool
    inS L x = isYesD (decMem dP x L)
    outS : List (S₁ × S₂) → S₁ × S₂ → Bool
    outS L x = not (inS L x)

  -- some q ∈ L with fst q ≡ v, or none; and for all v ∈ M, or a v ∈ M with none.
  decHit : (L : List (S₁ × S₂)) (v : S₁) → Σ (S₁ × S₂) (λ q → q ∈ L × fst q ≡ v) ⊎ ((q : S₁ × S₂) → q ∈ L → ¬ (fst q ≡ v))
  decHit [] v = inr (λ q ())
  decHit (q ∷ L) v with d₁ (fst q) v
  ... | yes e = inl (q , here , e)
  ... | no ne with decHit L v
  ...   | inl (q' , hq' , e) = inl (q' , there hq' , e)
  ...   | inr none = inr (λ { q' here → ne ; q' (there hq') → none q' hq' })

  allHit : (L : List (S₁ × S₂)) (M : List S₁) →
    ((v : S₁) → v ∈ M → Σ (S₁ × S₂) (λ q → q ∈ L × fst q ≡ v)) ⊎ Σ S₁ (λ v → v ∈ M × ((q : S₁ × S₂) → q ∈ L → ¬ (fst q ≡ v)))
  allHit L [] = inl (λ v ())
  allHit L (v ∷ M) with decHit L v
  ... | inr none = inr (v , here , none)
  ... | inl hit with allHit L M
  ...   | inl all = inl (λ { u here → hit ; u (there hu) → all u hu })
  ...   | inr (u , hu , nu) = inr (u , there hu , nu)

  prodF-cover-closure-head : {a : S₁ × S₂} {U : Pred (S₁ × S₂)} {T' : List (S₁ × S₂)} → opProdBasicCov O₁ O₂ a U → PF (a ∷ T') →
    Σ (List (S₁ × S₂)) (λ V₀ → ((x : S₁ × S₂) → x ∈ V₀ → U x) × PF (V₀ ++ T'))
  prodF-cover-closure-head {a} {U} {T'} (U₁ ,₁ (U₂ ,₁ (hU₁ ,₁ (hU₂ ,₁ lift₁ rect)))) hS = V₀ , V₀⊆U , closure
    where
    Pair = List (S₁ × S₂) × List (S₁ × S₂)
    dec : List (S₁ × S₂) → Pair
    dec sub = sub , filter (outS sub) T'
    decomps : List Pair
    decomps = map dec (subl T')
    qD : Pair → Bool
    qD d = isYesD (decAnd (dF₁ (fst a ∷ map fst (fst d))) (dF₂ (snd a ∷ map snd (snd d))))
    D₀ : List Pair
    D₀ = filter qD decomps
    mp : Pair → List S₁ × List S₂
    mp d = map fst (fst d) , map snd (snd d)
    mapped : List (List S₁ × List S₂)
    mapped = map mp D₀
    Ext : List S₁ × List S₂ → Set
    Ext p = Σ (List S₁) (λ V₁ → Σ (List S₂) (λ V₂ → ((x : S₁) → x ∈ V₁ → U₁ x) × ((x : S₂) → x ∈ V₂ → U₂ x) ×
              F w₁ (V₁ ++ fst p) × F w₂ (V₂ ++ snd p)))
    extractD : (d : Pair) → d ∈ D₀ → Ext (mp d)
    extractD d hd = fst c₁ , fst c₂ , fst (snd (snd c₁)) , fst (snd (snd c₂)) , t₁ , t₂
      where
      hFF = yes-of-isYes (decAnd (dF₁ (fst a ∷ map fst (fst d))) (dF₂ (snd a ∷ map snd (snd d)))) (snd (mem-filter-to qD decomps hd))
      c₁ = cover-closure w₁ hU₁ here (fst hFF)
      c₂ = cover-closure w₂ hU₂ here (snd hFF)
      t₁ : F w₁ (fst c₁ ++ map fst (fst d))
      t₁ = upper-closed w₁ (fst c₁ ++ fst (snd c₁)) (snd (snd (snd (snd (snd c₁))))) _ lo
        where
        lo : listLowerOrder le₁ (fst c₁ ++ fst (snd c₁)) (fst c₁ ++ map fst (fst d))
        lo x hx with mem-++-to (fst c₁) (fst (snd c₁)) hx
        ... | inl h = x , mem-++-from (fst c₁) _ (inl h) , FormalTopology.le-refl T₁ x
        ... | inr h with fst (snd (snd (snd (snd c₁)))) x h
        ...   | here , hne = ⊥-elim (hne refl)
        ...   | there hxd , _ = x , mem-++-from (fst c₁) _ (inr hxd) , FormalTopology.le-refl T₁ x
      t₂ : F w₂ (fst c₂ ++ map snd (snd d))
      t₂ = upper-closed w₂ (fst c₂ ++ fst (snd c₂)) (snd (snd (snd (snd (snd c₂))))) _ lo
        where
        lo : listLowerOrder le₂ (fst c₂ ++ fst (snd c₂)) (fst c₂ ++ map snd (snd d))
        lo x hx with mem-++-to (fst c₂) (fst (snd c₂)) hx
        ... | inl h = x , mem-++-from (fst c₂) _ (inl h) , FormalTopology.le-refl T₂ x
        ... | inr h with fst (snd (snd (snd (snd c₂)))) x h
        ...   | here , hne = ⊥-elim (hne refl)
        ...   | there hxd , _ = x , mem-++-from (fst c₂) _ (inr hxd) , FormalTopology.le-refl T₂ x
    hExtract : (p : List S₁ × List S₂) → p ∈ mapped → Ext p
    hExtract p hp with mem-map-to mp D₀ hp
    ... | d , hd , refl = extractD d hd
    bv = buildVStar le₁ le₂ (FormalTopology.le-refl T₁) (FormalTopology.le-refl T₂) (F w₁) (F w₂) (upper-closed w₁) (upper-closed w₂) U₁ U₂ mapped hExtract
    V₁t = fst bv
    V₂t = fst (snd bv)
    hFtot = snd (snd (snd (snd bv)))
    V₀ : List (S₁ × S₂)
    V₀ = flatMap (λ v₁ → map (v₁ ,_) V₂t) V₁t
    V₀⊆U : (x : S₁ × S₂) → x ∈ V₀ → U x
    V₀⊆U x hx with mem-flatMap-to (λ v₁ → map (v₁ ,_) V₂t) V₁t hx
    ... | v₁ , hv₁ , hmap with mem-map-to (v₁ ,_) V₂t hmap
    ...   | v₂ , hv₂ , refl = from (rect (v₁ , v₂)) (fst (snd (snd bv)) v₁ hv₁ , fst (snd (snd (snd bv))) v₂ hv₂)
    closure : PF (V₀ ++ T')
    closure X Y hdV = result
      where
      X-T T'c : List (S₁ × S₂)
      X-T = filter (inS X) T'
      T'c = filter (outS X-T) T'
      split : (p : S₁ × S₂) → p ∈ T' → p ∈ X ⊎ p ∈ Y
      split p hp = to (hdV p) (mem-++-from V₀ T' (inr hp))
      hXT-in : (p : S₁ × S₂) → p ∈ X-T → (p ∈ T') × (p ∈ X)
      hXT-in p hp = fst (mem-filter-to (inS X) T' hp) , yes-of-isYes (decMem dP p X) (snd (mem-filter-to (inS X) T' hp))
      hTc-in : (p : S₁ × S₂) → p ∈ T'c → (p ∈ T') × (p ∈ Y)
      hTc-in p hp with split p (fst (mem-filter-to (outS X-T) T' hp))
      ... | inr hY = fst (mem-filter-to (outS X-T) T' hp) , hY
      ... | inl hX = ⊥-elim (to (bnot-decide-eq-true-iff (decMem dP p X-T)) (snd (mem-filter-to (outS X-T) T' hp))
                       (mem-filter-from (inS X) T' (fst (mem-filter-to (outS X-T) T' hp)) (isYes-of (decMem dP p X) hX)))
      toT : (q : S₁ × S₂) → q ∈ T' → q ∈ X-T ⊎ q ∈ T'c
      toT q hq with decMem dP q X-T in eq
      ... | yes h = inl h
      ... | no _ = inr (mem-filter-from (outS X-T) T' hq (cong (λ d → not (isYesD d)) eq))
      covI : (q : S₁ × S₂) → (q ∈ (a ∷ T')) ↔ (q ∈ (a ∷ X-T) ⊎ q ∈ T'c)
      covI q = mk↔ fwd bwd
        where
        fwd : q ∈ (a ∷ T') → q ∈ (a ∷ X-T) ⊎ q ∈ T'c
        fwd here = inl here
        fwd (there hq) with toT q hq
        ... | inl h = inl (there h)
        ... | inr h = inr h
        bwd : q ∈ (a ∷ X-T) ⊎ q ∈ T'c → q ∈ (a ∷ T')
        bwd (inl here) = here
        bwd (inl (there h)) = there (fst (hXT-in q h))
        bwd (inr h) = there (fst (hTc-in q h))
      covII : (q : S₁ × S₂) → (q ∈ (a ∷ T')) ↔ (q ∈ X-T ⊎ q ∈ (a ∷ T'c))
      covII q = mk↔ fwd bwd
        where
        fwd : q ∈ (a ∷ T') → q ∈ X-T ⊎ q ∈ (a ∷ T'c)
        fwd here = inr here
        fwd (there hq) with toT q hq
        ... | inl h = inl h
        ... | inr h = inr (there h)
        bwd : q ∈ X-T ⊎ q ∈ (a ∷ T'c) → q ∈ (a ∷ T')
        bwd (inl h) = there (fst (hXT-in q h))
        bwd (inr here) = here
        bwd (inr (there h)) = there (fst (hTc-in q h))
      eqI = hS (a ∷ X-T) T'c covI
      eqII = hS X-T (a ∷ T'c) covII
      liftXT : F w₁ (map fst X-T) → F w₁ (map fst X)
      liftXT h = upper-closed w₁ (map fst X-T) h (map fst X) lo
        where
        lo : listLowerOrder le₁ (map fst X-T) (map fst X)
        lo x hx with mem-map-to fst X-T hx
        ... | q , hq , hqx = x , mem-map-from fst X (q , snd (hXT-in q hq) , hqx) , FormalTopology.le-refl T₁ x
      liftTc : F w₂ (map snd T'c) → F w₂ (map snd Y)
      liftTc h = upper-closed w₂ (map snd T'c) h (map snd Y) lo
        where
        lo : listLowerOrder le₂ (map snd T'c) (map snd Y)
        lo x hx with mem-map-to snd T'c hx
        ... | q , hq , hqx = x , mem-map-from snd Y (q , snd (hTc-in q hq) , hqx) , FormalTopology.le-refl T₂ x
      result : F w₁ (map fst X) ⊎ F w₂ (map snd Y)
      result with decAnd (dF₁ (fst a ∷ map fst X-T)) (dF₂ (snd a ∷ map snd T'c))
      ... | no hD₀ with dF₁ (fst a ∷ map fst X-T)
      ...   | yes hF₁c = case-ii eqII
        where
        case-ii : F w₁ (map fst X-T) ⊎ F w₂ (snd a ∷ map snd T'c) → F w₁ (map fst X) ⊎ F w₂ (map snd Y)
        case-ii (inl h) = inl (liftXT h)
        case-ii (inr h) = ⊥-elim (hD₀ (hF₁c , h))
      ...   | no nF₁ = case-i eqI
        where
        case-i : F w₁ (fst a ∷ map fst X-T) ⊎ F w₂ (map snd T'c) → F w₁ (map fst X) ⊎ F w₂ (map snd Y)
        case-i (inl h) = ⊥-elim (nF₁ h)
        case-i (inr h) = inr (liftTc h)
      result | yes hD₀ = sub (allHit X-V V₁t)
        where
        X-V : List (S₁ × S₂)
        X-V = filter (inS V₀) X
        hD₀mem : (X-T , T'c) ∈ D₀
        hD₀mem = mem-filter-from qD decomps (mem-map-from dec (subl T') (X-T , filter-mem-subl (inS X) T' , refl))
                   (isYes-of (decAnd (dF₁ (fst a ∷ map fst X-T)) (dF₂ (snd a ∷ map snd T'c))) hD₀)
        hFt = hFtot (map fst X-T , map snd T'c) (mem-map-from mp D₀ ((X-T , T'c) , hD₀mem , refl))
        sub : ((v : S₁) → v ∈ V₁t → Σ (S₁ × S₂) (λ q → q ∈ X-V × fst q ≡ v)) ⊎ Σ S₁ (λ v → v ∈ V₁t × ((q : S₁ × S₂) → q ∈ X-V → ¬ (fst q ≡ v))) →
              F w₁ (map fst X) ⊎ F w₂ (map snd Y)
        sub (inl all) = inl (upper-closed w₁ (V₁t ++ map fst X-T) (fst hFt) (map fst X) lo)
          where
          lo : listLowerOrder le₁ (V₁t ++ map fst X-T) (map fst X)
          lo x hx with mem-++-to V₁t (map fst X-T) hx
          ... | inl hxV = x , mem-map-from fst X (fst (all x hxV) , fst (mem-filter-to (inS V₀) X (fst (snd (all x hxV)))) , snd (snd (all x hxV))) ,
                          FormalTopology.le-refl T₁ x
          ... | inr hxXT with mem-map-to fst X-T hxXT
          ...   | q , hq , hqx = x , mem-map-from fst X (q , snd (hXT-in q hq) , hqx) , FormalTopology.le-refl T₁ x
        sub (inr (v* , hv*t , hv*not)) = inr (upper-closed w₂ (V₂t ++ map snd T'c) (snd hFt) (map snd Y) lo)
          where
          inYV : (v₂ : S₂) → v₂ ∈ V₂t → (v* , v₂) ∈ Y
          inYV v₂ hv₂ with to (hdV (v* , v₂)) (mem-++-from V₀ T' (inl hpairV₀))
            where
            hpairV₀ : (v* , v₂) ∈ V₀
            hpairV₀ = mem-flatMap-from (λ v₁ → map (v₁ ,_) V₂t) V₁t (v* , hv*t , mem-map-from (v* ,_) V₂t (v₂ , hv₂ , refl))
          ... | inr hY = hY
          ... | inl hX = ⊥-elim (hv*not (v* , v₂) (mem-filter-from (inS V₀) X hX
                  (isYes-of (decMem dP (v* , v₂) V₀) (mem-flatMap-from (λ v₁ → map (v₁ ,_) V₂t) V₁t (v* , hv*t , mem-map-from (v* ,_) V₂t (v₂ , hv₂ , refl))))) refl)
          lo : listLowerOrder le₂ (V₂t ++ map snd T'c) (map snd Y)
          lo x hx with mem-++-to V₂t (map snd T'c) hx
          ... | inl hxV₂ = x , mem-map-from snd Y ((v* , x) , inYV x hxV₂ , refl) , FormalTopology.le-refl T₂ x
          ... | inr hxCT with mem-map-to snd T'c hxCT
          ...   | q , hq , hqx = x , mem-map-from snd Y (q , snd (hTc-in q hq) , hqx) , FormalTopology.le-refl T₂ x

------------------------------------------------------------------------
-- PART T5: prodF-set-invariant, prodF-cover-closure, prodWitness, tychonoff-binary, the Unit × Bool example.

notYes : {P : Set} (d : Dec P) → ¬ P → not (isYesD d) ≡ true
notYes (yes p) np = ⊥-elim (np p)
notYes (no _) _ = refl

notOfNotYes : {P : Set} (d : Dec P) → not (isYesD d) ≡ true → ¬ P
notOfNotYes (yes p) ()
notOfNotYes (no np) _ = np

module _ (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂)
         (w₁ : CompactWitness T₁ (basicCov O₁)) (w₂ : CompactWitness T₂ (basicCov O₂)) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂

  -- prodF depends only on the membership of the list (order and repetition do not matter).
  prodF-set-invariant : (S T : List (S₁ × S₂)) → ((x : S₁ × S₂) → (x ∈ S) ↔ (x ∈ T)) →
    prodF T₁ T₂ O₁ O₂ w₁ w₂ S ↔ prodF T₁ T₂ O₁ O₂ w₁ w₂ T
  prodF-set-invariant S T h = mk↔
    (λ hS P₁ P₂ hc → hS P₁ P₂ (λ p → mk↔ (λ x → to (hc p) (to (h p) x)) (λ x → from (h p) (from (hc p) x))))
    (λ hT P₁ P₂ hc → hT P₁ P₂ (λ p → mk↔ (λ x → to (hc p) (from (h p) x)) (λ x → to (h p) (from (hc p) x))))

module _ (T₁ T₂ : FormalTopology) (O₁ : OperationalFormalTopology T₁) (O₂ : OperationalFormalTopology T₂)
         (w₁ : CompactWitness T₁ (basicCov O₁)) (w₂ : CompactWitness T₂ (basicCov O₂))
         (d₁ : DecEq (FormalTopology.S T₁)) (d₂ : DecEq (FormalTopology.S T₂))
         (dl₁ : DecRel (FormalTopology.le T₁)) (dl₂ : DecRel (FormalTopology.le T₂))
         (dF₁ : (L : List (FormalTopology.S T₁)) → Dec (F w₁ L)) (dF₂ : (L : List (FormalTopology.S T₂)) → Dec (F w₂ L)) where
  private
    S₁ = FormalTopology.S T₁
    S₂ = FormalTopology.S T₂
    PF = prodF T₁ T₂ O₁ O₂ w₁ w₂
    dP : DecEq (S₁ × S₂)
    dP = decPair d₁ d₂

  -- The cover closure at any member a ∈ S, reduced to the head case through set invariance.
  prodF-cover-closure : {a : S₁ × S₂} {U : Pred (S₁ × S₂)} {S : List (S₁ × S₂)} →
    opProdBasicCov O₁ O₂ a U → a ∈ S → PF S →
    Σ (List (S₁ × S₂)) (λ V₀ → Σ (List (S₁ × S₂)) (λ S' →
      ((x : S₁ × S₂) → x ∈ V₀ → U x) ×
      ((y : S₁ × S₂) → y ∈ S → ¬ (y ≡ a) → y ∈ S') ×
      ((y : S₁ × S₂) → y ∈ S' → (y ∈ S) × ¬ (y ≡ a)) ×
      PF (V₀ ++ S')))
  prodF-cover-closure {a} {U} {S} hb haS hS =
    fst hd , S' , fst (snd hd) ,
    (λ y hy hne → mem-filter-from p S hy (notYes (dP y a) hne)) ,
    (λ y hy → fst (mem-filter-to p S hy) , notOfNotYes (dP y a) (snd (mem-filter-to p S hy))) ,
    snd (snd hd)
    where
    p : S₁ × S₂ → Bool
    p x = not (isYesD (dP x a))
    S' : List (S₁ × S₂)
    S' = filter p S
    hSame : (x : S₁ × S₂) → (x ∈ S) ↔ (x ∈ (a ∷ S'))
    hSame x = mk↔ fwd bwd
      where
      fwd : x ∈ S → x ∈ (a ∷ S')
      fwd hx with dP x a
      ... | yes refl = here
      ... | no ne = there (mem-filter-from p S hx (notYes (dP x a) ne))
      bwd : x ∈ (a ∷ S') → x ∈ S
      bwd here = haS
      bwd (there h) = fst (mem-filter-to p S h)
    hd = prodF-cover-closure-head T₁ T₂ O₁ O₂ w₁ w₂ d₁ d₂ dF₁ dF₂ hb (to (prodF-set-invariant T₁ T₂ O₁ O₂ w₁ w₂ S (a ∷ S') hSame) hS)

  -- The product compactness witness, F = prodF.
  prodWitness : CompactWitness (prod T₁ T₂) (basicCov (instProd O₁ O₂))
  prodWitness = record
    { F = PF
    ; upper-closed = prodF-upper-closed T₁ T₂ O₁ O₂ w₁ w₂ dl₁ dl₂
    ; inhabited = prodF-inhabited T₁ T₂ O₁ O₂ w₁ w₂ d₁ d₂
    ; cover-closure = prodF-cover-closure
    ; generators-covered = prodF-generators-covered T₁ T₂ O₁ O₂ w₁ w₂ d₁ d₂ dl₁ dl₂ dF₁ dF₂ }

  -- BINARY TYCHONOFF (Vickers 2006, Thm 19, constructive): the product of compact formal topologies is compact.
  tychonoff-binary : CompactWitness (prod T₁ T₂) (basicCov (instProd O₁ O₂))
  tychonoff-binary = prodWitness

-- The example: Unit × Bool. (Lean: no abstract OperationalCompact for products — listLowerOrder is one-directional;
-- the concrete instance has IsOperational = ⊤ on both sides.)
decUnit : DecEq ⊤
decUnit tt tt = yes refl

decBool : DecEq Bool
decBool true true = yes refl
decBool true false = no (λ ())
decBool false true = no (λ ())
decBool false false = yes refl

unitWitness : CompactWitness unitFormalTopology (basicCov unitOperationalFormalTopology)
unitWitness = witness instUnitOperationalCompact

boolWitness : CompactWitness boolFormalTopology (basicCov boolOperationalFormalTopology)
boolWitness = witness instBoolOperationalCompact

instUnitBoolProductOperationalCompact :
  OperationalCompact (prod unitFormalTopology boolFormalTopology) (instProd unitOperationalFormalTopology boolOperationalFormalTopology)
instUnitBoolProductOperationalCompact = record
  { witness = prodWitness unitFormalTopology boolFormalTopology unitOperationalFormalTopology boolOperationalFormalTopology
                unitWitness boolWitness decUnit decBool (λ _ _ → yes tt) decBool
                (λ _ → yes tt) (λ S → decAnd (decMem decBool true S) (decMem decBool false S))
  ; witness-operational = λ _ _ _ _ → tt , tt
  ; witness-describable = λ S _ → listToDescribable S }
