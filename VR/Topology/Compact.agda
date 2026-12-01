-- VR.Topology.Compact — operational compactness by a witness: a family F of finite lists of basic opens, upper-
-- closed under the lower order, inhabited, closed under basic covers member by member, every list a cover.
-- Twin of ../VR/VRCycle/VR/Topology/Compact.lean (markedAsModeBTarget / implies_classical_compact are True
-- placeholders there and here).
module VR.Topology.Compact where

open import Prelude.Base
open import Prelude.List
open import VR.Prelude.Pred hiding (preimage)
open import VR.Continuum.ListCore using (nth; mem-of-nth; nth-of-mem)
open import VR.Topology.FormalTopology
open import VR.Topology.Operational

listLowerOrder : {A : Set} → (A → A → Set) → List A → List A → Set
listLowerOrder le A B = (a : _) → a ∈ A → Σ _ (λ b → b ∈ B × le a b)

listLowerOrder-refl : {A : Set} (le : A → A → Set) → ((a : A) → le a a) → (L : List A) → listLowerOrder le L L
listLowerOrder-refl le refl' L a ha = a , ha , refl' a

listLowerOrder-trans : {A : Set} (le : A → A → Set) → ((a b c : A) → le a b → le b c → le a c) →
  (L M N : List A) → listLowerOrder le L M → listLowerOrder le M N → listLowerOrder le L N
listLowerOrder-trans le tr L M N hLM hMN a ha with hLM a ha
... | b , hb , hab with hMN b hb
...   | c , hc , hbc = c , hc , tr a b c hab hbc

record CompactWitness (T : FormalTopology) (basicCov : FormalTopology.S T → Pred (FormalTopology.S T) → Set₁) : Set₁ where
  field
    F : Pred (List (FormalTopology.S T))
    upper-closed : (A : List (FormalTopology.S T)) → F A → (B : List (FormalTopology.S T)) → listLowerOrder (FormalTopology.le T) A B → F B
    inhabited : Nonempty F
    cover-closure : {a : FormalTopology.S T} {U : Pred (FormalTopology.S T)} {S : List (FormalTopology.S T)} →
      basicCov a U → a ∈ S → F S →
      Σ (List (FormalTopology.S T)) (λ V₀ → Σ (List (FormalTopology.S T)) (λ S' →
        ((x : FormalTopology.S T) → x ∈ V₀ → U x) ×
        ((y : FormalTopology.S T) → y ∈ S → ¬ (y ≡ a) → y ∈ S') ×
        ((y : FormalTopology.S T) → y ∈ S' → (y ∈ S) × ¬ (y ≡ a)) ×
        F (V₀ ++ S')))
    generators-covered : (S : List (FormalTopology.S T)) → F S → (g : FormalTopology.S T) → FormalTopology.cov T g (λ x → x ∈ S)
open CompactWitness public

record OperationalCompact (T : FormalTopology) (O : OperationalFormalTopology T) : Set₁ where
  field
    witness : CompactWitness T (basicCov O)
    witness-operational : (S : List (FormalTopology.S T)) → F witness S → (x : FormalTopology.S T) → x ∈ S → IsOperational O x
    witness-describable : (S : List (FormalTopology.S T)) → F witness S → IsDescribable (λ x → x ∈ S)
open OperationalCompact public

markedAsModeBTarget : (T : FormalTopology) (O : OperationalFormalTopology T) → OperationalCompact T O → ⊤
markedAsModeBTarget T O _ = tt

listToDescribable : {A : Set} (l : List A) → IsDescribable (λ x → x ∈ l)
listToDescribable l = record { enumerator = nth l ; enumerator-some-mem = λ n x h → mem-of-nth l n h ; enumerator-surj = λ x hx → nth-of-mem hx }

instUnitOperationalCompact : OperationalCompact unitFormalTopology unitOperationalFormalTopology
instUnitOperationalCompact = record
  { witness = record
      { F = univ ; upper-closed = λ _ _ _ _ → tt ; inhabited = [] , tt
      ; cover-closure = λ {a} _ _ _ → [] , [] , (λ x ()) , (λ y _ hne → ⊥-elim (hne refl)) , (λ y ()) , tt
      ; generators-covered = λ S _ g → basic (lift₁ tt) }
  ; witness-operational = λ _ _ _ _ → tt
  ; witness-describable = λ S _ → listToDescribable S }

BoolF : Pred (List Bool)
BoolF S = (true ∈ S) × (false ∈ S)

bool-cover-closure : {a : Bool} {U : Pred Bool} {S : List Bool} → Lift₁ (U a) → a ∈ S → BoolF S →
  Σ (List Bool) (λ V₀ → Σ (List Bool) (λ S' → ((x : Bool) → x ∈ V₀ → U x) × ((y : Bool) → y ∈ S → ¬ (y ≡ a) → y ∈ S') ×
    ((y : Bool) → y ∈ S' → (y ∈ S) × ¬ (y ≡ a)) × BoolF (V₀ ++ S')))
bool-cover-closure {true} hb _ hS =
  (true ∷ []) , (false ∷ []) , (λ { x here → lower₁ hb ; x (there ()) }) ,
  (λ { true _ hne → ⊥-elim (hne refl) ; false _ _ → here }) , (λ { y here → snd hS , (λ ()) ; y (there ()) }) , (here , there here)
bool-cover-closure {false} hb _ hS =
  (false ∷ []) , (true ∷ []) , (λ { x here → lower₁ hb ; x (there ()) }) ,
  (λ { false _ hne → ⊥-elim (hne refl) ; true _ _ → here }) , (λ { y here → fst hS , (λ ()) ; y (there ()) }) , (there here , here)

instBoolOperationalCompact : OperationalCompact boolFormalTopology boolOperationalFormalTopology
instBoolOperationalCompact = record
  { witness = record
      { F = BoolF ; upper-closed = uc ; inhabited = (true ∷ false ∷ []) , here , there here
      ; cover-closure = bool-cover-closure ; generators-covered = gc }
  ; witness-operational = λ _ _ _ _ → tt
  ; witness-describable = λ S _ → listToDescribable S }
  where
  uc : (A : List Bool) → BoolF A → (B : List Bool) → listLowerOrder _≡_ A B → BoolF B
  uc A hA B hAB with hAB true (fst hA) | hAB false (snd hA)
  ... | b , hb , refl | b' , hb' , refl = hb , hb'
  gc : (S : List Bool) → BoolF S → (g : Bool) → FormalTopology.cov boolFormalTopology g (λ x → x ∈ S)
  gc S hS true = basic (lift₁ (fst hS))
  gc S hS false = basic (lift₁ (snd hS))

implies-classical-compact : (T : FormalTopology) (bc : FormalTopology.S T → Pred (FormalTopology.S T) → Set₁) → CompactWitness T bc → ⊤
implies-classical-compact T bc _ = tt
