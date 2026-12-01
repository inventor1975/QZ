-- VR.Topology.Operational — operational formal topology: describable families (an explicit enumeration ℕ → Maybe A,
-- data, not Prop) and the operational cover, every step of which is operational and describable.
-- Twin of ../VR/VRCycle/VR/Topology/Operational.lean. The operational cover lives in Set₁ (see FormalTopology).
module VR.Topology.Operational where

open import Prelude.Base
open import Prelude.Nat
open import VR.Prelude.Pred
open import VR.Apparatus.Wrapping
open import VR.Continuum.ListCore using (halve; halve-double; halve-double-succ)
open import VR.Topology.FormalTopology

-- A describable family: an enumeration whose just-values are exactly the members.
record IsDescribable {A : Set} (s : Pred A) : Set where
  field
    enumerator : ℕ → Maybe A
    enumerator-some-mem : (n : ℕ) (a : A) → enumerator n ≡ just a → s a
    enumerator-surj : (x : A) → s x → Σ ℕ (λ n → enumerator n ≡ just x)
open IsDescribable public

nothing≢just : {A : Set} {a : A} → ¬ (nothing ≡ just a)
nothing≢just ()

instEmpty : {A : Set} → IsDescribable {A} ∅ₛ
instEmpty = record { enumerator = λ _ → nothing ; enumerator-some-mem = λ n a h → ⊥-elim (nothing≢just h) ; enumerator-surj = λ x () }

instSingleton : {A : Set} (a : A) → IsDescribable ⟦ a ⟧
instSingleton a = record
  { enumerator = λ _ → just a ; enumerator-some-mem = λ n a' h → sym (just-inj h) ; enumerator-surj = λ x hx → 0 , cong just (sym hx) }

boolEnum : ℕ → Maybe Bool
boolEnum zero = just false
boolEnum (suc zero) = just true
boolEnum (suc (suc _)) = nothing

instBoolUniv : IsDescribable {Bool} univ
instBoolUniv = record { enumerator = boolEnum ; enumerator-some-mem = λ n a _ → tt ; enumerator-surj = surj }
  where
  surj : (x : Bool) → ⊤ → Σ ℕ (λ n → boolEnum n ≡ just x)
  surj false _ = 0 , refl
  surj true _ = 1 , refl

instUnitUniv : IsDescribable {⊤} univ
instUnitUniv = record { enumerator = λ _ → just tt ; enumerator-some-mem = λ n a _ → tt ; enumerator-surj = λ { tt _ → 0 , refl } }

-- Binary union of describable families, by interleaving (halve: quotient and parity bit).
binaryUnion : {A : Set} (s t : Pred A) → IsDescribable s → IsDescribable t → IsDescribable (s ∪ t)
binaryUnion {A} s t hs ht = record { enumerator = en ; enumerator-some-mem = mem' ; enumerator-surj = surj }
  where
  pickH : ℕ × Bool → Maybe A
  pickH (q , false) = enumerator hs q
  pickH (q , true) = enumerator ht q
  en : ℕ → Maybe A
  en n = pickH (halve n)
  mem' : (n : ℕ) (a : A) → en n ≡ just a → (s ∪ t) a
  mem' n a h with halve n
  ... | q , false = inl (enumerator-some-mem hs q a h)
  ... | q , true = inr (enumerator-some-mem ht q a h)
  surj : (x : A) → (s ∪ t) x → Σ ℕ (λ n → en n ≡ just x)
  surj x (inl h) = (fst (enumerator-surj hs x h) + fst (enumerator-surj hs x h)) ,
    trans (cong pickH (halve-double (fst (enumerator-surj hs x h)))) (snd (enumerator-surj hs x h))
  surj x (inr h) = suc (fst (enumerator-surj ht x h) + fst (enumerator-surj ht x h)) ,
    trans (cong pickH (halve-double-succ (fst (enumerator-surj ht x h)))) (snd (enumerator-surj ht x h))

-- The operational cover: every step operational and describable.
data OpCoverGen {S : Set} (op : S → Set) (le : S → S → Set) (basicCov : S → Pred S → Set₁) : S → Pred S → Set₁ where
  basic : {a : S} {U : Pred S} → op a → ((b : S) → U b → op b) → IsDescribable U → basicCov a U → OpCoverGen op le basicCov a U
  mem : {a : S} {U : Pred S} → op a → ((b : S) → U b → op b) → IsDescribable U → U a → OpCoverGen op le basicCov a U
  trans' : {a : S} {U V : Pred S} → OpCoverGen op le basicCov a U → ((b : S) → U b → OpCoverGen op le basicCov b V) → OpCoverGen op le basicCov a V
  ref-mono : {a b : S} {U : Pred S} → op a → op b → le a b → OpCoverGen op le basicCov b U → OpCoverGen op le basicCov a U
  local' : {a b : S} {U : Pred S} → op a → op b → le a b → OpCoverGen op le basicCov a U → IsDescribable (below le U b) →
           OpCoverGen op le basicCov a (below le U b)
  meet : {a : S} {U V : Pred S} → OpCoverGen op le basicCov a U → OpCoverGen op le basicCov a V → OpCoverGen op le basicCov a (commonRefinement le U V)

record OperationalFormalTopology (T : FormalTopology) : Set₂ where
  field
    IsOperational : FormalTopology.S T → Set
    basicCov : FormalTopology.S T → Pred (FormalTopology.S T) → Set₁
    op-preserved-by-le : {a b : FormalTopology.S T} → FormalTopology.le T a b → IsOperational a → IsOperational b
open OperationalFormalTopology public

IsOperationalCov : {T : FormalTopology} → OperationalFormalTopology T → FormalTopology.S T → Pred (FormalTopology.S T) → Set₁
IsOperationalCov {T} self a U = OpCoverGen (IsOperational self) (FormalTopology.le T) (basicCov self) a U

opFormalTopologyPredicate : (T : FormalTopology) (self : OperationalFormalTopology T) → PredicateOperationality (FormalTopology.S T) (IsOperational self)
opFormalTopologyPredicate T self = record {}

-- Forgetting operationality: an operational cover is a cover.
toCoverGen : {S : Set} {op : S → Set} {le : S → S → Set} {bc : S → Pred S → Set₁} {a : S} {U : Pred S} →
             OpCoverGen op le bc a U → CoverGen le bc a U
toCoverGen (basic _ _ _ hb) = basic hb
toCoverGen (mem _ _ _ hm) = mem hm
toCoverGen (trans' h₁ h₂) = trans' (toCoverGen h₁) (λ b hb → toCoverGen (h₂ b hb))
toCoverGen (ref-mono _ _ hab h) = ref-mono hab (toCoverGen h)
toCoverGen (local' _ _ hab h _) = local' hab (toCoverGen h)
toCoverGen (meet h₁ h₂) = meet (toCoverGen h₁) (toCoverGen h₂)

-- The induction principle of the operational cover, into any relation with the same closure properties.
toOpCov : {S : Set} {op : S → Set} {le : S → S → Set} {bc : S → Pred S → Set₁} (opCov : S → Pred S → Set₁) →
  ({a : S} {U : Pred S} → op a → ((b : S) → U b → op b) → IsDescribable U → bc a U → opCov a U) →
  ({a : S} {U : Pred S} → op a → ((b : S) → U b → op b) → IsDescribable U → U a → opCov a U) →
  ({a : S} {U V : Pred S} → opCov a U → ((b : S) → U b → opCov b V) → opCov a V) →
  ({a b : S} {U : Pred S} → op a → op b → le a b → opCov b U → opCov a U) →
  ({a b : S} {U : Pred S} → op a → op b → le a b → opCov a U → IsDescribable (below le U b) → opCov a (below le U b)) →
  ({a : S} {U V : Pred S} → opCov a U → opCov a V → opCov a (commonRefinement le U V)) →
  {a : S} {U : Pred S} → OpCoverGen op le bc a U → opCov a U
toOpCov opCov bo mo tr rm lo me (basic ha hU dU hb) = bo ha hU dU hb
toOpCov opCov bo mo tr rm lo me (mem ha hU dU hm) = mo ha hU dU hm
toOpCov opCov bo mo tr rm lo me (trans' h₁ h₂) = tr (toOpCov opCov bo mo tr rm lo me h₁) (λ b hb → toOpCov opCov bo mo tr rm lo me (h₂ b hb))
toOpCov opCov bo mo tr rm lo me (ref-mono ha hb hab h) = rm ha hb hab (toOpCov opCov bo mo tr rm lo me h)
toOpCov opCov bo mo tr rm lo me (local' ha hb hab h dr) = lo ha hb hab (toOpCov opCov bo mo tr rm lo me h) dr
toOpCov opCov bo mo tr rm lo me (meet h₁ h₂) = me (toOpCov opCov bo mo tr rm lo me h₁) (toOpCov opCov bo mo tr rm lo me h₂)

opOfPresentation : (S : Set) (le : S → S → Set) (lr : (a : S) → le a a) (lt : (a b c : S) → le a b → le b c → le a c)
  (bc : S → Pred S → Set₁) (op : S → Set) → ({a b : S} → le a b → op a → op b) →
  OperationalFormalTopology (ofPresentation S le lr lt bc)
opOfPresentation S le lr lt bc op opl = record { IsOperational = op ; basicCov = bc ; op-preserved-by-le = opl }

isOperationalCov-mono : {T : FormalTopology} (self : OperationalFormalTopology T) {a : FormalTopology.S T} {U V : Pred (FormalTopology.S T)} →
  U ⊆ V → ((x : FormalTopology.S T) → V x → IsOperational self x) → IsDescribable V → IsOperationalCov self a U → IsOperationalCov self a V
isOperationalCov-mono self hUV opV descV hopU = trans' hopU (λ b hb → mem (opV b (hUV hb)) opV descV (hUV hb))

unitOperationalFormalTopology : OperationalFormalTopology unitFormalTopology
unitOperationalFormalTopology = record { IsOperational = λ _ → ⊤ ; basicCov = λ _ _ → Lift₁ ⊤ ; op-preserved-by-le = λ _ _ → tt }

boolOperationalFormalTopology : OperationalFormalTopology boolFormalTopology
boolOperationalFormalTopology = record { IsOperational = λ _ → ⊤ ; basicCov = λ a U → Lift₁ (U a) ; op-preserved-by-le = λ _ _ → tt }
