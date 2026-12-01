-- VR.Forms.Conservativity — Theorem III.1, the abstract propositional floor: if π of every T₁-axiom is T₀-provable,
-- every operational formula provable in the two-register theory is provable in the operational one.
-- Twin of ../VR/VRCycle/VR/Forms/Conservativity.lean. (Lean: theories T : Form At → Prop; here → Set.)
module VR.Forms.Conservativity where

open import Prelude.Base using (_≡_; refl; cong₂)
open import Prelude.Level

-- Propositional formulas over atoms, with falsum and implication.
data Form {a : Level} (At : Set a) : Set a where
  atom : At → Form At
  bot : Form At
  imp : Form At → Form At → Form At

-- Embed an operational formula into the two-register language.
embed : {a b : Level} {A : Set a} {B : Set b} → Form A → Form (A ⊎ℓ B)
embed (atom x) = atom (inl x)
embed bot = bot
embed (imp p q) = imp (embed p) (embed q)

-- The translation π: a formal atom goes to its operational meaning; the rest is preserved.
piTr : {a b : Level} {A : Set a} {B : Set b} → (B → Form A) → Form (A ⊎ℓ B) → Form A
piTr tr (atom (inl x)) = atom x
piTr tr (atom (inr y)) = tr y
piTr tr bot = bot
piTr tr (imp p q) = imp (piTr tr p) (piTr tr q)

-- π is a left inverse of embed.
piTr-embed : {a b : Level} {A : Set a} {B : Set b} (tr : B → Form A) (φ : Form A) → piTr tr (embed φ) ≡ φ
piTr-embed tr (atom x) = refl
piTr-embed tr bot = refl
piTr-embed tr (imp p q) = cong₂ imp (piTr-embed tr p) (piTr-embed tr q)

-- Classical propositional provability from a theory T: K, S, Peirce, MP, axioms.
data Provable {a t : Level} {At : Set a} (T : Form At → Set t) : Form At → Set (a ⊔ t) where
  ax : {φ : Form At} → T φ → Provable T φ
  k : {φ ψ : Form At} → Provable T (imp φ (imp ψ φ))
  s : {φ ψ χ : Form At} → Provable T (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  peirce : {φ ψ : Form At} → Provable T (imp (imp (imp φ ψ) φ) φ)
  mp : {φ ψ : Form At} → Provable T (imp φ ψ) → Provable T φ → Provable T ψ

-- THE π-TRANSLATION LEMMA.
piTr-provable : {a b t₁ t₀ : Level} {A : Set a} {B : Set b} (tr : B → Form A) (T₁ : Form (A ⊎ℓ B) → Set t₁) (T₀ : Form A → Set t₀) →
  ((α : Form (A ⊎ℓ B)) → T₁ α → Provable T₀ (piTr tr α)) → {ψ : Form (A ⊎ℓ B)} → Provable T₁ ψ → Provable T₀ (piTr tr ψ)
piTr-provable tr T₁ T₀ hax (ax h) = hax _ h
piTr-provable tr T₁ T₀ hax k = k
piTr-provable tr T₁ T₀ hax s = s
piTr-provable tr T₁ T₀ hax peirce = peirce
piTr-provable tr T₁ T₀ hax (mp h₁ h₂) = mp (piTr-provable tr T₁ T₀ hax h₁) (piTr-provable tr T₁ T₀ hax h₂)

substP : {a b : Level} {A : Set a} (P : A → Set b) {x y : A} → x ≡ y → P x → P y
substP P refl p = p

-- CONSERVATIVITY (Theorem III.1, propositional floor): the formal register proves no new operational theorems.
conservativity : {a b t₁ t₀ : Level} {A : Set a} {B : Set b} (tr : B → Form A) (T₁ : Form (A ⊎ℓ B) → Set t₁) (T₀ : Form A → Set t₀) →
  ((α : Form (A ⊎ℓ B)) → T₁ α → Provable T₀ (piTr tr α)) → (φ : Form A) → Provable T₁ (embed φ) → Provable T₀ φ
conservativity tr T₁ T₀ hax φ h = substP (Provable T₀) (piTr-embed tr φ) (piTr-provable tr T₁ T₀ hax h)
