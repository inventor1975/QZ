-- ZTL.Signature — ZTL's separation from the three-valued family is the broken involution, proved structurally.
-- Twin of ../ZTL/lean/Signature.lean (Logik2, 2026-11-28).
--   involution-gives-dne   any involutive negation forces ¬¬p ⊨ p (any type, any designated predicate)
--   ztl-not-involutive     ZTL's negation is not involutive
--   ztl-dne-witness        the cell: ¬¬Z = T while Z ≠ T
--   ztl-breaks-dne         some value has ¬¬x designated and x not
--   signature              the three together (a Set₁ statement: it quantifies over all types)
module ZTL.Signature where

open import Prelude.Base
open import Prelude.Level using (_×ℓ_) renaming (_,_ to _,ℓ_)
open import ZTL.Values

subst' : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst' P refl p = p

involution-gives-dne : {α : Set} (neg : α → α) (D : α → Set) → ((x : α) → neg (neg x) ≡ x) →
                       (x : α) → D (neg (neg x)) → D x
involution-gives-dne neg D inv x h = subst' D (inv x) h

ZT : ¬ (Z ≡ T)
ZT ()

ztl-not-involutive : ¬ ((x : V) → znot (znot x) ≡ x)
ztl-not-involutive h = ZT (trans (sym (h Z)) ax-notnot-Z)

ztl-dne-witness : (znot (znot Z) ≡ T) × ¬ (Z ≡ T)
ztl-dne-witness = ax-notnot-Z , ZT

ztl-breaks-dne : Σ V (λ x → (znot (znot x) ≡ T) × ¬ (x ≡ T))
ztl-breaks-dne = Z , ztl-dne-witness

signature : ((α : Set) (neg : α → α) (D : α → Set) → ((x : α) → neg (neg x) ≡ x) → (x : α) → D (neg (neg x)) → D x)
          ×ℓ ((¬ ((x : V) → znot (znot x) ≡ x))
          × Σ V (λ x → (znot (znot x) ≡ T) × ¬ (x ≡ T)))
signature = (λ _ neg D inv → involution-gives-dne neg D inv) ,ℓ (ztl-not-involutive , ztl-breaks-dne)
