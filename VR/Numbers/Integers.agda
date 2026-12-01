-- VR.Numbers.Integers — ℤ_VR as an operational superstructure: a ⊖ b is a syntactic record of "subtract b from a",
-- not a pair object; identity is intEq (a + d = b + c); +, ×, −, negation respect it; every expression has a
-- canonical form. Twin of ../VR/VRCycle/VR/Numbers/Integers.lean (DOI 10.5281/zenodo.20272025).
module VR.Numbers.Integers where

open import Prelude.Base
open import VR.Arithmetic.Core

data IntExpr : Set where
  mk : VRObj → VRObj → IntExpr

mk-eq-iff : {a b c d : VRObj} → (mk a b ≡ mk c d) ↔ ((a ≡ c) × (b ≡ d))
mk-eq-iff = mk↔ (λ { refl → refl , refl }) (λ { (refl , refl) → refl })

intEq : IntExpr → IntExpr → Set
intEq (mk a b) (mk c d) = vadd a d ≡ vadd b c

vadd-cancel : (a b c : VRObj) → vadd a c ≡ vadd b c → a ≡ b
vadd-cancel a b base h = h
vadd-cancel a b (succ d) h = vadd-cancel a b d (P4-succ-inj _ _ h)

intEq-refl : (e : IntExpr) → intEq e e
intEq-refl (mk a b) = T1-vadd-comm a b

intEq-symm : (e f : IntExpr) → intEq e f → intEq f e
intEq-symm (mk a b) (mk c d) h = trans (T1-vadd-comm c b) (trans (sym h) (T1-vadd-comm a d))

intEq-trans : (e f g : IntExpr) → intEq e f → intEq f g → intEq e g
intEq-trans (mk a b) (mk c d) (mk e' f') h1 h2 = vadd-cancel (vadd a f') (vadd b e') d
  (begin
    vadd (vadd a f') d  ≡⟨ T2-vadd-assoc a f' d ⟩
    vadd a (vadd f' d)  ≡⟨ cong (vadd a) (T1-vadd-comm f' d) ⟩
    vadd a (vadd d f')  ≡⟨ sym (T2-vadd-assoc a d f') ⟩
    vadd (vadd a d) f'  ≡⟨ cong (λ x → vadd x f') h1 ⟩
    vadd (vadd b c) f'  ≡⟨ T2-vadd-assoc b c f' ⟩
    vadd b (vadd c f')  ≡⟨ cong (vadd b) h2 ⟩
    vadd b (vadd d e')  ≡⟨ cong (vadd b) (T1-vadd-comm d e') ⟩
    vadd b (vadd e' d)  ≡⟨ sym (T2-vadd-assoc b e' d) ⟩
    vadd (vadd b e') d  ∎)

iadd imul isub : IntExpr → IntExpr → IntExpr
iadd (mk a b) (mk c d) = mk (vadd a c) (vadd b d)
imul (mk a b) (mk c d) = mk (vadd (vmul a c) (vmul b d)) (vadd (vmul a d) (vmul b c))
isub (mk a b) (mk c d) = mk (vadd a d) (vadd b c)

ineg : IntExpr → IntExpr
ineg (mk a b) = mk b a

isub-via-iadd-ineg : (e f : IntExpr) → isub e f ≡ iadd e (ineg f)
isub-via-iadd-ineg (mk a b) (mk c d) = refl

vadd-swap : (a b c d : VRObj) → vadd (vadd a b) (vadd c d) ≡ vadd (vadd a c) (vadd b d)
vadd-swap a b c d = begin
  vadd (vadd a b) (vadd c d)  ≡⟨ T2-vadd-assoc a b (vadd c d) ⟩
  vadd a (vadd b (vadd c d))  ≡⟨ cong (vadd a) (sym (T2-vadd-assoc b c d)) ⟩
  vadd a (vadd (vadd b c) d)  ≡⟨ cong (vadd a) (cong (λ x → vadd x d) (T1-vadd-comm b c)) ⟩
  vadd a (vadd (vadd c b) d)  ≡⟨ cong (vadd a) (T2-vadd-assoc c b d) ⟩
  vadd a (vadd c (vadd b d))  ≡⟨ sym (T2-vadd-assoc a c (vadd b d)) ⟩
  vadd (vadd a c) (vadd b d)  ∎

vmul-distrib-right : (a b c : VRObj) → vmul (vadd a b) c ≡ vadd (vmul a c) (vmul b c)
vmul-distrib-right a b base = refl
vmul-distrib-right a b (succ d) =
  trans (cong (λ x → vadd x (vadd a b)) (vmul-distrib-right a b d)) (vadd-swap (vmul a d) (vmul b d) a b)

ineg-respects : (e f : IntExpr) → intEq e f → intEq (ineg e) (ineg f)
ineg-respects (mk a b) (mk c d) h = sym h

iadd-respects : (e₁ f₁ e₂ f₂ : IntExpr) → intEq e₁ f₁ → intEq e₂ f₂ → intEq (iadd e₁ e₂) (iadd f₁ f₂)
iadd-respects (mk a b) (mk a' b') (mk c d) (mk c' d') h1 h2 = begin
  vadd (vadd a c) (vadd b' d')  ≡⟨ vadd-swap a c b' d' ⟩
  vadd (vadd a b') (vadd c d')  ≡⟨ cong (λ x → vadd x (vadd c d')) h1 ⟩
  vadd (vadd b a') (vadd c d')  ≡⟨ cong (vadd (vadd b a')) h2 ⟩
  vadd (vadd b a') (vadd d c')  ≡⟨ vadd-swap b a' d c' ⟩
  vadd (vadd b d) (vadd a' c')  ∎

imul-left-respects : (a b a' b' c d : VRObj) → vadd a b' ≡ vadd b a' →
                     intEq (imul (mk a b) (mk c d)) (imul (mk a' b') (mk c d))
imul-left-respects a b a' b' c d h1 = begin
  vadd (vadd (vmul a c) (vmul b d)) (vadd (vmul a' d) (vmul b' c))
    ≡⟨ cong (vadd (vadd (vmul a c) (vmul b d))) (T1-vadd-comm (vmul a' d) (vmul b' c)) ⟩
  vadd (vadd (vmul a c) (vmul b d)) (vadd (vmul b' c) (vmul a' d))
    ≡⟨ vadd-swap (vmul a c) (vmul b d) (vmul b' c) (vmul a' d) ⟩
  vadd (vadd (vmul a c) (vmul b' c)) (vadd (vmul b d) (vmul a' d))
    ≡⟨ cong (λ x → vadd x (vadd (vmul b d) (vmul a' d))) hc ⟩
  vadd (vadd (vmul b c) (vmul a' c)) (vadd (vmul b d) (vmul a' d))
    ≡⟨ cong (vadd (vadd (vmul b c) (vmul a' c))) (sym hd) ⟩
  vadd (vadd (vmul b c) (vmul a' c)) (vadd (vmul a d) (vmul b' d))
    ≡⟨ vadd-swap (vmul b c) (vmul a' c) (vmul a d) (vmul b' d) ⟩
  vadd (vadd (vmul b c) (vmul a d)) (vadd (vmul a' c) (vmul b' d))
    ≡⟨ cong (λ x → vadd x (vadd (vmul a' c) (vmul b' d))) (T1-vadd-comm (vmul b c) (vmul a d)) ⟩
  vadd (vadd (vmul a d) (vmul b c)) (vadd (vmul a' c) (vmul b' d)) ∎
  where
  hc : vadd (vmul a c) (vmul b' c) ≡ vadd (vmul b c) (vmul a' c)
  hc = trans (sym (vmul-distrib-right a b' c)) (trans (cong (λ x → vmul x c) h1) (vmul-distrib-right b a' c))
  hd : vadd (vmul a d) (vmul b' d) ≡ vadd (vmul b d) (vmul a' d)
  hd = trans (sym (vmul-distrib-right a b' d)) (trans (cong (λ x → vmul x d) h1) (vmul-distrib-right b a' d))

imul-right-respects : (a b c d c' d' : VRObj) → vadd c d' ≡ vadd d c' →
                      intEq (imul (mk a b) (mk c d)) (imul (mk a b) (mk c' d'))
imul-right-respects a b c d c' d' h2 = begin
  vadd (vadd (vmul a c) (vmul b d)) (vadd (vmul a d') (vmul b c'))
    ≡⟨ vadd-swap (vmul a c) (vmul b d) (vmul a d') (vmul b c') ⟩
  vadd (vadd (vmul a c) (vmul a d')) (vadd (vmul b d) (vmul b c'))
    ≡⟨ cong (λ x → vadd x (vadd (vmul b d) (vmul b c'))) ha ⟩
  vadd (vadd (vmul a d) (vmul a c')) (vadd (vmul b d) (vmul b c'))
    ≡⟨ cong (vadd (vadd (vmul a d) (vmul a c'))) (sym hb) ⟩
  vadd (vadd (vmul a d) (vmul a c')) (vadd (vmul b c) (vmul b d'))
    ≡⟨ vadd-swap (vmul a d) (vmul a c') (vmul b c) (vmul b d') ⟩
  vadd (vadd (vmul a d) (vmul b c)) (vadd (vmul a c') (vmul b d')) ∎
  where
  ha : vadd (vmul a c) (vmul a d') ≡ vadd (vmul a d) (vmul a c')
  ha = trans (sym (T3-vmul-distrib a c d')) (trans (cong (vmul a) h2) (T3-vmul-distrib a d c'))
  hb : vadd (vmul b c) (vmul b d') ≡ vadd (vmul b d) (vmul b c')
  hb = trans (sym (T3-vmul-distrib b c d')) (trans (cong (vmul b) h2) (T3-vmul-distrib b d c'))

imul-respects : (e₁ f₁ e₂ f₂ : IntExpr) → intEq e₁ f₁ → intEq e₂ f₂ → intEq (imul e₁ e₂) (imul f₁ f₂)
imul-respects (mk a b) (mk a' b') (mk c d) (mk c' d') h1 h2 =
  intEq-trans (imul (mk a b) (mk c d)) (imul (mk a' b') (mk c d)) (imul (mk a' b') (mk c' d'))
    (imul-left-respects a b a' b' c d h1) (imul-right-respects a' b' c d c' d' h2)

isub-respects : (e₁ f₁ e₂ f₂ : IntExpr) → intEq e₁ f₁ → intEq e₂ f₂ → intEq (isub e₁ e₂) (isub f₁ f₂)
isub-respects (mk a b) (mk a' b') (mk c d) (mk c' d') h1 h2 =
  iadd-respects (mk a b) (mk a' b') (mk d c) (mk d' c') h1 (ineg-respects (mk c d) (mk c' d') h2)

vadd-comparable : (a b : VRObj) → Σ VRObj (λ n → vadd b n ≡ a) ⊎ Σ VRObj (λ n → vadd a n ≡ b)
vadd-comparable base b = inr (b , vadd-zero-left b)
vadd-comparable (succ a') b with vadd-comparable a' b
... | inl (n , hn) = inl (succ n , cong succ hn)
... | inr (base , hn) = inl (succ base , cong succ (sym hn))
... | inr (succ m , hn) = inr (m , trans (vadd-succ-left a' m) hn)

-- Every expression is a natural or the negation of one.
canonical-form : (e : IntExpr) → Σ VRObj (λ n → intEq e (mk n base)) ⊎ Σ VRObj (λ n → intEq e (mk base n))
canonical-form (mk a b) with vadd-comparable a b
... | inl (n , hn) = inl (n , sym hn)
... | inr (n , hn) = inr (n , hn)
