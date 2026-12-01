-- ZTL.ZOnly — the warranty grade without the walk. zverify._only answers "is φ equal to v under every choice of the
-- free atoms?" without enumerating the choices. An atom's allowed values are a predicate ch n; a valuation is
-- admissible (Adm) when every atom takes an allowed value; Reach is the compositional pass (_reach).
--   reach-sound     every admissible valuation's value is reached
--   reach-complete  if no atom with a choice occurs twice, every reached value is attained
--   only-exact      hence, under that linearity, "all admissible valuations give v" is exactly "everything reached is v"
--   split           fixing one atom to each of its values in turn loses nothing (the Shannon step on a repeated atom)
-- Argued, not checked (as in the Lean file): _fold as an evaluation step; the recursion of _values. Twin of
-- ../ZTL/lean/ZOnly.lean (ch : ℕ → V → Set; pin by a Boolean case, since if_then_else_ here lives in Set).
module ZTL.ZOnly where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-trans; ≤-+-r; ≤-+-l)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; occurs)
open import ZTL.NoGift using (evalF-congr-occ)
open import ZTL.Linear using (occCount)
open import ZTL.LabelExact using (merge; merge-left; occCount-pos-of-occurs; if-true; if-false; boolCase)
open import ZTL.ZOne using (two-le)

-- Every atom takes one of its allowed values.
Adm : (ℕ → V → Set) → (ℕ → V) → Set
Adm ch w = (k : ℕ) → ch k (w k)

-- An atom whose allowed values are all equal — fixed, not free.
Fixed : (ℕ → V → Set) → ℕ → Set
Fixed ch k = (x y : V) → ch k x → ch k y → x ≡ y

-- The compositional pass.
data Reach (ch : ℕ → V → Set) : Fm → V → Set where
  r-atom : (k : ℕ) (x : V) → ch k x → Reach ch (atom k) x
  r-top : Reach ch top T
  r-bot : Reach ch bot F
  r-neg : (φ : Fm) (x : V) → Reach ch φ x → Reach ch (neg φ) (znot x)
  r-conj : (φ ψ : Fm) (x y : V) → Reach ch φ x → Reach ch ψ y → Reach ch (conj φ ψ) (zand x y)
  r-disj : (φ ψ : Fm) (x y : V) → Reach ch φ x → Reach ch ψ y → Reach ch (disj φ ψ) (zor x y)
  r-imp : (φ ψ : Fm) (x y : V) → Reach ch φ x → Reach ch ψ y → Reach ch (imp φ ψ) (zimp x y)
  r-xor : (φ ψ : Fm) (x y : V) → Reach ch φ x → Reach ch ψ y → Reach ch (xor φ ψ) (zxor x y)
  r-xnor : (φ ψ : Fm) (x y : V) → Reach ch φ x → Reach ch ψ y → Reach ch (xnor φ ψ) (zxnor x y)

-- SOUND: every admissible valuation's value is reached.
reach-sound : (ch : ℕ → V → Set) (w : ℕ → V) → Adm ch w → (φ : Fm) → Reach ch φ (evalF w φ)
reach-sound ch w hw (atom k) = r-atom k (w k) (hw k)
reach-sound ch w hw top = r-top
reach-sound ch w hw bot = r-bot
reach-sound ch w hw (neg φ) = r-neg φ _ (reach-sound ch w hw φ)
reach-sound ch w hw (conj φ ψ) = r-conj φ ψ _ _ (reach-sound ch w hw φ) (reach-sound ch w hw ψ)
reach-sound ch w hw (disj φ ψ) = r-disj φ ψ _ _ (reach-sound ch w hw φ) (reach-sound ch w hw ψ)
reach-sound ch w hw (imp φ ψ) = r-imp φ ψ _ _ (reach-sound ch w hw φ) (reach-sound ch w hw ψ)
reach-sound ch w hw (xor φ ψ) = r-xor φ ψ _ _ (reach-sound ch w hw φ) (reach-sound ch w hw ψ)
reach-sound ch w hw (xnor φ ψ) = r-xnor φ ψ _ _ (reach-sound ch w hw φ) (reach-sound ch w hw ψ)

pos : {p : ℕ} → ¬ (p ≡ 0) → 1 ≤ p
pos {zero} h = ⊥-elim (h refl)
pos {suc _} _ = s≤s z≤n

substCh : (ch : ℕ → V → Set) {m k : ℕ} {x : V} → m ≡ k → ch k x → ch m x
substCh ch refl h = h

-- Two admissible valuations merged into one keeping both values — possible because no atom with a choice sits in both.
merge-both : (ch : ℕ → V → Set) (φ ψ : Fm) (wφ wψ : ℕ → V) → Adm ch wφ → Adm ch wψ →
  ((k : ℕ) → 2 ≤ occCount k φ + occCount k ψ → Fixed ch k) →
  Adm ch (merge φ wφ wψ) × (evalF (merge φ wφ wψ) φ ≡ evalF wφ φ) × (evalF (merge φ wφ wψ) ψ ≡ evalF wψ ψ)
merge-both ch φ ψ wφ wψ hφ hψ hlin = adm , evalF-congr-occ _ _ φ (merge-left φ wφ wψ) , evalF-congr-occ _ _ ψ right
  where
  adm : Adm ch (merge φ wφ wψ)
  adm k = boolCase (occurs k φ)
    (λ e → subst' (if-true {x = wφ k} {y = wψ k} _ e) (hφ k))
    (λ e → subst' (if-false {x = wφ k} {y = wψ k} _ e) (hψ k))
    where
    subst' : {x y : V} → x ≡ y → ch k y → ch k x
    subst' refl h = h
  right : (k : ℕ) → occurs k ψ ≡ true → merge φ wφ wψ k ≡ wψ k
  right k hk = boolCase (occurs k φ)
    (λ e → trans (if-true {x = wφ k} {y = wψ k} _ e)
      (hlin k (two-le (pos (occCount-pos-of-occurs k φ e)) (pos (occCount-pos-of-occurs k ψ hk))) _ _ (hφ k) (hψ k)))
    (λ e → if-false {x = wφ k} {y = wψ k} _ e)

-- A valuation that puts x at k and agrees with w0 elsewhere.
setAt : (ℕ → V) → ℕ → V → ℕ → V
setAt w0 k x m = if eqb m k then x else w0 m

Attained : (ℕ → V → Set) → Fm → V → Set
Attained ch φ x = Σ (ℕ → V) (λ w → Adm ch w × (evalF w φ ≡ x))

-- COMPLETE when no atom with a choice occurs twice: every reached value is attained.
reach-complete : (ch : ℕ → V → Set) (w0 : ℕ → V) → Adm ch w0 → (φ : Fm) (x : V) → Reach ch φ x →
  ((k : ℕ) → 2 ≤ occCount k φ → Fixed ch k) → Attained ch φ x
reach-complete ch w0 h0 .(atom k) .x (r-atom k x hx) _ = setAt w0 k x , adm , trans (cong (λ b → if b then x else w0 k) (eqb-refl k)) refl
  where
  adm : Adm ch (setAt w0 k x)
  adm m = boolCase (eqb m k)
    (λ e → subst' (if-true {x = x} {y = w0 m} _ e) (substCh ch (eqb-true m k e) hx))
    (λ e → subst' (if-false {x = x} {y = w0 m} _ e) (h0 m))
    where
    subst' : {y z : V} → y ≡ z → ch m z → ch m y
    subst' refl h = h
reach-complete ch w0 h0 .top .T r-top _ = w0 , h0 , refl
reach-complete ch w0 h0 .bot .F r-bot _ = w0 , h0 , refl
reach-complete ch w0 h0 .(neg φ) .(znot x) (r-neg φ x r) hlin with reach-complete ch w0 h0 φ x r hlin
... | w , hw , e = w , hw , cong znot e
reach-complete ch w0 h0 .(conj φ ψ) .(zand x y) (r-conj φ ψ x y rφ rψ) hlin = binC zand rφ rψ hlin
  where
  binC : (G : V → V → V) → Reach ch φ x → Reach ch ψ y → ((k : ℕ) → 2 ≤ occCount k φ + occCount k ψ → Fixed ch k) →
    Σ (ℕ → V) (λ w → Adm ch w × (G (evalF w φ) (evalF w ψ) ≡ G x y))
  binC G rφ' rψ' hl with reach-complete ch w0 h0 φ x rφ' (λ k h → hl k (≤-trans h (≤-+-r _ _)))
                      | reach-complete ch w0 h0 ψ y rψ' (λ k h → hl k (≤-trans h (≤-+-l (occCount k φ) _)))
  ... | wφ , hwφ , eφ | wψ , hwψ , eψ with merge-both ch φ ψ wφ wψ hwφ hwψ hl
  ...   | ha , e1 , e2 = merge φ wφ wψ , ha , cong₂ G (trans e1 eφ) (trans e2 eψ)
reach-complete ch w0 h0 .(disj φ ψ) .(zor x y) (r-disj φ ψ x y rφ rψ) hlin with reach-complete ch w0 h0 φ x rφ (λ k h → hlin k (≤-trans h (≤-+-r _ _)))
                      | reach-complete ch w0 h0 ψ y rψ (λ k h → hlin k (≤-trans h (≤-+-l (occCount k φ) _)))
... | wφ , hwφ , eφ | wψ , hwψ , eψ with merge-both ch φ ψ wφ wψ hwφ hwψ hlin
...   | ha , e1 , e2 = merge φ wφ wψ , ha , cong₂ zor (trans e1 eφ) (trans e2 eψ)
reach-complete ch w0 h0 .(imp φ ψ) .(zimp x y) (r-imp φ ψ x y rφ rψ) hlin with reach-complete ch w0 h0 φ x rφ (λ k h → hlin k (≤-trans h (≤-+-r _ _)))
                      | reach-complete ch w0 h0 ψ y rψ (λ k h → hlin k (≤-trans h (≤-+-l (occCount k φ) _)))
... | wφ , hwφ , eφ | wψ , hwψ , eψ with merge-both ch φ ψ wφ wψ hwφ hwψ hlin
...   | ha , e1 , e2 = merge φ wφ wψ , ha , cong₂ zimp (trans e1 eφ) (trans e2 eψ)
reach-complete ch w0 h0 .(xor φ ψ) .(zxor x y) (r-xor φ ψ x y rφ rψ) hlin with reach-complete ch w0 h0 φ x rφ (λ k h → hlin k (≤-trans h (≤-+-r _ _)))
                      | reach-complete ch w0 h0 ψ y rψ (λ k h → hlin k (≤-trans h (≤-+-l (occCount k φ) _)))
... | wφ , hwφ , eφ | wψ , hwψ , eψ with merge-both ch φ ψ wφ wψ hwφ hwψ hlin
...   | ha , e1 , e2 = merge φ wφ wψ , ha , cong₂ zxor (trans e1 eφ) (trans e2 eψ)
reach-complete ch w0 h0 .(xnor φ ψ) .(zxnor x y) (r-xnor φ ψ x y rφ rψ) hlin with reach-complete ch w0 h0 φ x rφ (λ k h → hlin k (≤-trans h (≤-+-r _ _)))
                      | reach-complete ch w0 h0 ψ y rψ (λ k h → hlin k (≤-trans h (≤-+-l (occCount k φ) _)))
... | wφ , hwφ , eφ | wψ , hwψ , eψ with merge-both ch φ ψ wφ wψ hwφ hwψ hlin
...   | ha , e1 , e2 = merge φ wφ wψ , ha , cong₂ zxnor (trans e1 eφ) (trans e2 eψ)

-- EXACT: under linearity, "every admissible valuation gives v" is exactly "everything reached is v".
only-exact : (ch : ℕ → V → Set) (w0 : ℕ → V) → Adm ch w0 → (φ : Fm) (v : V) → ((k : ℕ) → 2 ≤ occCount k φ → Fixed ch k) →
  ((w : ℕ → V) → Adm ch w → evalF w φ ≡ v) ↔ ((x : V) → Reach ch φ x → x ≡ v)
only-exact ch w0 h0 φ v hlin = mk↔
  (λ hall x hr → let r = reach-complete ch w0 h0 φ x hr hlin in trans (sym (snd (snd r))) (hall (fst r) (fst (snd r))))
  (λ hre w hw → hre _ (reach-sound ch w hw φ))

-- Atom a pinned to the value c; every other atom keeps its choices.
pinB : Bool → Set → Set → Set
pinB true A B = A
pinB false A B = B

pin : (ℕ → V → Set) → ℕ → V → ℕ → V → Set
pin ch a c k x = pinB (eqb k a) (x ≡ c) (ch k x)

pin-fixed : (ch : ℕ → V → Set) (a : ℕ) (c : V) → Fixed (pin ch a c) a
pin-fixed ch a c x y hx hy = trans (at x hx) (sym (at y hy))
  where
  at : (z : V) → pin ch a c a z → z ≡ c
  at z h rewrite eqb-refl a = h

-- SPLIT: fixing atom a to each of its allowed values in turn loses nothing.
split : (ch : ℕ → V → Set) (a : ℕ) (φ : Fm) (v : V) →
  ((w : ℕ → V) → Adm ch w → evalF w φ ≡ v) ↔ ((c : V) → ch a c → (w : ℕ → V) → Adm (pin ch a c) w → evalF w φ ≡ v)
split ch a φ v = mk↔ fwd bwd
  where
  fwd : ((w : ℕ → V) → Adm ch w → evalF w φ ≡ v) → (c : V) → ch a c → (w : ℕ → V) → Adm (pin ch a c) w → evalF w φ ≡ v
  fwd hall c hc w hw = hall w adm
    where
    adm : Adm ch w
    adm k with eqb k a in e | hw k
    ... | true | h = substCh ch (eqb-true k a e) (subst' h hc)
      where
      subst' : {x y : V} → x ≡ y → ch a y → ch a x
      subst' refl h' = h'
    ... | false | h = h
  bwd : ((c : V) → ch a c → (w : ℕ → V) → Adm (pin ch a c) w → evalF w φ ≡ v) → (w : ℕ → V) → Adm ch w → evalF w φ ≡ v
  bwd hsp w hw = hsp (w a) (hw a) w adm
    where
    adm : Adm (pin ch a (w a)) w
    adm k with eqb k a in e
    ... | true = cong w (eqb-true k a e)
    ... | false = hw k
