-- VR.Forms.ConservativityFOL — Theorem III.1, FOL storey: first-order formulas with terms (variables, constants,
-- n-ary functions), ∀ with de Bruijn binding; π commutes with substitution when each tr b is closed; conservativity;
-- the VR instance at ⌜∅⌝ with concrete T₀/T₁, the hypothesis discharged. Twin of
-- ../VR/VRCycle/VR/Forms/ConservativityFOL.lean (Lean: four universe parameters; here all in Set; theories → Set).
module VR.Forms.ConservativityFOL where

open import Prelude.Base hiding (all)
open import Prelude.List using () renaming (map to mapL)

eqb : ℕ → ℕ → Bool
eqb zero zero = true
eqb zero (suc _) = false
eqb (suc _) zero = false
eqb (suc m) (suc n) = eqb m n

ltb : ℕ → ℕ → Bool
ltb _ zero = false
ltb zero (suc _) = true
ltb (suc m) (suc n) = ltb m n

pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

-- Terms: a de Bruijn variable, a constant, or a function applied to a list of terms (nested through List).
data Tm (F C : Set) : Set where
  var : ℕ → Tm F C
  const : C → Tm F C
  app : F → List (Tm F C) → Tm F C

tlift : {F C : Set} → ℕ → Tm F C → Tm F C
tliftList : {F C : Set} → ℕ → List (Tm F C) → List (Tm F C)
tlift c (var n) = var (if ltb n c then n else suc n)
tlift c (const k) = const k
tlift c (app f ts) = app f (tliftList c ts)
tliftList c [] = []
tliftList c (s ∷ rest) = tlift c s ∷ tliftList c rest

tsubst : {F C : Set} → ℕ → Tm F C → Tm F C → Tm F C
tsubstList : {F C : Set} → ℕ → Tm F C → List (Tm F C) → List (Tm F C)
tsubst j t (var n) = if eqb n j then t else var (if ltb j n then pred n else n)
tsubst j t (const k) = const k
tsubst j t (app f ts) = app f (tsubstList j t ts)
tsubstList j t [] = []
tsubstList j t (s ∷ rest) = tsubst j t s ∷ tsubstList j t rest

-- FOL formulas: operational predicate op a ts, formal 0-ary atom form b, ⊥, →, ∀.
data Fml (A B F C : Set) : Set where
  op : A → List (Tm F C) → Fml A B F C
  form : B → Fml A B F C
  bot : Fml A B F C
  imp : Fml A B F C → Fml A B F C → Fml A B F C
  all : Fml A B F C → Fml A B F C

fsubst : {A B F C : Set} → ℕ → Tm F C → Fml A B F C → Fml A B F C
fsubst j t (op a ts) = op a (mapL (tsubst j t) ts)
fsubst j t (form b) = form b
fsubst j t bot = bot
fsubst j t (imp p q) = imp (fsubst j t p) (fsubst j t q)
fsubst j t (all p) = all (fsubst (suc j) (tlift 0 t) p)

-- Embed an operational formula (no formal atoms: B = ⊥).
embed : {A B F C : Set} → Fml A ⊥ F C → Fml A B F C
embed (op a ts) = op a ts
embed (form ())
embed bot = bot
embed (imp p q) = imp (embed p) (embed q)
embed (all p) = all (embed p)

-- π: a formal atom becomes its closed operational meaning; the rest is preserved.
piTr : {A B F C : Set} → (B → Fml A ⊥ F C) → Fml A B F C → Fml A ⊥ F C
piTr tr (op a ts) = op a ts
piTr tr (form b) = tr b
piTr tr bot = bot
piTr tr (imp p q) = imp (piTr tr p) (piTr tr q)
piTr tr (all p) = all (piTr tr p)

piTr-embed : {A B F C : Set} (tr : B → Fml A ⊥ F C) (φ : Fml A ⊥ F C) → piTr tr (embed φ) ≡ φ
piTr-embed tr (op a ts) = refl
piTr-embed tr (form ())
piTr-embed tr bot = refl
piTr-embed tr (imp p q) = cong₂ imp (piTr-embed tr p) (piTr-embed tr q)
piTr-embed tr (all p) = cong all (piTr-embed tr p)

-- π COMMUTES WITH SUBSTITUTION, given each tr b closed.
piTr-subst : {A B F C : Set} (tr : B → Fml A ⊥ F C) → ((b : B) (j : ℕ) (t : Tm F C) → fsubst j t (tr b) ≡ tr b) →
  (φ : Fml A B F C) (j : ℕ) (t : Tm F C) → piTr tr (fsubst j t φ) ≡ fsubst j t (piTr tr φ)
piTr-subst tr htr (op a ts) j t = refl
piTr-subst tr htr (form b) j t = sym (htr b j t)
piTr-subst tr htr bot j t = refl
piTr-subst tr htr (imp p q) j t = cong₂ imp (piTr-subst tr htr p j t) (piTr-subst tr htr q j t)
piTr-subst tr htr (all p) j t = cong all (piTr-subst tr htr p (suc j) (tlift 0 t))

-- Classical FOL provability: K, S, Peirce, MP, ∀-elim, ∀-distribution, generalisation.
data Provable {A B F C : Set} (T : Fml A B F C → Set) : Fml A B F C → Set where
  ax : {φ : Fml A B F C} → T φ → Provable T φ
  k : {φ ψ : Fml A B F C} → Provable T (imp φ (imp ψ φ))
  s : {φ ψ χ : Fml A B F C} → Provable T (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  peirce : {φ ψ : Fml A B F C} → Provable T (imp (imp (imp φ ψ) φ) φ)
  mp : {φ ψ : Fml A B F C} → Provable T (imp φ ψ) → Provable T φ → Provable T ψ
  allElim : {φ : Fml A B F C} {t : Tm F C} → Provable T (all φ) → Provable T (fsubst 0 t φ)
  allDistrib : {φ ψ : Fml A B F C} → Provable T (imp (all (imp φ ψ)) (imp (all φ) (all ψ)))
  gen : {φ : Fml A B F C} → Provable T φ → Provable T (all φ)

-- THE π-TRANSLATION LEMMA (FOL).
piTr-provable : {A B F C : Set} (tr : B → Fml A ⊥ F C) → ((b : B) (j : ℕ) (t : Tm F C) → fsubst j t (tr b) ≡ tr b) →
  (T₁ : Fml A B F C → Set) (T₀ : Fml A ⊥ F C → Set) → ((α : Fml A B F C) → T₁ α → Provable T₀ (piTr tr α)) →
  {ψ : Fml A B F C} → Provable T₁ ψ → Provable T₀ (piTr tr ψ)
piTr-provable tr htr T₁ T₀ hax (ax h) = hax _ h
piTr-provable tr htr T₁ T₀ hax k = k
piTr-provable tr htr T₁ T₀ hax s = s
piTr-provable tr htr T₁ T₀ hax peirce = peirce
piTr-provable tr htr T₁ T₀ hax (mp h₁ h₂) = mp (piTr-provable tr htr T₁ T₀ hax h₁) (piTr-provable tr htr T₁ T₀ hax h₂)
piTr-provable tr htr T₁ T₀ hax (allElim {φ} {t} h) =
  subst' (Provable T₀) (sym (piTr-subst tr htr φ 0 t)) (allElim (piTr-provable tr htr T₁ T₀ hax h))
  where
  subst' : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
  subst' P refl p = p
piTr-provable tr htr T₁ T₀ hax allDistrib = allDistrib
piTr-provable tr htr T₁ T₀ hax (gen h) = gen (piTr-provable tr htr T₁ T₀ hax h)

substF : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
substF P refl p = p

-- CONSERVATIVITY (Theorem III.1, FOL with terms and functions).
conservativity : {A B F C : Set} (tr : B → Fml A ⊥ F C) → ((b : B) (j : ℕ) (t : Tm F C) → fsubst j t (tr b) ≡ tr b) →
  (T₁ : Fml A B F C → Set) (T₀ : Fml A ⊥ F C → Set) → ((α : Fml A B F C) → T₁ α → Provable T₀ (piTr tr α)) →
  (φ : Fml A ⊥ F C) → Provable T₁ (embed φ) → Provable T₀ φ
conservativity tr htr T₁ T₀ hax φ h = substF (Provable T₀) (piTr-embed tr φ) (piTr-provable tr htr T₁ T₀ hax h)

------------------------------------------------------------------------
-- The VR instance at ⌜∅⌝

data OpPred : Set where pmem : OpPred
data Const : Set where cempty : Const
data Func : Set where fsucc : Func
data FTerm : Set where emptyForm : FTerm

-- The operational meaning of ⌜∅⌝: ∀x ¬(x ∈ ∅) — a CLOSED formula.
trEmpty : FTerm → Fml OpPred ⊥ Func Const
trEmpty emptyForm = all (imp (op pmem (var 0 ∷ const cempty ∷ [])) bot)

-- trEmpty is closed (definitionally here: the bound-variable tests compute).
trEmpty-closed : (b : FTerm) (j : ℕ) (t : Tm Func Const) → fsubst j t (trEmpty b) ≡ trEmpty b
trEmpty-closed emptyForm j t = refl

conservativity-empty : (T₁ : Fml OpPred FTerm Func Const → Set) (T₀ : Fml OpPred ⊥ Func Const → Set) →
  ((α : Fml OpPred FTerm Func Const) → T₁ α → Provable T₀ (piTr trEmpty α)) →
  (φ : Fml OpPred ⊥ Func Const) → Provable T₁ (embed φ) → Provable T₀ φ
conservativity-empty T₁ T₀ hax φ h = conservativity trEmpty trEmpty-closed T₁ T₀ hax φ h

-- Concrete theories: T₀ = {∀x ¬(x ∈ ∅)}; T₁ = its embedding plus the FORMAL axiom ⌜∅⌝.
T0 : Fml OpPred ⊥ Func Const → Set
T0 φ = φ ≡ trEmpty emptyForm

T1 : Fml OpPred FTerm Func Const → Set
T1 φ = (φ ≡ embed (trEmpty emptyForm)) ⊎ (φ ≡ form emptyForm)

-- The conservativity hypothesis holds for them — proved, not assumed.
T1-haxioms : (α : Fml OpPred FTerm Func Const) → T1 α → Provable T0 (piTr trEmpty α)
T1-haxioms .(embed (trEmpty emptyForm)) (inl refl) = ax refl
T1-haxioms .(form emptyForm) (inr refl) = ax refl

-- END-TO-END CONSERVATIVITY FOR VR's ⌜∅⌝: a genuine, non-vacuous instance of Theorem III.1.
conservativity-empty-concrete : (φ : Fml OpPred ⊥ Func Const) → Provable T1 (embed φ) → Provable T0 φ
conservativity-empty-concrete φ h = conservativity-empty T1 T0 T1-haxioms φ h
