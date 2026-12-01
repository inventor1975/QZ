-- ZTL.ZBochvar — ZTL and Bochvar's EXTERNAL logic B^e, both directions. ZTL embeds into B^e exactly (zeta-exact,
-- consequence preserved); every two-valued B^e formula is a ZTL formula (external-is-ztl, by completeness); the
-- delta (identity of values) is a ZTL formula. Twin of ../ZTL/lean/ZBochvar.lean (namespace V.Boch).
-- Constructors prefixed b where they clash (batom bzero bone).
module ZTL.ZBochvar where

open import Prelude.Base
open import Prelude.List using (_++_; _∈_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-refl)
open import ZTL.ZComplete

-- Bochvar's language: weak (infectious) connectives and the external j-operators.
data BFm : Set where
  batom : ℕ → BFm
  bzero bone : BFm
  wneg : BFm → BFm
  wand wor : BFm → BFm → BFm
  j0 j1 j2 : BFm → BFm

wnot : V → V
wnot T = F
wnot F = T
wnot Z = Z

wa wo : V → V → V
wa T T = T
wa T F = F
wa T Z = Z
wa F T = F
wa F F = F
wa F Z = Z
wa Z _ = Z
wo T T = T
wo T F = T
wo T Z = Z
wo F T = T
wo F F = F
wo F Z = Z
wo Z _ = Z

jj0 jj1 jj2 : V → V
jj0 T = F
jj0 F = T
jj0 Z = F
jj1 T = F
jj1 F = F
jj1 Z = T
jj2 T = T
jj2 F = F
jj2 Z = F

beval : (ℕ → V) → BFm → V
beval v (batom n) = v n
beval v bzero = F
beval v bone = T
beval v (wneg χ) = wnot (beval v χ)
beval v (wand χ ω) = wa (beval v χ) (beval v ω)
beval v (wor χ ω) = wo (beval v χ) (beval v ω)
beval v (j0 χ) = jj0 (beval v χ)
beval v (j1 χ) = jj1 (beval v χ)
beval v (j2 χ) = jj2 (beval v χ)

-- The translation ζ: ZTL → B^e.
zeta : Fm → BFm
zeta (atom n) = batom n
zeta top = bone
zeta bot = bzero
zeta (neg φ) = j0 (zeta φ)
zeta (conj φ ψ) = wand (j2 (zeta φ)) (j2 (zeta ψ))
zeta (disj φ ψ) = wor (j2 (zeta φ)) (j2 (zeta ψ))
zeta (imp φ ψ) = wor (j0 (zeta φ)) (j2 (zeta ψ))
zeta (xor φ ψ) = wor (wand (j2 (zeta φ)) (j0 (zeta ψ))) (wand (j0 (zeta φ)) (j2 (zeta ψ)))
zeta (xnor φ ψ) = wor (wand (j2 (zeta φ)) (j2 (zeta ψ))) (wand (j0 (zeta φ)) (j0 (zeta ψ)))

c-neg : (a : V) → jj0 a ≡ znot a
c-neg = enum₁ jj0 znot refl
c-and : (a b : V) → wa (jj2 a) (jj2 b) ≡ zand a b
c-and = enum₂ (λ a b → wa (jj2 a) (jj2 b)) zand refl
c-or : (a b : V) → wo (jj2 a) (jj2 b) ≡ zor a b
c-or = enum₂ (λ a b → wo (jj2 a) (jj2 b)) zor refl
c-imp : (a b : V) → wo (jj0 a) (jj2 b) ≡ zimp a b
c-imp = enum₂ (λ a b → wo (jj0 a) (jj2 b)) zimp refl
c-xor : (a b : V) → wo (wa (jj2 a) (jj0 b)) (wa (jj0 a) (jj2 b)) ≡ zxor a b
c-xor = enum₂ (λ a b → wo (wa (jj2 a) (jj0 b)) (wa (jj0 a) (jj2 b))) zxor refl
c-xnor : (a b : V) → wo (wa (jj2 a) (jj2 b)) (wa (jj0 a) (jj0 b)) ≡ zxnor a b
c-xnor = enum₂ (λ a b → wo (wa (jj2 a) (jj2 b)) (wa (jj0 a) (jj0 b))) zxnor refl

-- ζ IS EXACT.
zeta-exact : (v : ℕ → V) (φ : Fm) → beval v (zeta φ) ≡ evalF v φ
zeta-exact v (atom _) = refl
zeta-exact v top = refl
zeta-exact v bot = refl
zeta-exact v (neg φ) = trans (cong jj0 (zeta-exact v φ)) (c-neg _)
zeta-exact v (conj φ ψ) = trans (cong₂ (λ a b → wa (jj2 a) (jj2 b)) (zeta-exact v φ) (zeta-exact v ψ)) (c-and _ _)
zeta-exact v (disj φ ψ) = trans (cong₂ (λ a b → wo (jj2 a) (jj2 b)) (zeta-exact v φ) (zeta-exact v ψ)) (c-or _ _)
zeta-exact v (imp φ ψ) = trans (cong₂ (λ a b → wo (jj0 a) (jj2 b)) (zeta-exact v φ) (zeta-exact v ψ)) (c-imp _ _)
zeta-exact v (xor φ ψ) = trans (cong₂ (λ a b → wo (wa (jj2 a) (jj0 b)) (wa (jj0 a) (jj2 b))) (zeta-exact v φ) (zeta-exact v ψ)) (c-xor _ _)
zeta-exact v (xnor φ ψ) = trans (cong₂ (λ a b → wo (wa (jj2 a) (jj2 b)) (wa (jj0 a) (jj0 b))) (zeta-exact v φ) (zeta-exact v ψ)) (c-xnor _ _)

subst' : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
subst' P refl p = p

-- ζ PRESERVES CONSEQUENCE, both ways.
zeta-consequence : (Γ : List Fm) (φ : Fm) →
  ((v : ℕ → V) → ((γ : Fm) → γ ∈ Γ → evalF v γ ≡ T) → evalF v φ ≡ T) ↔
  ((v : ℕ → V) → ((γ : Fm) → γ ∈ Γ → beval v (zeta γ) ≡ T) → beval v (zeta φ) ≡ T)
zeta-consequence Γ φ = mk↔
  (λ h v hg → trans (zeta-exact v φ) (h v (λ γ hγ → trans (sym (zeta-exact v γ)) (hg γ hγ))))
  (λ h v hg → trans (sym (zeta-exact v φ)) (h v (λ γ hγ → trans (zeta-exact v γ) (hg γ hγ))))

batoms : BFm → List ℕ
batoms (batom n) = n ∷ []
batoms bzero = []
batoms bone = []
batoms (wneg χ) = batoms χ
batoms (wand χ ω) = batoms χ ++ batoms ω
batoms (wor χ ω) = batoms χ ++ batoms ω
batoms (j0 χ) = batoms χ
batoms (j1 χ) = batoms χ
batoms (j2 χ) = batoms χ

memB-app-l : (n : ℕ) (l m : List ℕ) → memB n l ≡ true → memB n (l ++ m) ≡ true
memB-app-l n l m h = memB-append n l m (inl h)

memB-app-r : (n : ℕ) (l m : List ℕ) → memB n m ≡ true → memB n (l ++ m) ≡ true
memB-app-r n l m h = memB-append n l m (inr h)

beval-congr : (v w : ℕ → V) (χ : BFm) → ((n : ℕ) → memB n (batoms χ) ≡ true → v n ≡ w n) → beval v χ ≡ beval w χ
beval-congr v w (batom n) h = h n (or-left' _ _ (eqb-refl n))
beval-congr v w bzero _ = refl
beval-congr v w bone _ = refl
beval-congr v w (wneg χ) h = cong wnot (beval-congr v w χ h)
beval-congr v w (j0 χ) h = cong jj0 (beval-congr v w χ h)
beval-congr v w (j1 χ) h = cong jj1 (beval-congr v w χ h)
beval-congr v w (j2 χ) h = cong jj2 (beval-congr v w χ h)
beval-congr v w (wand χ ω) h = cong₂ wa (beval-congr v w χ (λ n hn → h n (memB-app-l n (batoms χ) (batoms ω) hn))) (beval-congr v w ω (λ n hn → h n (memB-app-r n (batoms χ) (batoms ω) hn)))
beval-congr v w (wor χ ω) h = cong₂ wo (beval-congr v w χ (λ n hn → h n (memB-app-l n (batoms χ) (batoms ω) hn))) (beval-congr v w ω (λ n hn → h n (memB-app-r n (batoms χ) (batoms ω) hn)))

toV-isT : (x : V) → ¬ (x ≡ Z) → toV (isTB x) ≡ x
toV-isT T _ = refl
toV-isT F _ = refl
toV-isT Z h = ⊥-elim (h refl)

-- EVERY TWO-VALUED B^e FORMULA IS A ZTL FORMULA.
external-is-ztl : (χ : BFm) → ((v : ℕ → V) → ¬ (beval v χ ≡ Z)) → Σ Fm (λ φ → (v : ℕ → V) → evalF v φ ≡ beval v χ)
external-is-ztl χ h2 with ztl-expressively-complete (batoms χ) (λ v → isTB (beval v χ)) hD
  where
  hD : Dep (batoms χ) (λ v → isTB (beval v χ))
  hD v w ha = cong isTB (beval-congr v w χ (λ n hn → agree-mem n (batoms χ) v w ha hn))
... | φ , hφ = φ , (λ v → trans (hφ v) (toV-isT _ (h2 v)))

two : V → V → ℕ → V
two a b zero = a
two a b (suc _) = b

eqV : V → V → V
eqV T T = T
eqV F F = T
eqV Z Z = T
eqV T F = F
eqV T Z = F
eqV F T = F
eqV F Z = F
eqV Z T = F
eqV Z F = F

-- THE DELTA (identity of values) IS A ZTL FORMULA.
delta-formula : (a b : V) →
  evalF (two a b) (disj (xnor (atom 0) (atom 1)) (conj (neg (xnor (atom 0) (atom 0))) (neg (xnor (atom 1) (atom 1))))) ≡ eqV a b
delta-formula = enum₂ (λ a b → evalF (two a b) (disj (xnor (atom 0) (atom 1)) (conj (neg (xnor (atom 0) (atom 0))) (neg (xnor (atom 1) (atom 1)))))) eqV refl
