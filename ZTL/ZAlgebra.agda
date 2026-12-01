-- ZTL.ZAlgebra — the algebraic passport: J-operators, the external implication E, the Blok–Pigozzi witnesses,
-- structurality. The chain: fallen idempotence gives the truth detector J_T(p) = p∧p; with J_F and isZ every
-- (unary) external function is a J-DNF; the definable E(p,q) = ¬(p∧p) ∨ (q∧q) satisfies a TWO-WAY deduction theorem
-- (the primitive → stays one-way); the same-value detector Δ and the truth equation p∧p ≈ ¬(p∧¬p) witness the
-- Blok–Pigozzi conditions (i)–(iv) — ZTL is algebraizable (Blok–Pigozzi 1989, Thm 4.7: cited, not formalised; every
-- finite witness is checked here). Self-extensionality fails. The substitution lemma makes ⊨ structural.
-- Twin of ../ZTL/lean/ZAlgebra.lean; substF and evalF-subst live in ZTL.Formula (ported earlier).
-- How the twin differs: Lean's congruences (iii) are `decide` over 81 cells; here they follow from dEq-spec
-- (Δ is T exactly on equal values), so each is one substitution.
module ZTL.ZAlgebra where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide; refute)

------------------------------------------------------------------------
-- J-operators from the refuted laws

jT jF : V → V
jT x = zand x x
jF x = zand (znot x) (znot x)

-- Exact indicators: J_T detects T, J_F detects F, isZ detects Z.
jT-spec : (x : V) → (jT x ≡ T) ↔ (x ≡ T)
jT-spec = decide

jF-spec : (x : V) → (jF x ≡ T) ↔ (x ≡ F)
jF-spec = decide

jZ-spec : (x : V) → (isZ x ≡ T) ↔ (x ≡ Z)
jZ-spec = decide

-- The indicators are classical and disjointly cover V.
indicators-partition : (x : V) →
    ((jT x ≡ T) × (jF x ≡ F) × (isZ x ≡ F)) ⊎
    ((jT x ≡ F) × (jF x ≡ T) × (isZ x ≡ F)) ⊎
    ((jT x ≡ F) × (jF x ≡ F) × (isZ x ≡ T))
indicators-partition = decide

------------------------------------------------------------------------
-- Expressive completeness, unary case

cond : Bool → V → V → V
cond true a _ = a
cond false _ b = b

-- The J-DNF builder for a unary external function given by its value bits at T, F, Z.
mkU : Bool → Bool → Bool → V → V
mkU bT bF bZ x = zor (zor (cond bT (jT x) F) (cond bF (jF x) F)) (cond bZ (isZ x) F)

target : Bool → Bool → Bool → V → V
target bT bF bZ T = cond bT T F
target bT bF bZ F = cond bF T F
target bT bF bZ Z = cond bZ T F

-- Every unary external function is expressed by its J-DNF: all 8 target tables, all 3 inputs.
unary-complete : (bT bF bZ : Bool) (x : V) → mkU bT bF bZ x ≡ target bT bF bZ x
unary-complete = decide

------------------------------------------------------------------------
-- The external implication E and its two-way deduction theorem

eimp : V → V → V
eimp a b = zor (znot (zand a a)) (zand b b)

-- E internalises the meta-implication "if a is true then b is true".
eimp-spec : (a b : V) → (eimp a b ≡ T) ↔ (a ≡ T → b ≡ T)
eimp-spec = decide

-- The primitive arrow does not (one-way DDT, the keel): the cell where they differ.
eimp-vs-zimp : (eimp Z Z ≡ T) × (zimp Z Z ≡ F)
eimp-vs-zimp = refl , refl

-- E on formulas.
EimpF : Fm → Fm → Fm
EimpF φ ψ = disj (neg (conj φ φ)) (conj ψ ψ)

-- Recursive "all premises are T".
allT : (ℕ → V) → List Fm → Set
allT v [] = ⊤
allT v (φ ∷ Γ) = (evalF v φ ≡ T) × allT v Γ

-- THE FULL DEDUCTION THEOREM for E, with premises: Γ, φ ⊨ ψ ⟺ Γ ⊨ E(φ,ψ).
ddt-E : (Γ : List Fm) (φ ψ : Fm) →
    ((v : ℕ → V) → allT v Γ → evalF v φ ≡ T → evalF v ψ ≡ T) ↔
    ((v : ℕ → V) → allT v Γ → evalF v (EimpF φ ψ) ≡ T)
ddt-E Γ φ ψ = mk↔ (λ h v hΓ → from (eimp-spec (evalF v φ) (evalF v ψ)) (h v hΓ))
                  (λ h v hΓ hφ → to (eimp-spec (evalF v φ) (evalF v ψ)) (h v hΓ) hφ)

------------------------------------------------------------------------
-- The Blok–Pigozzi witnesses on the matrix

-- Δ(p,q): the same-value detector, a J-DNF over pairs.
dEq : V → V → V
dEq a b = zor (zor (zand (jT a) (jT b)) (zand (jF a) (jF b))) (zand (isZ a) (isZ b))

dEq-spec : (a b : V) → (dEq a b ≡ T) ↔ (a ≡ b)
dEq-spec = decide

-- (i) reflexivity: ⊨ Δ(p,p).
bp-refl : (a : V) → dEq a a ≡ T
bp-refl a = from (dEq-spec a a) refl

-- (ii) detachment: p, Δ(p,q) ⊨ q.
bp-mp : (a b : V) → a ≡ T → dEq a b ≡ T → b ≡ T
bp-mp a b ha hd = trans (sym (to (dEq-spec a b) hd)) ha

-- (iii) congruence for all six connectives.
bp-cong-not : (a b : V) → dEq a b ≡ T → dEq (znot a) (znot b) ≡ T
bp-cong-not a b h with to (dEq-spec a b) h
... | refl = bp-refl (znot a)

private
  cong2 : (f : V → V → V) (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (f a b) (f c d) ≡ T
  cong2 f a b c d h1 h2 with to (dEq-spec a c) h1 | to (dEq-spec b d) h2
  ... | refl | refl = bp-refl (f a b)

bp-cong-and : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zand a b) (zand c d) ≡ T
bp-cong-and = cong2 zand

bp-cong-or : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zor a b) (zor c d) ≡ T
bp-cong-or = cong2 zor

bp-cong-imp : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zimp a b) (zimp c d) ≡ T
bp-cong-imp = cong2 zimp

bp-cong-xor : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zxor a b) (zxor c d) ≡ T
bp-cong-xor = cong2 zxor

bp-cong-xnor : (a b c d : V) → dEq a c ≡ T → dEq b d ≡ T → dEq (zxnor a b) (zxnor c d) ≡ T
bp-cong-xnor = cong2 zxnor

-- The truth equation: p∧p ≈ ¬(p∧¬p) holds exactly at p = T.
truth-equation : (x : V) → (zand x x ≡ znot (zand x (znot x))) ↔ (x ≡ T)
truth-equation = decide

-- (iv) p ⊣⊨ Δ(δ(p), ε(p)) for δ(p) = p∧p, ε(p) = ¬(p∧¬p).
bp-iv : (x : V) → (x ≡ T) ↔ (dEq (zand x x) (znot (zand x (znot x))) ≡ T)
bp-iv = decide

------------------------------------------------------------------------
-- Self-extensionality fails

-- p ⊣⊨ p∧p: idempotence is dead as a law, alive as interderivability.
idem-interderivable : ((a : V) → a ≡ T → zand a a ≡ T) × ((a : V) → zand a a ≡ T → a ≡ T)
idem-interderivable = decide

-- …yet interderivability is not a congruence: ¬(p∧p) ⊭ ¬p.
not-selfextensional : ¬ ((a : V) → znot (zand a a) ≡ T → znot a ≡ T)
not-selfextensional = refute

------------------------------------------------------------------------
-- Structurality: the substitution lemma (substF, evalF-subst: ZTL.Formula)

-- σ applied to a premise list.
substL : (ℕ → Fm) → List Fm → List Fm
substL σ [] = []
substL σ (φ ∷ Γ) = substF σ φ ∷ substL σ Γ

allT-subst : (σ : ℕ → Fm) (v : ℕ → V) (Γ : List Fm) → allT v (substL σ Γ) ↔ allT (λ n → evalF v (σ n)) Γ
allT-subst σ v [] = mk↔ (λ x → x) (λ x → x)
allT-subst σ v (φ ∷ Γ) =
  mk↔ (λ h → trans (sym (evalF-subst σ v φ)) (fst h) , to (allT-subst σ v Γ) (snd h))
      (λ h → trans (evalF-subst σ v φ) (fst h) , from (allT-subst σ v Γ) (snd h))

-- STRUCTURALITY: Γ ⊨ φ implies σΓ ⊨ σφ — ⊨ is a structural (Tarskian) consequence relation.
entails-structural : (σ : ℕ → Fm) (Γ : List Fm) (φ : Fm) →
    ((v : ℕ → V) → allT v Γ → evalF v φ ≡ T) →
    (v : ℕ → V) → allT v (substL σ Γ) → evalF v (substF σ φ) ≡ T
entails-structural σ Γ φ h v hΓ =
  trans (evalF-subst σ v φ) (h (λ n → evalF v (σ n)) (to (allT-subst σ v Γ) hΓ))
