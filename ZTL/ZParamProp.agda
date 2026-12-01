-- ZTL.ZParamProp — the propositional steps, in the quantified language. Each rule is read off a cover lemma (the exact
-- preimage of a sign under a connective) — which is why the weak signs appear where they do: F:¬φ yields P, not F,
-- because ¬v = F holds at T and at Z alike. A non-branching step: the extended branch is satisfied; a branching step:
-- AT LEAST ONE successor is. Twin of ../ZTL/lean/ZParamProp.lean.
module ZTL.ZParamProp where

open import Prelude.Base
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.Cover
open import ZTL.TableauCert using (Sign; SignT; SignF; SignN; SignP; vT; vF; vN; vP)
open import ZTL.ZParamSyntax
open import ZTL.ZParamTableau

-- Extending a satisfied branch by satisfied nodes.
ext1 : {α : Set} {I : ℕ → List α → V} {ρ : ℕ → α} {d : α} {b : Branch} {nd : QNode} →
  satNode I ρ d nd → satBranch I ρ d b → satBranch I ρ d (nd ∷ b)
ext1 h hb _ here = h
ext1 h hb nd (there ht) = hb nd ht

ext2 : {α : Set} {I : ℕ → List α → V} {ρ : ℕ → α} {d : α} {b : Branch} {n₁ n₂ : QNode} →
  satNode I ρ d n₁ → satNode I ρ d n₂ → satBranch I ρ d b → satBranch I ρ d (n₁ ∷ n₂ ∷ b)
ext2 h1 h2 hb = ext1 h1 (ext1 h2 hb)

-- Reading a node's value off the branch.
node-value : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) → satBranch I ρ d b → (s : Sign) (φ : QFm) →
  (s , φ) ∈ b → Σ V (λ v → Holds I ρ d [] φ v × (s v ≡ true))
node-value I ρ d b hb s φ hmem = hb _ hmem

imp-F-split : (a c : V) → zimp a c ≡ F → ((a ≡ T) ⊎ (a ≡ Z)) × FZ c
imp-F-split T T ()
imp-F-split T F _ = inl refl , inl refl
imp-F-split T Z _ = inl refl , inr refl
imp-F-split F T ()
imp-F-split F F ()
imp-F-split F Z ()
imp-F-split Z T ()
imp-F-split Z F _ = inr refl , inl refl
imp-F-split Z Z _ = inr refl , inr refl

-- T:¬φ ⟹ F:φ.
step-not-T : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) → satBranch I ρ d b →
  (SignT , neg φ) ∈ b → satBranch I ρ d ((SignF , φ) ∷ b)
step-not-T I ρ d b φ hb hmem with hb _ hmem
... | v , (u , hu , he) , hs = ext1 (u , hu , from (vF u) (to (not-T u) (trans he (to (vT v) hs)))) hb

-- F:¬φ ⟹ P:φ, the WEAK sign.
step-not-F : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) → satBranch I ρ d b →
  (SignF , neg φ) ∈ b → satBranch I ρ d ((SignP , φ) ∷ b)
step-not-F I ρ d b φ hb hmem with hb _ hmem
... | v , (u , hu , he) , hs = ext1 (u , hu , from (vP u) (to (not-F u) (trans he (to (vF v) hs)))) hb

-- T:(φ∧ψ) ⟹ T:φ and T:ψ.
step-and-T : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignT , conj φ ψ) ∈ b → satBranch I ρ d ((SignT , φ) ∷ (SignT , ψ) ∷ b)
step-and-T I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with to (and-T a c) (trans he (to (vT v) hs))
...   | ta , tc = ext2 (a , ha , from (vT a) ta) (c , hc , from (vT c) tc) hb

-- F:(φ∨ψ) ⟹ N:φ and N:ψ, both weak.
step-or-F : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignF , disj φ ψ) ∈ b → satBranch I ρ d ((SignN , φ) ∷ (SignN , ψ) ∷ b)
step-or-F I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with to (or-F a c) (trans he (to (vF v) hs))
...   | fa , fc = ext2 (a , ha , from (vN a) fa) (c , hc , from (vN c) fc) hb

-- F:(φ→ψ) ⟹ P:φ and N:ψ.
step-imp-F : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignF , imp φ ψ) ∈ b → satBranch I ρ d ((SignP , φ) ∷ (SignN , ψ) ∷ b)
step-imp-F I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with imp-F-split a c (trans he (to (vF v) hs))
...   | pa , fc = ext2 (a , ha , from (vP a) pa) (c , hc , from (vN c) fc) hb

-- T:(φ∨ψ) ⟹ T:φ | T:ψ.
step-or-T : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignT , disj φ ψ) ∈ b → satBranch I ρ d ((SignT , φ) ∷ b) ⊎ satBranch I ρ d ((SignT , ψ) ∷ b)
step-or-T I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with to (or-T a c) (trans he (to (vT v) hs))
...   | inl h = inl (ext1 (a , ha , from (vT a) h) hb)
...   | inr h = inr (ext1 (c , hc , from (vT c) h) hb)

-- T:(φ→ψ) ⟹ F:φ | T:ψ.
step-imp-T : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignT , imp φ ψ) ∈ b → satBranch I ρ d ((SignF , φ) ∷ b) ⊎ satBranch I ρ d ((SignT , ψ) ∷ b)
step-imp-T I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with imp-T-split a c (trans he (to (vT v) hs))
...   | inl h = inl (ext1 (a , ha , from (vF a) h) hb)
...   | inr h = inr (ext1 (c , hc , from (vT c) h) hb)

-- F:(φ∧ψ) ⟹ N:φ | N:ψ, both weak.
step-and-F : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ ψ : QFm) → satBranch I ρ d b →
  (SignF , conj φ ψ) ∈ b → satBranch I ρ d ((SignN , φ) ∷ b) ⊎ satBranch I ρ d ((SignN , ψ) ∷ b)
step-and-F I ρ d b φ ψ hb hmem with hb _ hmem
... | v , (a , c , ha , hc , he) , hs with to (and-F a c) (trans he (to (vF v) hs))
...   | inl h = inl (ext1 (a , ha , from (vN a) h) hb)
...   | inr h = inr (ext1 (c , hc , from (vN c) h) hb)
