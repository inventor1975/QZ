-- ZTL.ZParamTableau — the quantifier steps, on branches. A step is sound when it preserves satisfiability.
--   γ on T:∀  instantiate with ANY parameter: the model does not move (holds-inst);
--   δ on T:∃  instantiate with a FRESH parameter: the model moves to the witness, and freshness says it is safe;
--   γ on F:∃  needs a VALUE for the instance — over an arbitrary domain a classical fact — so it carries an explicit
--             totality hypothesis (Total), visible in the statement, not smuggled into Holds.
-- Twin of ../ZTL/lean/ZParamTableau.lean.
module ZTL.ZParamTableau where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.ContextClosure using (eqb-refl)
open import ZTL.TableauCert using (Sign; SignT; SignF; SignN; vT; vF; vN; vN-neq)
open import ZTL.ZParamSyntax

QNode : Set
QNode = Sign × QFm

Branch : Set
Branch = List QNode

-- One node is satisfied when the formula takes a value the sign admits.
satNode : {α : Set} → (ℕ → List α → V) → (ℕ → α) → α → QNode → Set
satNode I ρ d nd = Σ V (λ v → Holds I ρ d [] (snd nd) v × (fst nd v ≡ true))

satBranch : {α : Set} → (ℕ → List α → V) → (ℕ → α) → α → Branch → Set
satBranch I ρ d b = (nd : QNode) → nd ∈ b → satNode I ρ d nd

-- A parameter is fresh for a branch when it occurs in none of its formulas.
freshFor : ℕ → Branch → Set
freshFor c b = (nd : QNode) → nd ∈ b → occurs c (snd nd) ≡ false

-- γ on T:∀ — the model does not move.
gamma-all-step : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) (c : ℕ) →
  satBranch I ρ d b → (SignT , qall φ) ∈ b → satBranch I ρ d ((SignT , inst c 0 φ) ∷ b)
gamma-all-step I ρ d b φ c hb hmem .(SignT , inst c 0 φ) here with hb _ hmem
... | v , hv , hs = T , from (holds-inst I ρ d c φ [] T 0) (to (fst hv) (to (vT v) hs) (ρ c)) , refl
gamma-all-step I ρ d b φ c hb hmem nd (there ht) = hb nd ht

upd-self : {α : Set} (ρ : ℕ → α) (c : ℕ) (a : α) → upd ρ c a c ≡ a
upd-self ρ c a rewrite eqb-refl c = refl

-- δ on T:∃ — the model moves, and freshness says it is safe.
delta-ex-step : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) (b : Branch) (φ : QFm) (c : ℕ) →
  satBranch I ρ d b → (SignT , qex φ) ∈ b → freshFor c ((SignT , qex φ) ∷ b) →
  Σ α (λ a → satBranch I (upd ρ c a) d ((SignT , inst c 0 φ) ∷ b))
delta-ex-step {α} I ρ d b φ c hb hmem hfresh with hb _ hmem
... | v , hv , hs with to (fst hv) (to (vT v) hs)
...   | a , ha = a , sat
  where
  sat : satBranch I (upd ρ c a) d ((SignT , inst c 0 φ) ∷ b)
  sat .(SignT , inst c 0 φ) here = T , from (holds-inst I (upd ρ c a) d c φ [] T 0)
    (subst (λ x → Holds I (upd ρ c a) d (x ∷ []) φ T) (sym (upd-self ρ c a))
      (from (holds-fresh I ρ c a d φ (a ∷ []) T (hfresh _ here)) ha)) , refl
  sat nd (there ht) with hb nd ht
  ... | w , hw , hsw = w , from (holds-fresh I ρ c a d (snd nd) [] w (hfresh nd (there ht))) hw , hsw

-- Every formula takes a value under this model: over an arbitrary domain a CLASSICAL assumption — a hypothesis.
Total : {α : Set} → (ℕ → List α → V) → (ℕ → α) → α → Set
Total {α} I ρ d = (φ : QFm) (η : List α) → Σ V (λ v → Holds I ρ d η φ v)

-- γ on F:∃ — and the cost is in the statement.
gamma-ex-step : {α : Set} (I : ℕ → List α → V) (ρ : ℕ → α) (d : α) → Total I ρ d → (b : Branch) (φ : QFm) (c : ℕ) →
  satBranch I ρ d b → (SignF , qex φ) ∈ b → satBranch I ρ d ((SignN , inst c 0 φ) ∷ b)
gamma-ex-step I ρ d htot b φ c hb hmem .(SignN , inst c 0 φ) here with hb _ hmem | htot (inst c 0 φ) []
... | v , hv , hs | u , hu = u , hu , from (vN u) (from (vN-neq u) hnT)
  where
  FT : ¬ (F ≡ T)
  FT ()
  hno : ¬ Σ _ (λ a → Holds I ρ d (a ∷ []) φ T)
  hno hx = FT (trans (sym (to (vF v) hs)) (from (fst hv) hx))
  hnT : ¬ (u ≡ T)
  hnT huT = hno (ρ c , to (holds-inst I ρ d c φ [] T 0) (subst (Holds I ρ d [] (inst c 0 φ)) huT hu))
gamma-ex-step I ρ d htot b φ c hb hmem nd (there ht) = hb nd ht
