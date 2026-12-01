-- ZTL.Emergence — when can strong emergence be established? (2026-11-27, the curator, after Mary's room and «sensus
-- est, ergo est»: «Сможет ли ZTL отделить эмерджентное, или установить его существование» … «Принимаю. Запиши это или
-- теорема получается?»)
--
-- SETTING. A BASE is a valuation b : ℕ → V of the base atoms (the physical facts of one case). A quantity q (the sensing
-- of that case, a value of V) is FIXED BY THE BASE through a formula φ when evalF b φ ≡ q. "q supervenes on the base"
-- means: one φ fixes q in every case. "q is strongly emergent over the base" means: no φ does.
--
-- PROVED HERE (no postulates, --safe --without-K):
-- (1) one-case-fits      — one case NEVER refutes supervenience: any act-grounded value (T or F) of one case is fixed by
--                          some formula over any base (top or bot).
-- (2) twin-refutes-all   — a WITNESSED TWIN refutes it for EVERY formula at once: two cases whose bases agree atom by
--                          atom and whose q differ admit no φ fixing q in both. A universal over all formulas, from the
--                          pointwise congruence of evaluation.
-- (3) zombie-on-credit   — a CONCEIVED twin refutes nothing: with q₂ = Z (no act witnesses the absence), Z refines to
--                          q₁ and then one formula fixes both cases.
-- (4) emergence-relative — emergence over a base is not emergence over a larger base: if the twins differ at one atom k
--                          outside the declared base, the formula `atom k` fixes q in both. So strong emergence is only
--                          ever established RELATIVE to a declared base, and "the base is all of physics" stays a premise.
-- The judge's runs on the same four situations (Mary before/after, a witnessed twin, the zombie, "all physics"):
-- research/mary/judge_emergence.py. Lean twin: ../ZTL/lean/Emergence.lean.
-- NOT CLAIMED: that sensing is or is not emergent. The theorem says what kind of ground would settle it.
module ZTL.Emergence where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZForced using (leqb)

-- φ fixes q in the case with base b.
fixes : Fm → (ℕ → V) → V → Set
fixes φ b q = evalF b φ ≡ q

-- (1) One case never refutes supervenience.
one-case-fits-T : (b : ℕ → V) → Σ Fm (λ φ → fixes φ b T)
one-case-fits-T b = top , refl

one-case-fits-F : (b : ℕ → V) → Σ Fm (λ φ → fixes φ b F)
one-case-fits-F b = bot , refl

-- (2) A witnessed twin refutes supervenience for every formula.
twin-refutes-all : (b₁ b₂ : ℕ → V) (q₁ q₂ : V) → ((n : ℕ) → b₁ n ≡ b₂ n) → ¬ (q₁ ≡ q₂) →
                   (φ : Fm) → ¬ (fixes φ b₁ q₁ × fixes φ b₂ q₂)
twin-refutes-all b₁ b₂ q₁ q₂ same differ φ (f₁ , f₂) =
  differ (trans (sym f₁) (trans (evalF-congr same φ) f₂))

-- (3) A conceived twin (q₂ = Z) refutes nothing: Z refines to q₁, and then `top` fixes both cases when q₁ = T.
zombie-on-credit : (b₁ b₂ : ℕ → V) →
                   (leqb Z T ≡ true) × fixes top b₁ T × fixes top b₂ T
zombie-on-credit b₁ b₂ = refl , (refl , refl)

-- (4) Emergence is relative to the declared base. Two cases may agree on every atom but one, k, that was left out of the
-- declared base. If q follows atom k in both cases, then `atom k` fixes q in both: over the larger base the twins are
-- no twins.
emergence-relative : (e₁ e₂ : ℕ → V) (k : ℕ) → ((n : ℕ) → ¬ (n ≡ k) → e₁ n ≡ e₂ n) →
                     (q₁ q₂ : V) → q₁ ≡ e₁ k → q₂ ≡ e₂ k → fixes (atom k) e₁ q₁ × fixes (atom k) e₂ q₂
emergence-relative e₁ e₂ k _ q₁ q₂ h₁ h₂ = sym h₁ , sym h₂

-- THE THEOREM. One case never establishes strong emergence. A witnessed twin establishes it over the declared base, for
-- every formula at once. A conceived twin does not establish it. And over a larger base it may vanish, so "this base
-- is all of physics" stays a premise.
emergence-verdict :
  ((b : ℕ → V) → Σ Fm (λ φ → fixes φ b T)) ×
  ((b₁ b₂ : ℕ → V) (q₁ q₂ : V) → ((n : ℕ) → b₁ n ≡ b₂ n) → ¬ (q₁ ≡ q₂) → (φ : Fm) → ¬ (fixes φ b₁ q₁ × fixes φ b₂ q₂)) ×
  (leqb Z T ≡ true) ×
  ((e₁ e₂ : ℕ → V) (k : ℕ) → ((n : ℕ) → ¬ (n ≡ k) → e₁ n ≡ e₂ n) →
     (q₁ q₂ : V) → q₁ ≡ e₁ k → q₂ ≡ e₂ k → fixes (atom k) e₁ q₁ × fixes (atom k) e₂ q₂)
emergence-verdict =
  one-case-fits-T , (twin-refutes-all , (refl , emergence-relative))
