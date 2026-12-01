-- ZTL.Frame — the three mini-theorems of incompatibility (MT1 contraposition, MT2 quarantine, MT3 collapse).
-- Twin of ../ZTL/lean/Frame.lean (Logik2, 2026-11-28).
module ZTL.Frame where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide)

cells : (znot Z ≡ F) × (zimp T Z ≡ F)
cells = refl , refl

mt1-contraposition-impossible : ¬ (zimp T Z ≡ zimp (znot Z) (znot T))
mt1-contraposition-impossible = decide

-- the four cells as hypotheses, as in Lean; the conclusion is read after rewriting with them
mt1-from-the-cells : znot Z ≡ F → zimp T Z ≡ F → znot T ≡ F → zimp F F ≡ T → ¬ (zimp T Z ≡ zimp (znot Z) (znot T))
mt1-from-the-cells h1 h2 h3 h4 e = FT (trans (sym h2) (trans e (trans (cong₂ zimp h1 h3) h4)))
  where FT : ¬ (F ≡ T)
        FT ()

mt2-housing-means-fixed-point : (v : V) → ¬ (znot v ≡ v)
mt2-housing-means-fixed-point = decide

mt2-pessimism-excludes-Z : (znot Z ≡ F) × ¬ (F ≡ Z)
mt2-pessimism-excludes-Z = decide

mt2-quarantine-irremovable : ((v : V) → ¬ (znot v ≡ v)) × (znot Z ≡ F) × ¬ (F ≡ Z)
mt2-quarantine-irremovable = decide

beval : (ℕ → Bool) → Fm → Bool
beval b (atom n) = b n
beval b top = true
beval b bot = false
beval b (neg φ) = not (beval b φ)
beval b (conj φ ψ) = beval b φ && beval b ψ
beval b (disj φ ψ) = beval b φ || beval b ψ
beval b (imp φ ψ) = not (beval b φ) || beval b ψ
beval b (xor φ ψ) = beval b φ !=B beval b ψ
beval b (xnor φ ψ) = beval b φ ==B beval b ψ

collapse : V → Bool
collapse T = true
collapse F = false
collapse Z = false

embed : Bool → V
embed true = T
embed false = F

embed-not : (a : Bool) → znot (embed a) ≡ embed (not a)
embed-not true = refl
embed-not false = refl

embed-and : (a b : Bool) → zand (embed a) (embed b) ≡ embed (a && b)
embed-and true true = refl
embed-and true false = refl
embed-and false true = refl
embed-and false false = refl

embed-or : (a b : Bool) → zor (embed a) (embed b) ≡ embed (a || b)
embed-or true true = refl
embed-or true false = refl
embed-or false true = refl
embed-or false false = refl

embed-imp : (a b : Bool) → zimp (embed a) (embed b) ≡ embed (not a || b)
embed-imp true true = refl
embed-imp true false = refl
embed-imp false true = refl
embed-imp false false = refl

embed-xor : (a b : Bool) → zxor (embed a) (embed b) ≡ embed (a !=B b)
embed-xor true true = refl
embed-xor true false = refl
embed-xor false true = refl
embed-xor false false = refl

embed-xnor : (a b : Bool) → zxnor (embed a) (embed b) ≡ embed (a ==B b)
embed-xnor true true = refl
embed-xnor true false = refl
embed-xnor false true = refl
embed-xnor false false = refl

mt3-collapse-is-classical : (v : ℕ → V) (φ : Fm) →
  evalF (λ n → embed (collapse (v n))) φ ≡ embed (beval (λ n → collapse (v n)) φ)
mt3-collapse-is-classical v (atom n) = refl
mt3-collapse-is-classical v top = refl
mt3-collapse-is-classical v bot = refl
mt3-collapse-is-classical v (neg φ) = trans (cong znot (mt3-collapse-is-classical v φ)) (embed-not (beval (λ n → collapse (v n)) φ))
mt3-collapse-is-classical v (conj φ ψ) = trans (cong₂ zand (mt3-collapse-is-classical v φ) (mt3-collapse-is-classical v ψ)) (embed-and (beval (λ n → collapse (v n)) φ) (beval (λ n → collapse (v n)) ψ))
mt3-collapse-is-classical v (disj φ ψ) = trans (cong₂ zor (mt3-collapse-is-classical v φ) (mt3-collapse-is-classical v ψ)) (embed-or (beval (λ n → collapse (v n)) φ) (beval (λ n → collapse (v n)) ψ))
mt3-collapse-is-classical v (imp φ ψ) = trans (cong₂ zimp (mt3-collapse-is-classical v φ) (mt3-collapse-is-classical v ψ)) (embed-imp (beval (λ n → collapse (v n)) φ) (beval (λ n → collapse (v n)) ψ))
mt3-collapse-is-classical v (xor φ ψ) = trans (cong₂ zxor (mt3-collapse-is-classical v φ) (mt3-collapse-is-classical v ψ)) (embed-xor (beval (λ n → collapse (v n)) φ) (beval (λ n → collapse (v n)) ψ))
mt3-collapse-is-classical v (xnor φ ψ) = trans (cong₂ zxnor (mt3-collapse-is-classical v φ) (mt3-collapse-is-classical v ψ)) (embed-xnor (beval (λ n → collapse (v n)) φ) (beval (λ n → collapse (v n)) ψ))

mt3-every-tautology-returns : (v : ℕ → V) (φ : Fm) → ((b : ℕ → Bool) → beval b φ ≡ true) →
  evalF (λ n → embed (collapse (v n))) φ ≡ T
mt3-every-tautology-returns v φ htaut = trans (mt3-collapse-is-classical v φ) (cong embed (htaut (λ n → collapse (v n))))

or-not : (a : Bool) → (not a || a) ≡ true
or-not true = refl
or-not false = refl

or-not' : (a : Bool) → (a || not a) ≡ true
or-not' true = refl
or-not' false = refl

mt3-imp-refl-returns : (v : ℕ → V) (n : ℕ) → evalF (λ k → embed (collapse (v k))) (imp (atom n) (atom n)) ≡ T
mt3-imp-refl-returns v n = mt3-every-tautology-returns v (imp (atom n) (atom n)) (λ b → or-not (b n))

mt3-lem-returns : (v : ℕ → V) (n : ℕ) → evalF (λ k → embed (collapse (v k))) (disj (atom n) (neg (atom n))) ≡ T
mt3-lem-returns v n = mt3-every-tautology-returns v (disj (atom n) (neg (atom n))) (λ b → or-not' (b n))

mt3-the-fork : (n : ℕ) → evalF (λ _ → Z) (imp (atom n) (atom n)) ≡ F
mt3-the-fork n = refl
