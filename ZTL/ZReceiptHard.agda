-- ZTL.ZReceiptHard — the receipt is NP-hard to sharpen: an atom of the witness a ∨ ⊥(ψ) ∧ ψ is pivotal at the all-marked
-- start exactly when ψ is satisfiable on a complete marking; the judge's label always names it (it over-approximates).
-- Twin of ../ZTL/lean/ZReceiptHard.lean (Logik2, 2026-11-28). decide (a = n) is eqb; Lean's match on occurs is if.
-- Ph's constructors t f n are in scope: no variable here is named t, f or n.
module ZTL.ZReceiptHard where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZGround using (Ph; t; f; n)
open import ZTL.ZForced using (foC; phAtom; phNot; phAnd; phOr; phImp; phXor; phXnor; leqb; foC-t-mono)
open import ZTL.ContextClosure using (eqb; eqb-refl; occurs; setA; setA-self)
open import ZTL.LabelExact using (fills; pivotal; evalK-congr; eqb-false)
open import ZTL.Receipt using (labF; setA-miss)

allZ : ℕ → V
allZ _ = Z

constFree : Fm → Bool
constFree (atom _) = true
constFree top = false
constFree bot = false
constFree (neg φ) = constFree φ
constFree (conj φ ψ) = constFree φ && constFree ψ
constFree (disj φ ψ) = constFree φ && constFree ψ
constFree (imp φ ψ) = constFree φ && constFree ψ
constFree (xor φ ψ) = constFree φ && constFree ψ
constFree (xnor φ ψ) = constFree φ && constFree ψ

and-true-left : {a b : Bool} → (a && b) ≡ true → a ≡ true
and-true-left {true} _ = refl
and-true-left {false} ()

and-true-right : {a b : Bool} → (a && b) ≡ true → b ≡ true
and-true-right {true} h = h
and-true-right {false} ()

evalK-allZ : (φ : Fm) → constFree φ ≡ true → foC allZ φ ≡ n
evalK-allZ (atom _) _ = refl
evalK-allZ top ()
evalK-allZ bot ()
evalK-allZ (neg φ) h = cong phNot (evalK-allZ φ h)
evalK-allZ (conj φ ψ) h = cong₂ phAnd (evalK-allZ φ (and-true-left h)) (evalK-allZ ψ (and-true-right {constFree φ} h))
evalK-allZ (disj φ ψ) h = cong₂ phOr (evalK-allZ φ (and-true-left h)) (evalK-allZ ψ (and-true-right {constFree φ} h))
evalK-allZ (imp φ ψ) h = cong₂ phImp (evalK-allZ φ (and-true-left h)) (evalK-allZ ψ (and-true-right {constFree φ} h))
evalK-allZ (xor φ ψ) h = cong₂ phXor (evalK-allZ φ (and-true-left h)) (evalK-allZ ψ (and-true-right {constFree φ} h))
evalK-allZ (xnor φ ψ) h = cong₂ phXnor (evalK-allZ φ (and-true-left h)) (evalK-allZ ψ (and-true-right {constFree φ} h))

zfalse : Fm → Fm
zfalse ψ = conj ψ (neg ψ)

witnessR : ℕ → Fm → Fm
witnessR a ψ = conj (disj (atom a) (zfalse ψ)) ψ

-- the value of the witness, as a function of the value of a and of ψ
g : V → Ph → Ph
g x X = phAnd (phOr (phAtom x) (phAnd X (phNot X))) X

sides-ne : (x : Ph) → ¬ (g T x ≡ g F x) → x ≡ t
sides-ne t _ = refl
sides-ne f h = ⊥-elim (h refl)
sides-ne n h = ⊥-elim (h refl)

named : (a : ℕ) (ψ : Fm) → constFree ψ ≡ true → labF allZ (witnessR a ψ) a ≡ true
named a ψ hc rewrite evalK-allZ ψ hc | eqb-refl a = refl

restrict : Fm → (ℕ → V) → ℕ → V
restrict ψ c k = if occurs k ψ then c k else Z

restrict-occ : (ψ : Fm) (c : ℕ → V) (k : ℕ) → occurs k ψ ≡ true → restrict ψ c k ≡ c k
restrict-occ ψ c k h rewrite h = refl

restrict-nocc : (ψ : Fm) (c : ℕ → V) (k : ℕ) → occurs k ψ ≡ false → restrict ψ c k ≡ Z
restrict-nocc ψ c k h rewrite h = refl

fillV : V → V
fillV T = T
fillV F = F
fillV Z = T

fillT : (ℕ → V) → ℕ → V
fillT w k = fillV (w k)

fillV-ne-Z : (x : V) → ¬ (fillV x ≡ Z)
fillV-ne-Z T ()
fillV-ne-Z F ()
fillV-ne-Z Z ()

fillT-ne-Z : (w : ℕ → V) (k : ℕ) → ¬ (fillT w k ≡ Z)
fillT-ne-Z w k = fillV-ne-Z (w k)

leqb-fillV : (x : V) → leqb x (fillV x) ≡ true
leqb-fillV T = refl
leqb-fillV F = refl
leqb-fillV Z = refl

leqb-fillT : (w : ℕ → V) (k : ℕ) → leqb (w k) (fillT w k) ≡ true
leqb-fillT w k = leqb-fillV (w k)

leqb-T-eq : (y : V) → leqb T y ≡ true → y ≡ T
leqb-T-eq T _ = refl
leqb-T-eq F ()
leqb-T-eq Z ()

or-false-l : {a b : Bool} → (a || b) ≡ false → a ≡ false
or-false-l {false} _ = refl
or-false-l {true} ()

or-false-r : {a b : Bool} → (a || b) ≡ false → b ≡ false
or-false-r {false} h = h
or-false-r {true} ()

eqb-comm : (m k : ℕ) → eqb m k ≡ eqb k m
eqb-comm zero zero = refl
eqb-comm zero (suc _) = refl
eqb-comm (suc _) zero = refl
eqb-comm (suc m) (suc k) = eqb-comm m k

not-a : (a k : ℕ) (ψ : Fm) → occurs a ψ ≡ false → occurs k ψ ≡ true → ¬ (k ≡ a)
not-a a k ψ hocc hk e = true≢false (trans (sym hk) (trans (cong (λ j → occurs j ψ) e) hocc))

pivotal-iff-sat : (a : ℕ) (ψ : Fm) → occurs a ψ ≡ false →
  pivotal allZ (witnessR a ψ) a ↔ Σ (ℕ → V) (λ c → ((k : ℕ) → ¬ (c k ≡ Z)) × (foC c ψ ≡ t))
pivotal-iff-sat a ψ hocc = mk↔ fwd bwd
  where
  fwd : pivotal allZ (witnessR a ψ) a → Σ (ℕ → V) (λ c → ((k : ℕ) → ¬ (c k ≡ Z)) × (foC c ψ ≡ t))
  fwd (w1 , w2 , _ , _ , ha1 , ha2 , hd , hne) = fillT w1 , fillT-ne-Z w1 , foC-t-mono {w1} {fillT w1} (leqb-fillT w1) {ψ} hT
    where
    hx : foC w1 ψ ≡ foC w2 ψ
    hx = evalK-congr w1 w2 ψ (λ k hk → hd k (not-a a k ψ hocc hk))
    hT : foC w1 ψ ≡ t
    hT = sides-ne (foC w1 ψ) (λ e → hne (trans (cong (λ x → g x (foC w1 ψ)) ha1) (trans e (cong₂ g (sym ha2) hx))))
  bwd : Σ (ℕ → V) (λ c → ((k : ℕ) → ¬ (c k ≡ Z)) × (foC c ψ ≡ t)) → pivotal allZ (witnessR a ψ) a
  bwd (c , _ , hcT) = setA a T r , setA a F r , hfill T , hfill F , setA-self a T r , setA-self a F r , hd , hne
    where
    r = restrict ψ c
    hfill : (x : V) → fills allZ (setA a x r) (witnessR a ψ)
    hfill x = (λ k h → ⊥-elim (h refl)) ,
              (λ k ho → trans (setA-miss a x r k (trans (eqb-comm k a) (or-false-l (or-false-l ho)))) (restrict-nocc ψ c k (or-false-r ho)))
    hagree : (x : V) → foC (setA a x r) ψ ≡ t
    hagree x = trans (evalK-congr (setA a x r) c ψ (λ k hk → trans (setA-miss a x r k (eqb-false (not-a a k ψ hocc hk))) (restrict-occ ψ c k hk))) hcT
    hd : (k : ℕ) → ¬ (k ≡ a) → setA a T r k ≡ setA a F r k
    hd k hk = trans (setA-miss a T r k (eqb-false hk)) (sym (setA-miss a F r k (eqb-false hk)))
    tf : ¬ (g T t ≡ g F t)
    tf ()
    hne : ¬ (foC (setA a T r) (witnessR a ψ) ≡ foC (setA a F r) (witnessR a ψ))
    hne e = tf (trans (sym (cong₂ g (setA-self a T r) (hagree T))) (trans e (cong₂ g (setA-self a F r) (hagree F))))

conj-always-pivotal : (a : ℕ) (ψ : Fm) → constFree ψ ≡ true → occurs a ψ ≡ false → pivotal allZ (conj (atom a) ψ) a
conj-always-pivotal a ψ hc hocc = setA a T allZ , setA a F allZ , hfill T , hfill F , setA-self a T allZ , setA-self a F allZ , hd , hne
  where
  hfill : (x : V) → fills allZ (setA a x allZ) (conj (atom a) ψ)
  hfill x = (λ k h → ⊥-elim (h refl)) , (λ k ho → setA-miss a x allZ k (trans (eqb-comm k a) (or-false-l ho)))
  hZ : (x : V) → foC (setA a x allZ) ψ ≡ n
  hZ x = trans (evalK-congr (setA a x allZ) allZ ψ (λ k hk → setA-miss a x allZ k (eqb-false (not-a a k ψ hocc hk)))) (evalK-allZ ψ hc)
  hd : (k : ℕ) → ¬ (k ≡ a) → setA a T allZ k ≡ setA a F allZ k
  hd k hk = trans (setA-miss a T allZ k (eqb-false hk)) (sym (setA-miss a F allZ k (eqb-false hk)))
  nf : ¬ (phAnd t n ≡ phAnd f n)
  nf ()
  hne : ¬ (foC (setA a T allZ) (conj (atom a) ψ) ≡ foC (setA a F allZ) (conj (atom a) ψ))
  hne e = nf (trans (sym (cong₂ (λ x X → phAnd (phAtom x) X) (setA-self a T allZ) (hZ T)))
             (trans e (cong₂ (λ x X → phAnd (phAtom x) X) (setA-self a F allZ) (hZ F))))
