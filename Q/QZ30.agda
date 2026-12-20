-- Q.QZ30 — evolution between moments: Heisenberg = Schrödinger. Twin of ../ZTL/lean/QZ30.lean (Logik2, 2026-12-17).
-- ip-mv-tr: ⟨M u, v⟩ = ⟨u, Mᵀ v⟩ for any matrix; push-pull: with W·Wᵀ = 1 and Wᵀ·W = 1, carrying a state through the
-- pulled-back questions WᵀXW is Wᵀ applied to carrying W·ψ through the questions; weight-evolve: the record Xs, the step
-- W, then Ys has the weight of Xs then Ys pulled back. "WᵀPW is a projector" is Q.Cx.good-cj (2026-11-28).
-- Stage 2(b) of the certificates for the QZ judge's new layers. --safe --without-K, no postulates. Written with AI.
module Q.QZ30 where

open import Prelude.Base
open import Prelude.List
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Born
open import Q.GS
open import Q.Ray using (ip)
open import Q.Cx using (tr)
import Q.QZ20 as Z20
open import Q.QZ24

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)

  ip-mv-tr : (M : Mat F) (u v : Vec F) → ip F l (mv F l M u) v ≡ ip F l u (mv F l (tr M) v)
  ip-mv-tr M u v =
    trans (S-congr _ (λ i → S l (λ k → mul (mul (M i k) (u k)) (v i))) l (λ i _ → sym (S-mul-right (v i) (λ k → mul (M i k) (u k)) l)))
      (trans (S-swap (λ i k → mul (mul (M i k) (u k)) (v i)) l l)
        (S-congr _ _ l (λ k hk → trans (S-congr _ (λ i → mul (u k) (mul (M i k) (v i))) l
            (λ i hi → eq-of-normC (E ((M i k) ∷ (u k) ∷ (v i) ∷ [])) (pmul (pmul (atom 0) (atom 1)) (atom 2)) (pmul (atom 1) (pmul (atom 0) (atom 2))) refl))
          (S-mul (u k) (λ i → mul (M i k) (v i)) l))))

  pull : Mat F → Mat F → Mat F
  pull W X = matMul F l (matMul F l (tr W) X) W

  push-append : (Xs Ys : List (Mat F)) (ψ : Vec F) → push F I l hn (Xs ++ Ys) ψ ≡ push F I l hn Ys (push F I l hn Xs ψ)
  push-append [] Ys ψ = refl
  push-append (X ∷ Xs) Ys ψ = push-append Xs Ys (mv F l X ψ)

  mv-back : {W : Mat F} → meq F l (matMul F l W (tr W)) (matOne F) → (a : Vec F) → veq F l (mv F l W (mv F l (tr W) a)) a
  mv-back {W} h a i hi = trans (sym (mv-mul F l W (tr W) a i))
    (trans (mv-congr F l {matMul F l W (tr W)} {matOne F} {a} {a} h (λ _ _ → refl) i hi) (Z20.mv-one F I l hn a i hi))

  push-pull : {W : Mat F} → meq F l (matMul F l W (tr W)) (matOne F) → meq F l (matMul F l (tr W) W) (matOne F) →
    (Ys : List (Mat F)) (v : Vec F) →
    veq F l (push F I l hn (map (pull W) Ys) v) (mv F l (tr W) (push F I l hn Ys (mv F l W v)))
  push-pull {W} h1 h2 [] v i hi = sym (trans (sym (mv-mul F l (tr W) W v i))
    (trans (mv-congr F l {matMul F l (tr W) W} {matOne F} {v} {v} h2 (λ _ _ → refl) i hi) (Z20.mv-one F I l hn v i hi)))
  push-pull {W} h1 h2 (Y ∷ Ys) v i hi =
    trans (push-pull h1 h2 Ys (mv F l (pull W Y) v) i hi)
      (mv-congr F l {tr W} {tr W} {push F I l hn Ys (mv F l W (mv F l (pull W Y) v))} {push F I l hn Ys (mv F l Y (mv F l W v))}
        (λ _ _ _ _ → refl) (push-congr F I l hn Ys e) i hi)
    where
    s1 : (j : ℕ) → mv F l (pull W Y) v j ≡ mv F l (tr W) (mv F l Y (mv F l W v)) j
    s1 j = trans (mv-mul F l (matMul F l (tr W) Y) W v j) (mv-mul F l (tr W) Y (mv F l W v) j)
    e : veq F l (mv F l W (mv F l (pull W Y) v)) (mv F l Y (mv F l W v))
    e k hk = trans (mv-congr F l {W} {W} {mv F l (pull W Y) v} {mv F l (tr W) (mv F l Y (mv F l W v))} (λ _ _ _ _ → refl)
      (λ j _ → s1 j) k hk) (mv-back h1 (mv F l Y (mv F l W v)) k hk)

  weight-evolve : {W : Mat F} → meq F l (matMul F l W (tr W)) (matOne F) → meq F l (matMul F l (tr W) W) (matOne F) →
    (Xs Ys : List (Mat F)) (ψ : Vec F) → weight F I l hn (Xs ++ map (pull W) Ys) ψ ≡ weight F I l hn (Xs ++ (W ∷ Ys)) ψ
  weight-evolve {W} h1 h2 Xs Ys ψ =
    trans (cong₂ (ip F l) (push-append Xs (map (pull W) Ys) ψ) (push-append Xs (map (pull W) Ys) ψ))
      (trans (ip-congr F l {pa} {mv F l (tr W) b} {pa} {mv F l (tr W) b} hp hp)
        (trans (ip-mv-tr (tr W) b (mv F l (tr W) b))
          (trans (ip-congr F l {b} {b} {mv F l W (mv F l (tr W) b)} {b} (λ _ _ → refl) (mv-back h1 b))
            (sym (cong₂ (ip F l) (push-append Xs (W ∷ Ys) ψ) (push-append Xs (W ∷ Ys) ψ))))))
    where
    a = push F I l hn Xs ψ
    pa = push F I l hn (map (pull W) Ys) a
    b = push F I l hn Ys (mv F l W a)
    hp = push-pull h1 h2 Ys a
