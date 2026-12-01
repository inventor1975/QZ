-- Q.QZ23 — a state as a WITNESS: the value of an operator in a given vector, computed on data. Twin of
-- ../ZTL/lean/QZ23.lean (Logik1, 2026-11-29). For "above the classical maximum IN SOME STATES": a vector of data ψ with
-- held-g (the knowledge's projection holds it), qf-lit (h(d)·⟨ψ|O|ψ⟩ = h(ψᵀNψ)), ip-gvec (⟨ψ|ψ⟩ = h(ψᵀψ)); the
-- STRICT comparison A > d·c·B decides it (one witness, not the maximum). not-le-scale: a comparison may be decided on
-- the data divided by a common natural factor. The same on Q.QZ18's integers: ip-zvec, qf-lit-z.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ23 where

open import Prelude.Base
open import Prelude.List
open import Q.OF
open import Q.Born
open import Q.GS
open import Q.Ray using (ip)
import Q.QZ18 as Z18
open Z18 using (Z2; ZM; ZV; zmul)
import Q.QZ20 as Z20
import Q.QZ21 as Z21

-- ψᵀ·N·ψ and ψᵀ·ψ on integers (their checks name no field)
zqf : List ℕ → ZM → ZV → Z2
zqf l N v = Z18.zS l (λ i → Z18.zS l (λ j → zmul (v i) (zmul (N i j) (v j))))
zip : List ℕ → ZV → Z2
zip l v = Z18.zS l (λ i → zmul (v i) (v i))

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F

  mlc : (a b c : α) → mul a (mul b c) ≡ mul b (mul a c)
  mlc = Z20.mul-left-comm F I l hn

  -- ═══ over any data ring of Q.QZ21 ═══
  module W {ζ : Set} (R : Z21.DRing F I l hn ζ) where
    open Z21.DRing R
    open Z21.G F I l hn R

    gqf : List ℕ → GM → GV → ζ
    gqf m N v = gS m (λ i → gS m (λ j → rmul (v i) (rmul (N i j) (v j))))
    gip : List ℕ → GV → ζ
    gip m v = gS m (λ i → rmul (v i) (v i))

    ip-gvec : (v : GV) → ip F l (gvec v) (gvec v) ≡ h (gip l v)
    ip-gvec v = trans (S-congr _ (λ i → h (rmul (v i) (v i))) l (λ i _ → sym (h-mul (v i) (v i))))
      (sym (h-S (λ i → rmul (v i) (v i)) l))

    -- THE VALUE IN A VECTOR, ON DATA: h(d)·⟨ψ|O|ψ⟩ = h(ψᵀ·N·ψ) for O = (1/d)·N
    qf-lit : (dz : ζ) → ¬ (h dz ≡ zer) → (N : GM) (v : GV) → mul (h dz) (qf l (lit dz N) (gvec v)) ≡ h (gqf l N v)
    qf-lit dz hd N v = trans (cong (mul (h dz)) e)
      (trans (sym (mul-assoc (h dz) (sc dz) _)) (trans (cong (λ t → mul t (h (gqf l N v))) (trans (mul-comm (h dz) (sc dz)) (sc-mul dz hd))) (one-mul _)))
      where
      inner : (i : ℕ) → S l (λ j → mul (h (v i)) (mul (mul (sc dz) (h (N i j))) (h (v j)))) ≡
        mul (sc dz) (h (gS l (λ j → rmul (v i) (rmul (N i j) (v j)))))
      inner i = trans (S-congr _ (λ j → mul (sc dz) (h (rmul (v i) (rmul (N i j) (v j))))) l (λ j _ → eqj j))
        (trans (S-mul (sc dz) (λ j → h (rmul (v i) (rmul (N i j) (v j)))) l) (cong (mul (sc dz)) (sym (h-S (λ j → rmul (v i) (rmul (N i j) (v j))) l))))
        where
        eqj : (j : ℕ) → mul (h (v i)) (mul (mul (sc dz) (h (N i j))) (h (v j))) ≡ mul (sc dz) (h (rmul (v i) (rmul (N i j) (v j))))
        eqj j = trans (cong (mul (h (v i))) (mul-assoc (sc dz) (h (N i j)) (h (v j))))
          (trans (mlc (h (v i)) (sc dz) (mul (h (N i j)) (h (v j))))
            (cong (mul (sc dz)) (sym (trans (h-mul (v i) (rmul (N i j) (v j))) (cong (mul (h (v i))) (h-mul (N i j) (v j)))))))
      e : qf l (lit dz N) (gvec v) ≡ mul (sc dz) (h (gqf l N v))
      e = trans (S-congr _ _ l (λ i _ → inner i))
        (trans (S-mul (sc dz) (λ i → h (gS l (λ j → rmul (v i) (rmul (N i j) (v j))))) l)
          (cong (mul (sc dz)) (sym (h-S (λ i → gS l (λ j → rmul (v i) (rmul (N i j) (v j)))) l))))

    -- the knowledge's projection holds the vector: N_K·ψ = d·ψ on data
    held-g : (dz : ζ) → ¬ (h dz ≡ zer) → {NK : GM} {v : GV} → gvchk l (gmv l NK v) (λ i → rmul dz (v i)) ≡ true →
      veq F l (mv F l (lit dz NK) (gvec v)) (gvec v)
    held-g dz hd {NK} {v} e = lit-mv dz hd {NK} {v} e

  -- ═══ a comparison may be made on smaller numbers ═══
  nat : ℕ → α
  nat = Z18.nat F I l hn

  -- the inverse of a natural number is not negative
  inv-nat-nonneg : (k : ℕ) → ¬ (nat k ≡ zer) → le zer (Inv.inv I (nat k))
  inv-nat-nonneg k hk = le-subst F refl (sym e) (mul-nonneg (sq-nonneg (Inv.inv I (nat k))) (Z18.nat-nonneg F I l hn k))
    where
    u : mul (Inv.inv I (nat k)) (nat k) ≡ one
    u = trans (mul-comm _ _) (Inv.mul-inv I hk)
    e : Inv.inv I (nat k) ≡ mul (mul (Inv.inv I (nat k)) (Inv.inv I (nat k))) (nat k)
    e = sym (trans (mul-assoc _ _ (nat k)) (trans (cong (mul (Inv.inv I (nat k))) u) (mul-one _)))

  -- STRICTLY ABOVE, KEPT UNDER A COMMON FACTOR: if x is not ≤ y, then k·x is not ≤ k·y for a natural k that is not 0
  not-le-scale : (k : ℕ) → ¬ (nat k ≡ zer) → {x y X Y : α} → X ≡ mul (nat k) x → Y ≡ mul (nat k) y → ¬ (le x y) → ¬ (le X Y)
  not-le-scale k hk {x} {y} {X} {Y} hX hY h hle = h (le-subst F (back x) (back y) m)
    where
    u : mul (Inv.inv I (nat k)) (nat k) ≡ one
    u = trans (mul-comm _ _) (Inv.mul-inv I hk)
    hle' : le (mul (nat k) x) (mul (nat k) y)
    hle' = le-subst F hX hY hle
    m : le (mul (Inv.inv I (nat k)) (mul (nat k) x)) (mul (Inv.inv I (nat k)) (mul (nat k) y))
    m = mul-le-mul-left (inv-nat-nonneg k hk) hle'
    back : (t : α) → mul (Inv.inv I (nat k)) (mul (nat k) t) ≡ t
    back t = trans (sym (mul-assoc _ _ t)) (trans (cong (λ s → mul s t) u) (one-mul t))

  -- ═══ the same on the integer matrices of Q.QZ18 ═══
  ip-zvec : (v : ZV) → ip F l (Z18.zvec F I l hn v) (Z18.zvec F I l hn v) ≡ Z18.zi F I l hn (zip l v)
  ip-zvec v = trans (S-congr _ (λ i → Z18.zi F I l hn (zmul (v i) (v i))) l (λ i _ → sym (Z18.zi-mul F I l hn (v i) (v i))))
    (sym (Z18.zi-S F I l hn (λ i → zmul (v i) (v i)) l))

  -- THE VALUE IN A VECTOR, ON INTEGERS: d·⟨ψ|O|ψ⟩ = ψᵀ·N·ψ for O = (1/d)·N
  qf-lit-z : (d : ℕ) → ¬ (nat d ≡ zer) → (N : ZM) (v : ZV) →
    mul (nat d) (qf l (Z18.lit F I l hn d N) (Z18.zvec F I l hn v)) ≡ Z18.zi F I l hn (zqf l N v)
  qf-lit-z d hdn N v = trans (cong (mul (nat d)) e)
    (trans (sym (mul-assoc (nat d) s _)) (trans (cong (λ t → mul t (zi (zqf l N v))) (trans (mul-comm (nat d) s) (Z18.sc-mul F I l hn d hdn))) (one-mul _)))
    where
    s : α
    s = Z18.sc F I l hn d
    zi : Z2 → α
    zi = Z18.zi F I l hn
    inner : (i : ℕ) → S l (λ j → mul (zi (v i)) (mul (mul s (zi (N i j))) (zi (v j)))) ≡
      mul s (zi (Z18.zS l (λ j → zmul (v i) (zmul (N i j) (v j)))))
    inner i = trans (S-congr _ (λ j → mul s (zi (zmul (v i) (zmul (N i j) (v j))))) l (λ j _ → eqj j))
      (trans (S-mul s (λ j → zi (zmul (v i) (zmul (N i j) (v j)))) l) (cong (mul s) (sym (Z18.zi-S F I l hn (λ j → zmul (v i) (zmul (N i j) (v j))) l))))
      where
      eqj : (j : ℕ) → mul (zi (v i)) (mul (mul s (zi (N i j))) (zi (v j))) ≡ mul s (zi (zmul (v i) (zmul (N i j) (v j))))
      eqj j = trans (cong (mul (zi (v i))) (mul-assoc s (zi (N i j)) (zi (v j))))
        (trans (mlc (zi (v i)) s (mul (zi (N i j)) (zi (v j))))
          (cong (mul s) (sym (trans (Z18.zi-mul F I l hn (v i) (zmul (N i j) (v j))) (cong (mul (zi (v i))) (Z18.zi-mul F I l hn (N i j) (v j)))))))
    e : qf l (Z18.lit F I l hn d N) (Z18.zvec F I l hn v) ≡ mul s (zi (zqf l N v))
    e = trans (S-congr _ _ l (λ i _ → inner i))
      (trans (S-mul s (λ i → zi (Z18.zS l (λ j → zmul (v i) (zmul (N i j) (v j))))) l)
        (cong (mul s) (sym (Z18.zi-S F I l hn (λ i → Z18.zS l (λ j → zmul (v i) (zmul (N i j) (v j)))) l))))

-- ═══ CONTROL: the value on integers computes (ψ = 1, N = 2 on one index: ψᵀNψ = 2) ═══
module Controls where
  one-index : zqf (0 ∷ []) (λ _ _ → 2 , 0) (λ _ → 1 , 0) ≡ (2 , 0)
  one-index = refl
