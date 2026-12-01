-- ZTL.TableauCertN — the native engine: direct signed rules for →, ⊕, ↔ (no reduction to the basis), its certificate
-- (closesN-iff: it closes ⇔ the signed branch is unsatisfiable) and engine equivalence (engines-agree: both engines give
-- identical verdicts).
-- Twin of ../ZTL/lean/TableauCertN.lean (Logik2, 2026-11-28). The cases atom, ⊤, ⊥, ¬, ∧, ∨ are TableauCert's word for
-- word (closes → closesN). CHANGED: the decrease bounds (impB1 … xnorB, dropBound) are stated against Agda's `size`
-- (TableauCert writes Lean's sizes out recursively), not as Lean's Nat expressions.
module ZTL.TableauCertN where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-+-r; ≤-+-l; +-assoc; +-comm; subst)
open import Prelude.List
open import ZTL.Values
open import ZTL.Formula
open import ZTL.Decide using (decide)
open import ZTL.Cover
open import ZTL.TableauCert
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

addShuffle : (a b r : ℕ) → (a + (b + r)) + 1 ≡ ((a + b) + 1) + r
addShuffle a b r =
  trans (+-assoc a (b + r) 1)
  (trans (cong (λ q → a + q) (+-assoc b r 1))
  (trans (cong (λ q → a + (b + q)) (+-comm r 1))
  (trans (cong (λ q → a + q) (sym (+-assoc b 1 r)))
  (trans (sym (+-assoc a (b + 1) r))
         (cong (λ q → q + r) (sym (+-assoc a b 1)))))))

boolEqOfIff : (a b : Bool) → ((a ≡ true) ↔ (b ≡ true)) → a ≡ b
boolEqOfIff true true _ = refl
boolEqOfIff false false _ = refl
boolEqOfIff true false h = ⊥-elim (tf (_↔_.to h refl))
  where tf : ¬ (false ≡ true)
        tf ()
boolEqOfIff false true h = ⊥-elim (tf (_↔_.from h refl))
  where tf : ¬ (false ≡ true)
        tf ()

SAT-head-or2 : {e : Env} {nd a1 a2 b1 b2 : Node} {ws : List Node} →
  ((v : ℕ → V) → satN v nd ↔ ((satN v a1 × satN v a2) ⊎ (satN v b1 × satN v b2))) →
  SAT e (nd ∷ ws) ↔ (SAT e (a1 ∷ a2 ∷ ws) ⊎ SAT e (b1 ∷ b2 ∷ ws))
SAT-head-or2 {e} {nd} {a1} {a2} {b1} {b2} {ws} h = mk↔ fwd bwd
  where
  fwd : SAT e (nd ∷ ws) → SAT e (a1 ∷ a2 ∷ ws) ⊎ SAT e (b1 ∷ b2 ∷ ws)
  fwd (v , ok , h1 , h2) with _↔_.to (h v) h1
  ... | inl (x , y) = inl (v , ok , x , y , h2)
  ... | inr (x , y) = inr (v , ok , x , y , h2)
  bwd : SAT e (a1 ∷ a2 ∷ ws) ⊎ SAT e (b1 ∷ b2 ∷ ws) → SAT e (nd ∷ ws)
  bwd (inl (v , ok , x , y , h2)) = v , ok , _↔_.from (h v) (inl (x , y)) , h2
  bwd (inr (v , ok , x , y , h2)) = v , ok , _↔_.from (h v) (inr (x , y)) , h2

-- the native tables, read as signs (each by running the decision)
impT : (x y : V) → (zimp x y ≡ T) ↔ ((SignF x ≡ true) ⊎ (SignT y ≡ true))
impT = decide
impF : (x y : V) → (zimp x y ≡ F) ↔ ((SignP x ≡ true) × (SignN y ≡ true))
impF = decide
xorT : (x y : V) → (zxor x y ≡ T) ↔ (((SignT x ≡ true) × (SignF y ≡ true)) ⊎ ((SignF x ≡ true) × (SignT y ≡ true)))
xorT = decide
xorF : (x y : V) → (zxor x y ≡ F) ↔ (((SignP x ≡ true) × (SignP y ≡ true)) ⊎ ((SignN x ≡ true) × (SignN y ≡ true)))
xorF = decide
xnorT : (x y : V) → (zxnor x y ≡ T) ↔ (((SignT x ≡ true) × (SignT y ≡ true)) ⊎ ((SignF x ≡ true) × (SignF y ≡ true)))
xnorT = decide
xnorF : (x y : V) → (zxnor x y ≡ F) ↔ (((SignP x ≡ true) × (SignN y ≡ true)) ⊎ ((SignN x ≡ true) × (SignP y ≡ true)))
xnorF = decide

------------------------------------------------------------------------
-- The native engine

closesN : ℕ → Env → List Node → Bool
closesN zero _ _ = false
closesN (suc f) e [] = false
closesN (suc f) e ((s , atom n) ∷ rest) = if sIsEmpty (inter (e n) s) then true else closesN f (upd e n (inter (e n) s)) rest
closesN (suc f) e ((s , top) ∷ rest) = if s T then closesN f e rest else true
closesN (suc f) e ((s , bot) ∷ rest) = if s F then closesN f e rest else true
closesN (suc f) e ((s , neg φ) ∷ rest) =
  if s T then (if s F then closesN f e rest else closesN f e ((SignF , φ) ∷ rest))
  else (if s F then closesN f e ((SignP , φ) ∷ rest) else true)
closesN (suc f) e ((s , conj φ ψ) ∷ rest) =
  if s T then (if s F then closesN f e rest else closesN f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest))
  else (if s F then (closesN f e ((SignN , φ) ∷ rest) && closesN f e ((SignN , ψ) ∷ rest)) else true)
closesN (suc f) e ((s , disj φ ψ) ∷ rest) =
  if s T then (if s F then closesN f e rest else (closesN f e ((SignT , φ) ∷ rest) && closesN f e ((SignT , ψ) ∷ rest)))
  else (if s F then closesN f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) else true)
closesN (suc f) e ((s , imp φ ψ) ∷ rest) =
  if s T then (if s F then closesN f e rest else (closesN f e ((SignF , φ) ∷ rest) && closesN f e ((SignT , ψ) ∷ rest)))
  else (if s F then closesN f e ((SignP , φ) ∷ (SignN , ψ) ∷ rest) else true)
closesN (suc f) e ((s , xor φ ψ) ∷ rest) =
  if s T then (if s F then closesN f e rest else (closesN f e ((SignT , φ) ∷ (SignF , ψ) ∷ rest) && closesN f e ((SignF , φ) ∷ (SignT , ψ) ∷ rest)))
  else (if s F then (closesN f e ((SignP , φ) ∷ (SignP , ψ) ∷ rest) && closesN f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest)) else true)
closesN (suc f) e ((s , xnor φ ψ) ∷ rest) =
  if s T then (if s F then closesN f e rest else (closesN f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest) && closesN f e ((SignF , φ) ∷ (SignF , ψ) ∷ rest)))
  else (if s F then (closesN f e ((SignP , φ) ∷ (SignN , ψ) ∷ rest) && closesN f e ((SignN , φ) ∷ (SignP , ψ) ∷ rest)) else true)

------------------------------------------------------------------------
-- Decrease bounds (against Agda's size)

b1 : (A X w : ℕ) → A ≤ X → suc (A + w) ≤ suc X + w
b1 A X w h = s≤s (+-mono-l w h)

b2 : (A B X w : ℕ) → A + B ≤ X → suc (A + (B + w)) ≤ suc X + w
b2 A B X w h = s≤s (≤-trans (≤-≡ (sym (+-assoc A B w))) (+-mono-l w h))

impX : (φ ψ : Fm) → size φ + size ψ ≤ suc (suc (suc (size φ + size ψ)))
impX φ ψ = ≤-trans ≤-suc (≤-trans ≤-suc ≤-suc)

impB1 : (φ ψ : Fm) (w : ℕ) → suc (size φ + w) ≤ size (imp φ ψ) + w
impB1 φ ψ w = b1 (size φ) _ w (≤-trans (≤-+-r (size φ) (size ψ)) (impX φ ψ))

impB2 : (φ ψ : Fm) (w : ℕ) → suc (size ψ + w) ≤ size (imp φ ψ) + w
impB2 φ ψ w = b1 (size ψ) _ w (≤-trans (≤-+-l (size φ) (size ψ)) (impX φ ψ))

impB3 : (φ ψ : Fm) (w : ℕ) → suc (size φ + (size ψ + w)) ≤ size (imp φ ψ) + w
impB3 φ ψ w = b2 (size φ) (size ψ) _ w (impX φ ψ)

xorB : (φ ψ : Fm) (w : ℕ) → suc (size φ + (size ψ + w)) ≤ size (xor φ ψ) + w
xorB φ ψ w = b2 (size φ) (size ψ) _ w
  (≤-trans (≤-trans ≤-suc ≤-suc) (≤-trans (≤-+-l (suc (size φ + suc (size ψ))) (suc (suc (size φ) + size ψ))) (≤-trans ≤-suc ≤-suc)))

xnorB : (φ ψ : Fm) (w : ℕ) → suc (size φ + (size ψ + w)) ≤ size (xnor φ ψ) + w
xnorB φ ψ w = b2 (size φ) (size ψ) _ w
  (≤-trans ≤-suc (≤-trans (≤-+-r (suc (size φ + size ψ)) (suc (suc (size φ) + suc (size ψ)))) (≤-trans ≤-suc ≤-suc)))

dropBound : (χ : Fm) (w : ℕ) → suc w ≤ size χ + w
dropBound χ w = +-mono-l w (size-pos χ)

------------------------------------------------------------------------
-- THE NATIVE ENGINE'S CERTIFICATE: it closes ⇔ the branch is unsatisfiable.

closesN-iff : (fuel : ℕ) (e : Env) (ws : List Node) → suc (wsize ws) ≤ fuel → ((n : ℕ) → sIsEmpty (e n) ≡ false) →
  (closesN fuel e ws ≡ true) ↔ ¬ SAT e ws
closesN-iff zero e ws () he
closesN-iff (suc f) e [] hle he = mk↔ (λ ()) (λ h → ⊥-elim (h ((λ n → sPick (e n)) , (λ n → sPick-mem (e n) (he n)) , tt)))
closesN-iff (suc f) e ((s , atom n) ∷ rest) hle he with sIsEmpty (inter (e n) s) in hemp
... | true = mk↔ (λ _ (v , ok , h1 , _) → tf (trans (sym (sNonempty-of-mem {inter (e n) s} (v n) (from (andEqTrue (e n (v n)) (s (v n))) (ok n , h1)))) hemp)) (λ _ → refl)
  where
  tf : ¬ (false ≡ true)
  tf ()
... | false = ↔t (closesN-iff f (upd e n (inter (e n) s)) rest (step ≤-refl hle) he') (notCongr (↔s (SAT-atom {e} {s} {n} {rest})))
  where
  he' : (m : ℕ) → sIsEmpty (upd e n (inter (e n) s) m) ≡ false
  he' m with eqb m n
  ... | true = hemp
  ... | false = he m
closesN-iff (suc f) e ((s , top) ∷ rest) hle he = aux (s T) refl
  where
  tf : ¬ (false ≡ true)
  tf ()
  aux : (b : Bool) → s T ≡ b → ((if b then closesN f e rest else true) ≡ true) ↔ ¬ SAT e ((s , top) ∷ rest)
  aux true hT = ↔t (closesN-iff f e rest (step ≤-refl hle) he) (notCongr (↔s (SAT-head-true {e} {s , top} {rest} (λ _ → hT))))
  aux false hT = mk↔ (λ _ → SAT-head-false {e} {s , top} {rest} (λ _ h1 → tf (trans (sym hT) h1))) (λ _ → refl)
closesN-iff (suc f) e ((s , bot) ∷ rest) hle he = aux (s F) refl
  where
  tf : ¬ (false ≡ true)
  tf ()
  aux : (b : Bool) → s F ≡ b → ((if b then closesN f e rest else true) ≡ true) ↔ ¬ SAT e ((s , bot) ∷ rest)
  aux true hF = ↔t (closesN-iff f e rest (step ≤-refl hle) he) (notCongr (↔s (SAT-head-true {e} {s , bot} {rest} (λ _ → hF))))
  aux false hF = mk↔ (λ _ → SAT-head-false {e} {s , bot} {rest} (λ _ h1 → tf (trans (sym hF) h1))) (λ _ → refl)
closesN-iff (suc f) e ((s , neg φ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (dropN φ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , neg φ} {rest} (λ v → mem-cls-both {s = s} (hcls v) hT hF))))
  where
  hcls : (v : ℕ → V) → (znot (evalF v φ) ≡ T) ⊎ (znot (evalF v φ) ≡ F)
  hcls v = lift1-classical not (evalF v φ)
... | true | false = ↔t (closesN-iff f e ((SignF , φ) ∷ rest) (step ≤-refl hle) he) (notCongr (↔s (SAT-head-congr {e} {s , neg φ} {SignF , φ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , neg φ) ↔ satN v (SignF , φ)
  hpt v = ↔t (mem-cls-T {s = s} (lift1-classical not (evalF v φ)) hT hF) (↔t (not-T (evalF v φ)) (↔s (vF (evalF v φ))))
... | false | true = ↔t (closesN-iff f e ((SignP , φ) ∷ rest) (step ≤-refl hle) he) (notCongr (↔s (SAT-head-congr {e} {s , neg φ} {SignP , φ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , neg φ) ↔ satN v (SignP , φ)
  hpt v = ↔t (mem-cls-F {s = s} (lift1-classical not (evalF v φ)) hT hF) (↔t (not-F (evalF v φ)) (↔s (vP (evalF v φ))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , neg φ} {rest} (λ v → not-mem-cls {s = s} (lift1-classical not (evalF v φ)) hT hF)) (λ _ → refl)
closesN-iff (suc f) e ((s , conj φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (drop2 φ ψ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , conj φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false = ↔t (closesN-iff f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest) (step (split2 φ ψ (wsize rest)) hle) he) (notCongr (↔s (SAT-head-split2 {e} {s , conj φ ψ} {SignT , φ} {SignT , ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , conj φ ψ) ↔ (satN v (SignT , φ) × satN v (SignT , ψ))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (and-T (evalF v φ) (evalF v ψ)) (andCongr (↔s (vT (evalF v φ))) (↔s (vT (evalF v ψ)))))
... | false | true =
  ↔t (andEqTrue (closesN f e ((SignN , φ) ∷ rest)) (closesN f e ((SignN , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignN , φ) ∷ rest) (step (leftB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignN , ψ) ∷ rest) (step (rightB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or {e} {s , conj φ ψ} {SignN , φ} {SignN , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , conj φ ψ) ↔ (satN v (SignN , φ) ⊎ satN v (SignN , ψ))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (and-F (evalF v φ) (evalF v ψ)) (orCongr (↔s (vN (evalF v φ))) (↔s (vN (evalF v ψ)))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , conj φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closesN-iff (suc f) e ((s , disj φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (drop2 φ ψ (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , disj φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false =
  ↔t (andEqTrue (closesN f e ((SignT , φ) ∷ rest)) (closesN f e ((SignT , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignT , φ) ∷ rest) (step (leftB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignT , ψ) ∷ rest) (step (rightB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or {e} {s , disj φ ψ} {SignT , φ} {SignT , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , disj φ ψ) ↔ (satN v (SignT , φ) ⊎ satN v (SignT , ψ))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (or-T (evalF v φ) (evalF v ψ)) (orCongr (↔s (vT (evalF v φ))) (↔s (vT (evalF v ψ)))))
... | false | true = ↔t (closesN-iff f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) (step (split2 φ ψ (wsize rest)) hle) he) (notCongr (↔s (SAT-head-split2 {e} {s , disj φ ψ} {SignN , φ} {SignN , ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , disj φ ψ) ↔ (satN v (SignN , φ) × satN v (SignN , ψ))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)
             (↔t (or-F (evalF v φ) (evalF v ψ)) (andCongr (↔s (vN (evalF v φ))) (↔s (vN (evalF v ψ)))))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , disj φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _||_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closesN-iff (suc f) e ((s , imp φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (dropBound (imp φ ψ) (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , imp φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false =
  ↔t (andEqTrue (closesN f e ((SignF , φ) ∷ rest)) (closesN f e ((SignT , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignF , φ) ∷ rest) (step (impB1 φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignT , ψ) ∷ rest) (step (impB2 φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or {e} {s , imp φ ψ} {SignF , φ} {SignT , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , imp φ ψ) ↔ (satN v (SignF , φ) ⊎ satN v (SignT , ψ))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)) hT hF) (impT (evalF v φ) (evalF v ψ))
... | false | true = ↔t (closesN-iff f e ((SignP , φ) ∷ (SignN , ψ) ∷ rest) (step (impB3 φ ψ (wsize rest)) hle) he)
                        (notCongr (↔s (SAT-head-split2 {e} {s , imp φ ψ} {SignP , φ} {SignN , ψ} {rest} hpt)))
  where
  hpt : (v : ℕ → V) → satN v (s , imp φ ψ) ↔ (satN v (SignP , φ) × satN v (SignN , ψ))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)) hT hF) (impF (evalF v φ) (evalF v ψ))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , imp φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closesN-iff (suc f) e ((s , xor φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (dropBound (xor φ ψ) (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , xor φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _!=B_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false =
  ↔t (andEqTrue (closesN f e ((SignT , φ) ∷ (SignF , ψ) ∷ rest)) (closesN f e ((SignF , φ) ∷ (SignT , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignT , φ) ∷ (SignF , ψ) ∷ rest) (step (xorB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignF , φ) ∷ (SignT , ψ) ∷ rest) (step (xorB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or2 {e} {s , xor φ ψ} {SignT , φ} {SignF , ψ} {SignF , φ} {SignT , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , xor φ ψ) ↔ ((satN v (SignT , φ) × satN v (SignF , ψ)) ⊎ (satN v (SignF , φ) × satN v (SignT , ψ)))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _!=B_ (evalF v φ) (evalF v ψ)) hT hF) (xorT (evalF v φ) (evalF v ψ))
... | false | true =
  ↔t (andEqTrue (closesN f e ((SignP , φ) ∷ (SignP , ψ) ∷ rest)) (closesN f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignP , φ) ∷ (SignP , ψ) ∷ rest) (step (xorB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignN , φ) ∷ (SignN , ψ) ∷ rest) (step (xorB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or2 {e} {s , xor φ ψ} {SignP , φ} {SignP , ψ} {SignN , φ} {SignN , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , xor φ ψ) ↔ ((satN v (SignP , φ) × satN v (SignP , ψ)) ⊎ (satN v (SignN , φ) × satN v (SignN , ψ)))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _!=B_ (evalF v φ) (evalF v ψ)) hT hF) (xorF (evalF v φ) (evalF v ψ))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , xor φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _!=B_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)
closesN-iff (suc f) e ((s , xnor φ ψ) ∷ rest) hle he with s T in hT | s F in hF
... | true | true = ↔t (closesN-iff f e rest (step (dropBound (xnor φ ψ) (wsize rest)) hle) he)
                       (notCongr (↔s (SAT-head-true {e} {s , xnor φ ψ} {rest} (λ v → mem-cls-both {s = s} (lift2-classical _==B_ (evalF v φ) (evalF v ψ)) hT hF))))
... | true | false =
  ↔t (andEqTrue (closesN f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest)) (closesN f e ((SignF , φ) ∷ (SignF , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignT , φ) ∷ (SignT , ψ) ∷ rest) (step (xnorB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignF , φ) ∷ (SignF , ψ) ∷ rest) (step (xnorB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or2 {e} {s , xnor φ ψ} {SignT , φ} {SignT , ψ} {SignF , φ} {SignF , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , xnor φ ψ) ↔ ((satN v (SignT , φ) × satN v (SignT , ψ)) ⊎ (satN v (SignF , φ) × satN v (SignF , ψ)))
  hpt v = ↔t (mem-cls-T {s = s} (lift2-classical _==B_ (evalF v φ) (evalF v ψ)) hT hF) (xnorT (evalF v φ) (evalF v ψ))
... | false | true =
  ↔t (andEqTrue (closesN f e ((SignP , φ) ∷ (SignN , ψ) ∷ rest)) (closesN f e ((SignN , φ) ∷ (SignP , ψ) ∷ rest)))
    (↔t (andCongr (closesN-iff f e ((SignP , φ) ∷ (SignN , ψ) ∷ rest) (step (xnorB φ ψ (wsize rest)) hle) he)
                  (closesN-iff f e ((SignN , φ) ∷ (SignP , ψ) ∷ rest) (step (xnorB φ ψ (wsize rest)) hle) he))
        (↔t (↔s notOr) (notCongr (↔s (SAT-head-or2 {e} {s , xnor φ ψ} {SignP , φ} {SignN , ψ} {SignN , φ} {SignP , ψ} {rest} hpt)))))
  where
  hpt : (v : ℕ → V) → satN v (s , xnor φ ψ) ↔ ((satN v (SignP , φ) × satN v (SignN , ψ)) ⊎ (satN v (SignN , φ) × satN v (SignP , ψ)))
  hpt v = ↔t (mem-cls-F {s = s} (lift2-classical _==B_ (evalF v φ) (evalF v ψ)) hT hF) (xnorF (evalF v φ) (evalF v ψ))
... | false | false = mk↔ (λ _ → SAT-head-false {e} {s , xnor φ ψ} {rest} (λ v → not-mem-cls {s = s} (lift2-classical _==B_ (evalF v φ) (evalF v ψ)) hT hF)) (λ _ → refl)

------------------------------------------------------------------------
-- The native prover, and engine equivalence

tprovesN : List Fm → Fm → Bool
tprovesN ps c = closesN (suc (wsize (branch ps c))) e0 (branch ps c)

tprovesN-iff : (ps : List Fm) (c : Fm) → (tprovesN ps c ≡ true) ↔ ((v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T)
tprovesN-iff ps c = ↔t (closesN-iff (suc (wsize (branch ps c))) e0 (branch ps c) ≤-refl (λ _ → refl)) (mk↔ fwd bwd)
  where
  fwd : ¬ SAT e0 (branch ps c) → (v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T
  fwd h v hp with decT (evalF v c)
  ... | inl hc = hc
  ... | inr hc = ⊥-elim (h (v , (λ _ → refl) , _↔_.from (satL-bridge c ps) (hp , _↔_.from (vN (evalF v c)) hc)))
  bwd : ((v : ℕ → V) → ((p : Fm) → p ∈ ps → evalF v p ≡ T) → evalF v c ≡ T) → ¬ SAT e0 (branch ps c)
  bwd h (v , _ , hs) = _↔_.to (vN-neq (evalF v c)) (_↔_.to (vN (evalF v c)) (snd (_↔_.to (satL-bridge c ps) hs))) (h v (fst (_↔_.to (satL-bridge c ps) hs)))

-- BOTH ENGINES RETURN IDENTICAL VERDICTS.
engines-agree : (ps : List Fm) (c : Fm) → tprovesN ps c ≡ tproves ps c
engines-agree ps c = boolEqOfIff (tprovesN ps c) (tproves ps c) (↔t (tprovesN-iff ps c) (↔s (tproves-iff ps c)))
