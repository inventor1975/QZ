-- VR.Numbers.IntegersOp — the witnessed ring laws of ℤ_VR. Twin of ../VR/VRCycle/VR/Numbers/IntegersOp.lean
-- (part 1: VR numbers as a commutative semiring, and the ring laws of integer pairs).
-- Every ring law of pairs is closed by the normaliser (VR.Meta.CSRNorm) in one line: the pair operations are
-- mirrored on polynomial expressions (IE), and Agda checks that evaluating the mirror IS the goal.
module VR.Numbers.IntegersOp where

open import Prelude.Base
open import Prelude.Nat
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Meta.CSRNorm

------------------------------------------------------------------------
-- VR numbers: multiplication laws

vmul-zero-left : (b : VRObj) → vmul base b ≡ base
vmul-zero-left base = refl
vmul-zero-left (succ d) = vmul-zero-left d

vmul-succ-left : (a b : VRObj) → vmul (succ a) b ≡ vadd (vmul a b) b
vmul-succ-left a base = refl
vmul-succ-left a (succ d) = cong succ (begin
  vadd (vmul (succ a) d) a      ≡⟨ cong (λ x → vadd x a) (vmul-succ-left a d) ⟩
  vadd (vadd (vmul a d) d) a    ≡⟨ T2-vadd-assoc (vmul a d) d a ⟩
  vadd (vmul a d) (vadd d a)    ≡⟨ cong (vadd (vmul a d)) (T1-vadd-comm d a) ⟩
  vadd (vmul a d) (vadd a d)    ≡⟨ sym (T2-vadd-assoc (vmul a d) a d) ⟩
  vadd (vadd (vmul a d) a) d    ∎)

vmul-comm : (a b : VRObj) → vmul a b ≡ vmul b a
vmul-comm a base = sym (vmul-zero-left a)
vmul-comm a (succ d) = trans (cong (λ x → vadd x a) (vmul-comm a d)) (sym (vmul-succ-left d a))

vmul-assoc : (a b c : VRObj) → vmul (vmul a b) c ≡ vmul a (vmul b c)
vmul-assoc a b base = refl
vmul-assoc a b (succ d) = trans (cong (λ x → vadd x (vmul a b)) (vmul-assoc a b d)) (sym (T3-vmul-distrib a (vmul b d) b))

vmul-one-right : (a : VRObj) → vmul a (succ base) ≡ a
vmul-one-right a = vadd-zero-left a

vmul-one-left : (a : VRObj) → vmul (succ base) a ≡ a
vmul-one-left a = trans (vmul-comm (succ base) a) (vmul-one-right a)

-- VR numbers as a commutative semiring up to ≡ (negation = identity).
vrcsr : CSR VRObj
vrcsr = record
  { r = _≡_ ; r-refl = λ _ → refl ; r-symm = sym ; r-trans = trans
  ; add = vadd ; mul = vmul ; neg = λ x → x ; zer = base ; one = succ base
  ; add-congr = cong₂ vadd ; mul-congr = cong₂ vmul ; neg-congr = λ h → h
  ; add-comm = T1-vadd-comm ; add-assoc = T2-vadd-assoc ; zero-add = vadd-zero-left
  ; mul-comm = vmul-comm ; mul-assoc = vmul-assoc ; one-mul = vmul-one-left ; zero-mul = vmul-zero-left
  ; mul-add = T3-vmul-distrib ; neg-add = λ _ _ → refl ; neg-mul = λ _ _ → refl ; neg-neg = λ _ → refl
  ; neg-zero = refl }

open Norm vrcsr using (eval; eq-of-norm)

------------------------------------------------------------------------
-- Pair operations mirrored on polynomial expressions

IE : Set
IE = PE × PE

iaddE imulE : IE → IE → IE
iaddE (p , q) (s , t) = padd p s , padd q t
imulE (p , q) (s , t) = padd (pmul p s) (pmul q t) , padd (pmul p t) (pmul q s)

inegE : IE → IE
inegE (p , q) = q , p

evalIE : (ℕ → VRObj) → IE → IntExpr
evalIE env (p , q) = mk (eval env p) (eval env q)

-- intEq between mirrored pairs, decided by normal forms.
ring-int : (env : ℕ → VRObj) (X Y : IE) →
           norm (padd (fst X) (snd Y)) ≡ norm (padd (snd X) (fst Y)) → intEq (evalIE env X) (evalIE env Y)
ring-int env (p , q) (s , t) h = eq-of-norm env (padd p t) (padd q s) h

a₀ b₀ c₀ d₀ e₀ f₀ : IE
a₀ = atom 0 , atom 1
b₀ = atom 2 , atom 3
c₀ = atom 4 , atom 5
d₀ = atom 0 , atom 1
e₀ = atom 2 , atom 3
f₀ = atom 4 , atom 5

env6 : VRObj → VRObj → VRObj → VRObj → VRObj → VRObj → ℕ → VRObj
env6 a b c d e f = envOf base (a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ [])

zeroI oneI : IntExpr
zeroI = mk base base
oneI = mk (succ base) base

------------------------------------------------------------------------
-- The ring laws of pairs

iadd-comm : (x y : IntExpr) → intEq (iadd x y) (iadd y x)
iadd-comm (mk a b) (mk c d) = ring-int (env6 a b c d base base) (iaddE a₀ b₀) (iaddE b₀ a₀) refl

iadd-assoc : (x y z : IntExpr) → intEq (iadd (iadd x y) z) (iadd x (iadd y z))
iadd-assoc (mk a b) (mk c d) (mk e f) = ring-int (env6 a b c d e f) (iaddE (iaddE a₀ b₀) c₀) (iaddE a₀ (iaddE b₀ c₀)) refl

iadd-zero : (x : IntExpr) → intEq (iadd x zeroI) x
iadd-zero (mk a b) = ring-int (env6 a b base base base base) (iaddE a₀ (pzero , pzero)) a₀ refl

zero-iadd : (x : IntExpr) → intEq (iadd zeroI x) x
zero-iadd (mk a b) = ring-int (env6 a b base base base base) (iaddE (pzero , pzero) a₀) a₀ refl

iadd-ineg : (x : IntExpr) → intEq (iadd x (ineg x)) zeroI
iadd-ineg (mk a b) = ring-int (env6 a b base base base base) (iaddE a₀ (inegE a₀)) (pzero , pzero) refl

imul-comm : (x y : IntExpr) → intEq (imul x y) (imul y x)
imul-comm (mk a b) (mk c d) = ring-int (env6 a b c d base base) (imulE a₀ b₀) (imulE b₀ a₀) refl

imul-one : (x : IntExpr) → intEq (imul x oneI) x
imul-one (mk a b) = ring-int (env6 a b base base base base) (imulE a₀ (pone , pzero)) a₀ refl

one-imul : (x : IntExpr) → intEq (imul oneI x) x
one-imul (mk a b) = ring-int (env6 a b base base base base) (imulE (pone , pzero) a₀) a₀ refl

imul-assoc : (x y z : IntExpr) → intEq (imul (imul x y) z) (imul x (imul y z))
imul-assoc (mk a b) (mk c d) (mk e f) = ring-int (env6 a b c d e f) (imulE (imulE a₀ b₀) c₀) (imulE a₀ (imulE b₀ c₀)) refl

imul-iadd : (x y z : IntExpr) → intEq (imul x (iadd y z)) (iadd (imul x y) (imul x z))
imul-iadd (mk a b) (mk c d) (mk e f) = ring-int (env6 a b c d e f) (imulE a₀ (iaddE b₀ c₀)) (iaddE (imulE a₀ b₀) (imulE a₀ c₀)) refl

iadd-imul : (x y z : IntExpr) → intEq (imul (iadd x y) z) (iadd (imul x z) (imul y z))
iadd-imul (mk a b) (mk c d) (mk e f) = ring-int (env6 a b c d e f) (imulE (iaddE a₀ b₀) c₀) (iaddE (imulE a₀ c₀) (imulE b₀ c₀)) refl

zero-imul : (x : IntExpr) → intEq (imul zeroI x) zeroI
zero-imul (mk a b) = ring-int (env6 a b base base base base) (imulE (pzero , pzero) a₀) (pzero , pzero) refl

imul-zero : (x : IntExpr) → intEq (imul x zeroI) zeroI
imul-zero (mk a b) = ring-int (env6 a b base base base base) (imulE a₀ (pzero , pzero)) (pzero , pzero) refl

ineg-iadd : (x y : IntExpr) → intEq (ineg (iadd x y)) (iadd (ineg x) (ineg y))
ineg-iadd (mk a b) (mk c d) = ring-int (env6 a b c d base base) (inegE (iaddE a₀ b₀)) (iaddE (inegE a₀) (inegE b₀)) refl

ineg-imul : (x y : IntExpr) → intEq (imul (ineg x) y) (ineg (imul x y))
ineg-imul (mk a b) (mk c d) = ring-int (env6 a b c d base base) (imulE (inegE a₀) b₀) (inegE (imulE a₀ b₀)) refl

-- Signs of products of canonical forms.
imul-pos-pos : (n m : VRObj) → intEq (imul (mk n base) (mk m base)) (mk (vmul n m) base)
imul-pos-pos n m = ring-int (env6 n m base base base base) (imulE (atom 0 , pzero) (atom 1 , pzero)) (pmul (atom 0) (atom 1) , pzero) refl

imul-pos-neg : (n m : VRObj) → intEq (imul (mk n base) (mk base m)) (mk base (vmul n m))
imul-pos-neg n m = ring-int (env6 n m base base base base) (imulE (atom 0 , pzero) (pzero , atom 1)) (pzero , pmul (atom 0) (atom 1)) refl

imul-neg-pos : (n m : VRObj) → intEq (imul (mk base n) (mk m base)) (mk base (vmul n m))
imul-neg-pos n m = ring-int (env6 n m base base base base) (imulE (pzero , atom 0) (atom 1 , pzero)) (pzero , pmul (atom 0) (atom 1)) refl

imul-neg-neg : (n m : VRObj) → intEq (imul (mk base n) (mk base m)) (mk (vmul n m) base)
imul-neg-neg n m = ring-int (env6 n m base base base base) (imulE (pzero , atom 0) (pzero , atom 1)) (pmul (atom 0) (atom 1) , pzero) refl

------------------------------------------------------------------------
-- Part 2: cancellation, no zero divisors, decidability

vadd-swap' : (a b c d : VRObj) → vadd (vadd a b) (vadd c d) ≡ vadd (vadd a c) (vadd b d)
vadd-swap' = vadd-swap

vadd-zero-right : (a : VRObj) → vadd a base ≡ a
vadd-zero-right a = refl

vmul-zero-right : (a : VRObj) → vmul a base ≡ base
vmul-zero-right a = refl

vadd-left-comm : (a b c : VRObj) → vadd a (vadd b c) ≡ vadd b (vadd a c)
vadd-left-comm a b c = trans (sym (T2-vadd-assoc a b c)) (trans (cong (λ x → vadd x c) (T1-vadd-comm a b)) (T2-vadd-assoc b a c))

vmul-left-comm : (a b c : VRObj) → vmul a (vmul b c) ≡ vmul b (vmul a c)
vmul-left-comm a b c = trans (sym (vmul-assoc a b c)) (trans (cong (λ x → vmul x c) (vmul-comm a b)) (vmul-assoc b a c))

vadd-right-cancel : (a b c : VRObj) → vadd a c ≡ vadd b c → a ≡ b
vadd-right-cancel = vadd-cancel

intEq-zero-iff : (a b : VRObj) → intEq (mk a b) zeroI ↔ (a ≡ b)
intEq-zero-iff a b = mk↔ (λ h → h) (λ h → h)

vadd-eq-base : {a b : VRObj} → vadd a b ≡ base → b ≡ base
vadd-eq-base {a} {base} _ = refl
vadd-eq-base {a} {succ b} ()

vmul-eq-base : {a b : VRObj} → vmul a b ≡ base → (a ≡ base) ⊎ (b ≡ base)
vmul-eq-base {a} {base} _ = inr refl
vmul-eq-base {a} {succ b} h = inl (vadd-eq-base {vmul a b} {a} h)

-- Cancellation on VR numbers, directly by induction (Lean went through ℕ and a core lemma).
vmul-right-cancel : {a b c : VRObj} → ¬ (c ≡ base) → vmul a c ≡ vmul b c → a ≡ b
vmul-right-cancel {base} {base} hc h = refl
vmul-right-cancel {base} {succ b} {c} hc h =
  ⊥-elim (hc (vadd-eq-base {vmul b c} {c} (sym (trans (sym (vmul-zero-left c)) (trans h (vmul-succ-left b c))))))
vmul-right-cancel {succ a} {base} {c} hc h =
  ⊥-elim (hc (vadd-eq-base {vmul a c} {c} (trans (sym (vmul-succ-left a c)) (trans h (vmul-zero-left c)))))
vmul-right-cancel {succ a} {succ b} {c} hc h =
  cong succ (vmul-right-cancel hc (vadd-cancel (vmul a c) (vmul b c) c
    (trans (sym (vmul-succ-left a c)) (trans h (vmul-succ-left b c)))))

intEq-pos-pos : (n m : VRObj) → intEq (mk n base) (mk m base) ↔ (n ≡ m)
intEq-pos-pos n m = mk↔ (λ h → trans h (vadd-zero-left m)) (λ h → trans h (sym (vadd-zero-left m)))

intEq-neg-neg : (n m : VRObj) → intEq (mk base n) (mk base m) ↔ (m ≡ n)
intEq-neg-neg n m = mk↔ (λ h → trans (sym (vadd-zero-left m)) h) (λ h → trans (vadd-zero-left m) h)

intEq-pos-neg : (n m : VRObj) → intEq (mk n base) (mk base m) ↔ ((n ≡ base) × (m ≡ base))
intEq-pos-neg n m = mk↔ fwd bwd
  where
  fwd : vadd n m ≡ base → (n ≡ base) × (m ≡ base)
  fwd h with vadd-eq-base {n} {m} h
  ... | refl = h , refl
  bwd : (n ≡ base) × (m ≡ base) → vadd n m ≡ base
  bwd (refl , refl) = refl

intEq-congr-left : {e e' f : IntExpr} → intEq e e' → intEq e f ↔ intEq e' f
intEq-congr-left {e} {e'} {f} h = mk↔ (intEq-trans e' e f (intEq-symm e e' h)) (intEq-trans e e' f h)

intEq-congr-right : {e f f' : IntExpr} → intEq f f' → intEq e f ↔ intEq e f'
intEq-congr-right {e} {f} {f'} h = mk↔ (λ h' → intEq-trans e f f' h' h) (λ h' → intEq-trans e f' f h' (intEq-symm f f' h))

ne-base-of-canon-pos : {g : IntExpr} {k : VRObj} → ¬ intEq g zeroI → intEq g (mk k base) → ¬ (k ≡ base)
ne-base-of-canon-pos {g} hg hk refl = hg (intEq-trans g (mk base base) zeroI hk refl)

ne-base-of-canon-neg : {g : IntExpr} {k : VRObj} → ¬ intEq g zeroI → intEq g (mk base k) → ¬ (k ≡ base)
ne-base-of-canon-neg {g} hg hk refl = hg (intEq-trans g (mk base base) zeroI hk refl)

-- Move a product to canonical factors, and a relation to equivalent sides (explicit: intEq is not invertible).
via : (L L' R R' : IntExpr) → intEq L L' → intEq R R' → intEq L R → intEq L' R'
via L L' R R' sL sR h = intEq-trans L' L R' (intEq-symm L L' sL) (intEq-trans L R R' h sR)

-- Non-zero times non-zero is non-zero.
imul-ne-zero : {e f : IntExpr} → ¬ intEq e zeroI → ¬ intEq f zeroI → ¬ intEq (imul e f) zeroI
imul-ne-zero {e} {f} he hf h0 with canonical-form e | canonical-form f
... | inl (n , hn) | inl (m , hm)
  with vmul-eq-base {n} {m} (via (imul e f) (mk (vmul n m) base) zeroI zeroI
         (intEq-trans (imul e f) (imul (mk n base) (mk m base)) (mk (vmul n m) base) (imul-respects e _ f _ hn hm) (imul-pos-pos n m))
         (intEq-refl zeroI) h0)
...   | inl z = ne-base-of-canon-pos he hn z
...   | inr z = ne-base-of-canon-pos hf hm z
imul-ne-zero {e} {f} he hf h0 | inl (n , hn) | inr (m , hm)
  with vmul-eq-base {n} {m} (sym (via (imul e f) (mk base (vmul n m)) zeroI zeroI
         (intEq-trans (imul e f) (imul (mk n base) (mk base m)) (mk base (vmul n m)) (imul-respects e _ f _ hn hm) (imul-pos-neg n m))
         (intEq-refl zeroI) h0))
...   | inl z = ne-base-of-canon-pos he hn z
...   | inr z = ne-base-of-canon-neg hf hm z
imul-ne-zero {e} {f} he hf h0 | inr (n , hn) | inl (m , hm)
  with vmul-eq-base {n} {m} (sym (via (imul e f) (mk base (vmul n m)) zeroI zeroI
         (intEq-trans (imul e f) (imul (mk base n) (mk m base)) (mk base (vmul n m)) (imul-respects e _ f _ hn hm) (imul-neg-pos n m))
         (intEq-refl zeroI) h0))
...   | inl z = ne-base-of-canon-neg he hn z
...   | inr z = ne-base-of-canon-pos hf hm z
imul-ne-zero {e} {f} he hf h0 | inr (n , hn) | inr (m , hm)
  with vmul-eq-base {n} {m} (via (imul e f) (mk (vmul n m) base) zeroI zeroI
         (intEq-trans (imul e f) (imul (mk base n) (mk base m)) (mk (vmul n m) base) (imul-respects e _ f _ hn hm) (imul-neg-neg n m))
         (intEq-refl zeroI) h0)
...   | inl z = ne-base-of-canon-neg he hn z
...   | inr z = ne-base-of-canon-neg hf hm z

canon-pp : {n m k : VRObj} → ¬ (k ≡ base) → intEq (mk (vmul n k) base) (mk (vmul m k) base) → n ≡ m
canon-pp {n} {m} {k} hk h = vmul-right-cancel hk (to (intEq-pos-pos (vmul n k) (vmul m k)) h)

canon-nn : {n m k : VRObj} → ¬ (k ≡ base) → intEq (mk base (vmul n k)) (mk base (vmul m k)) → n ≡ m
canon-nn {n} {m} {k} hk h = sym (vmul-right-cancel hk (to (intEq-neg-neg (vmul n k) (vmul m k)) h))

canon-pn : {n m k : VRObj} → ¬ (k ≡ base) → intEq (mk (vmul n k) base) (mk base (vmul m k)) → (n ≡ base) × (m ≡ base)
canon-pn {n} {m} {k} hk h with to (intEq-pos-neg (vmul n k) (vmul m k)) h
... | h1 , h2 = res (vmul-eq-base h1) , res (vmul-eq-base h2)
  where
  res : {x : VRObj} → (x ≡ base) ⊎ (k ≡ base) → x ≡ base
  res (inl e) = e
  res (inr e) = ⊥-elim (hk e)

joinP : {e f : IntExpr} {n m : VRObj} → n ≡ m → intEq e (mk n base) → intEq f (mk m base) → intEq e f
joinP {e} {f} {n} refl hn hm = intEq-trans e (mk n base) f hn (intEq-symm f (mk n base) hm)

joinN : {e f : IntExpr} {n m : VRObj} → n ≡ m → intEq e (mk base n) → intEq f (mk base m) → intEq e f
joinN {e} {f} {n} refl hn hm = intEq-trans e (mk base n) f hn (intEq-symm f (mk base n) hm)

joinZ : {e f : IntExpr} {n m : VRObj} → (n ≡ base) × (m ≡ base) → intEq e (mk n base) → intEq f (mk base m) → intEq e f
joinZ {e} {f} (refl , refl) hn hm = intEq-trans e (mk base base) f hn (intEq-symm f (mk base base) hm)

swapZ : {a b : VRObj} → (a ≡ base) × (b ≡ base) → (b ≡ base) × (a ≡ base)
swapZ (x , y) = y , x

-- e·g ≈ f·g read on canonical factors: X·K ≈ Y·K, then each side by its sign lemma.
canon : (e f g E F G X Y : IntExpr) → intEq (imul e g) (imul f g) → intEq e E → intEq f F → intEq g G →
        intEq (imul E G) X → intEq (imul F G) Y → intEq X Y
canon e f g E F G X Y h hn hm hk sx sy =
  via (imul e g) X (imul f g) Y
    (intEq-trans (imul e g) (imul E G) X (imul-respects e E g G hn hk) sx)
    (intEq-trans (imul f g) (imul F G) Y (imul-respects f F g G hm hk) sy) h

-- Cancellation up to intEq: e·g ≈ f·g and g ≉ 0 give e ≈ f.
imul-cancel-right : {e f g : IntExpr} → ¬ intEq g zeroI → intEq (imul e g) (imul f g) → intEq e f
imul-cancel-right {e} {f} {g} hg h with canonical-form e | canonical-form f | canonical-form g
... | inl (n , hn) | inl (m , hm) | inl (k , hk) =
  joinP (canon-pp (ne-base-of-canon-pos hg hk)
    (canon e f g _ _ _ (mk (vmul n k) base) (mk (vmul m k) base) h hn hm hk (imul-pos-pos n k) (imul-pos-pos m k))) hn hm
... | inl (n , hn) | inl (m , hm) | inr (k , hk) =
  joinP (canon-nn (ne-base-of-canon-neg hg hk)
    (canon e f g _ _ _ (mk base (vmul n k)) (mk base (vmul m k)) h hn hm hk (imul-pos-neg n k) (imul-pos-neg m k))) hn hm
... | inl (n , hn) | inr (m , hm) | inl (k , hk) =
  joinZ (canon-pn (ne-base-of-canon-pos hg hk)
    (canon e f g _ _ _ (mk (vmul n k) base) (mk base (vmul m k)) h hn hm hk (imul-pos-pos n k) (imul-neg-pos m k))) hn hm
... | inl (n , hn) | inr (m , hm) | inr (k , hk) =
  joinZ (swapZ (canon-pn (ne-base-of-canon-neg hg hk) (intEq-symm (mk base (vmul n k)) (mk (vmul m k) base)
    (canon e f g _ _ _ (mk base (vmul n k)) (mk (vmul m k) base) h hn hm hk (imul-pos-neg n k) (imul-neg-neg m k))))) hn hm
... | inr (n , hn) | inl (m , hm) | inl (k , hk) =
  intEq-symm f e (joinZ (canon-pn (ne-base-of-canon-pos hg hk) (intEq-symm (mk base (vmul n k)) (mk (vmul m k) base)
    (canon e f g _ _ _ (mk base (vmul n k)) (mk (vmul m k) base) h hn hm hk (imul-neg-pos n k) (imul-pos-pos m k)))) hm hn)
... | inr (n , hn) | inl (m , hm) | inr (k , hk) =
  intEq-symm f e (joinZ (swapZ (canon-pn (ne-base-of-canon-neg hg hk)
    (canon e f g _ _ _ (mk (vmul n k) base) (mk base (vmul m k)) h hn hm hk (imul-neg-neg n k) (imul-pos-neg m k)))) hm hn)
... | inr (n , hn) | inr (m , hm) | inl (k , hk) =
  joinN (canon-nn (ne-base-of-canon-pos hg hk)
    (canon e f g _ _ _ (mk base (vmul n k)) (mk base (vmul m k)) h hn hm hk (imul-neg-pos n k) (imul-neg-pos m k))) hn hm
... | inr (n , hn) | inr (m , hm) | inr (k , hk) =
  joinN (canon-pp (ne-base-of-canon-neg hg hk)
    (canon e f g _ _ _ (mk (vmul n k) base) (mk (vmul m k) base) h hn hm hk (imul-neg-neg n k) (imul-neg-neg m k))) hn hm

-- Decidable equality of VR numbers, by structural recursion.
_≟V_ : (a b : VRObj) → Dec (a ≡ b)
base ≟V base = yes refl
base ≟V succ b = no (λ ())
succ a ≟V base = no (λ ())
succ a ≟V succ b with a ≟V b
... | yes refl = yes refl
... | no ne = no (λ e → ne (P4-succ-inj a b e))

intEq-dec : (e f : IntExpr) → Dec (intEq e f)
intEq-dec (mk a b) (mk c d) = vadd a d ≟V vadd b c

imul-eq-zero : {e f : IntExpr} → intEq (imul e f) zeroI → intEq e zeroI ⊎ intEq f zeroI
imul-eq-zero {e} {f} h with intEq-dec e zeroI | intEq-dec f zeroI
... | yes he | _ = inl he
... | no he | yes hf = inr hf
... | no he | no hf = ⊥-elim (imul-ne-zero he hf h)

one-ne-zero-I : ¬ intEq oneI zeroI
one-ne-zero-I ()

-- Integer pairs as a commutative ring up to intEq.
intcsr : CSR IntExpr
intcsr = record
  { r = intEq ; r-refl = intEq-refl ; r-symm = λ {a} {b} h → intEq-symm a b h ; r-trans = λ {a} {b} {c} → intEq-trans a b c
  ; add = iadd ; mul = imul ; neg = ineg ; zer = zeroI ; one = oneI
  ; add-congr = λ {a} {a'} {b} {b'} → iadd-respects a a' b b' ; mul-congr = λ {a} {a'} {b} {b'} → imul-respects a a' b b'
  ; neg-congr = λ {a} {a'} → ineg-respects a a'
  ; add-comm = iadd-comm ; add-assoc = iadd-assoc ; zero-add = zero-iadd
  ; mul-comm = imul-comm ; mul-assoc = imul-assoc ; one-mul = one-imul ; zero-mul = zero-imul
  ; mul-add = imul-iadd ; neg-add = ineg-iadd ; neg-mul = ineg-imul
  ; neg-neg = λ { (mk a b) → intEq-refl (mk a b) } ; neg-zero = intEq-refl zeroI }
