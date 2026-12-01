-- ZTL.ZReach — the reachable values of a claim, computed down the tree (an `enum` node ranges over the values of one
-- atom), sound for every formula: every refinement's value is reached; an unreached value is excluded; a single
-- reachable value is forced.
-- Twin of ../ZTL/lean/ZReach.lean (Logik2, 2026-11-28). if v n = Z is ==V; if m = n is eqb. Explicit parentheses in img2.
module ZTL.ZReach where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true)

anyV : (V → Bool) → Bool
anyV p = p T || (p F || p Z)

or-l : (a b : Bool) → a ≡ true → (a || b) ≡ true
or-l true b _ = refl
or-l false b ()

or-r : (a b : Bool) → b ≡ true → (a || b) ≡ true
or-r true b _ = refl
or-r false b h = h

anyV-of : (p : V → Bool) (x : V) → p x ≡ true → anyV p ≡ true
anyV-of p T hx = or-l _ _ hx
anyV-of p F hx = or-r (p T) _ (or-l _ _ hx)
anyV-of p Z hx = or-r (p T) _ (or-r (p F) _ hx)

beq-refl : (x : V) → (x ==V x) ≡ true
beq-refl = ==V-refl

data EFm : Set where
  atom : ℕ → EFm
  top bot : EFm
  neg : EFm → EFm
  conj disj imp xor xnor : EFm → EFm → EFm
  enum : ℕ → EFm → EFm

erase : EFm → Fm
erase (atom n) = Fm.atom n
erase top = Fm.top
erase bot = Fm.bot
erase (neg a) = Fm.neg (erase a)
erase (conj a b) = Fm.conj (erase a) (erase b)
erase (disj a b) = Fm.disj (erase a) (erase b)
erase (imp a b) = Fm.imp (erase a) (erase b)
erase (xor a b) = Fm.xor (erase a) (erase b)
erase (xnor a b) = Fm.xnor (erase a) (erase b)
erase (enum _ a) = erase a

lift : Fm → EFm
lift (Fm.atom n) = atom n
lift Fm.top = top
lift Fm.bot = bot
lift (Fm.neg a) = neg (lift a)
lift (Fm.conj a b) = conj (lift a) (lift b)
lift (Fm.disj a b) = disj (lift a) (lift b)
lift (Fm.imp a b) = imp (lift a) (lift b)
lift (Fm.xor a b) = xor (lift a) (lift b)
lift (Fm.xnor a b) = xnor (lift a) (lift b)

erase-lift : (φ : Fm) → erase (lift φ) ≡ φ
erase-lift (Fm.atom n) = refl
erase-lift Fm.top = refl
erase-lift Fm.bot = refl
erase-lift (Fm.neg a) = cong Fm.neg (erase-lift a)
erase-lift (Fm.conj a b) = cong₂ Fm.conj (erase-lift a) (erase-lift b)
erase-lift (Fm.disj a b) = cong₂ Fm.disj (erase-lift a) (erase-lift b)
erase-lift (Fm.imp a b) = cong₂ Fm.imp (erase-lift a) (erase-lift b)
erase-lift (Fm.xor a b) = cong₂ Fm.xor (erase-lift a) (erase-lift b)
erase-lift (Fm.xnor a b) = cong₂ Fm.xnor (erase-lift a) (erase-lift b)

upd : (ℕ → V) → ℕ → V → ℕ → V
upd v n x m = if eqb m n then x else v m

inLeaf : Bool → V → Bool
inLeaf _ T = true
inLeaf _ F = true
inLeaf true Z = false
inLeaf false Z = true

anyL : Bool → (V → Bool) → Bool
anyL cmp p = if cmp then (p T || p F) else (p T || (p F || p Z))

img1 : (V → V) → (V → Bool) → V → Bool
img1 f ra r = anyV (λ x → ra x && (f x ==V r))

img2 : (V → V → V) → (V → Bool) → (V → Bool) → V → Bool
img2 f ra rb r = anyV (λ x → anyV (λ y → ra x && (rb y && (f x y ==V r))))

reach : Bool → (ℕ → V) → EFm → V → Bool
reach cmp v (atom n) r = if v n ==V Z then inLeaf cmp r else (v n ==V r)
reach cmp v top r = r ==V T
reach cmp v bot r = r ==V F
reach cmp v (neg a) r = img1 znot (reach cmp v a) r
reach cmp v (conj a b) r = img2 zand (reach cmp v a) (reach cmp v b) r
reach cmp v (disj a b) r = img2 zor (reach cmp v a) (reach cmp v b) r
reach cmp v (imp a b) r = img2 zimp (reach cmp v a) (reach cmp v b) r
reach cmp v (xor a b) r = img2 zxor (reach cmp v a) (reach cmp v b) r
reach cmp v (xnor a b) r = img2 zxnor (reach cmp v a) (reach cmp v b) r
reach cmp v (enum n a) r = anyL cmp (λ x → reach cmp (upd v n x) a r)

Ref : (ℕ → V) → (ℕ → V) → Set
Ref v w = (n : ℕ) → ¬ (v n ≡ Z) → w n ≡ v n

Fills : Bool → (ℕ → V) → Set
Fills cmp w = cmp ≡ true → (n : ℕ) → ¬ (w n ≡ Z)

leaf-mem : (cmp : Bool) (w : ℕ → V) → Fills cmp w → (n : ℕ) → inLeaf cmp (w n) ≡ true
leaf-mem false w hf n = go (w n)
  where
  go : (x : V) → inLeaf false x ≡ true
  go T = refl
  go F = refl
  go Z = refl
leaf-mem true w hf n = go (w n) (hf refl n)
  where
  go : (x : V) → ¬ (x ≡ Z) → inLeaf true x ≡ true
  go T _ = refl
  go F _ = refl
  go Z h = ⊥-elim (h refl)

anyL-of : (cmp : Bool) (p : V → Bool) (x : V) → inLeaf cmp x ≡ true → p x ≡ true → anyL cmp p ≡ true
anyL-of true p T hl hx = or-l _ _ hx
anyL-of true p F hl hx = or-r (p T) _ hx
anyL-of true p Z () hx
anyL-of false p T hl hx = or-l _ _ hx
anyL-of false p F hl hx = or-r (p T) _ (or-l _ _ hx)
anyL-of false p Z hl hx = or-r (p T) _ (or-r (p F) _ hx)

img1-of : (f : V → V) (ra : V → Bool) (x : V) → ra x ≡ true → img1 f ra (f x) ≡ true
img1-of f ra x hx = anyV-of (λ x' → ra x' && (f x' ==V f x)) x (trans (cong (λ q → q && (f x ==V f x)) hx) (beq-refl (f x)))

img2-of : (f : V → V → V) (ra rb : V → Bool) (x y : V) → ra x ≡ true → rb y ≡ true → img2 f ra rb (f x y) ≡ true
img2-of f ra rb x y hx hy = anyV-of (λ x' → anyV (λ y' → ra x' && (rb y' && (f x' y' ==V f x y)))) x (anyV-of (λ y' → ra x && (rb y' && (f x y' ==V f x y))) y
  (trans (cong₂ (λ p q → p && (q && (f x y ==V f x y))) hx hy) (beq-refl (f x y))))

TZ : ¬ (T ≡ Z)
TZ ()
FZ : ¬ (F ≡ Z)
FZ ()

reach-sound : (cmp : Bool) (φ : EFm) (v w : ℕ → V) → Ref v w → Fills cmp w → reach cmp v φ (evalF w (erase φ)) ≡ true
reach-sound cmp (atom n) v w hr hf with v n in e
... | Z = leaf-mem cmp w hf n
... | T = cong (λ q → T ==V q) (trans (hr n (λ h → TZ (trans (sym e) h))) e)
... | F = cong (λ q → F ==V q) (trans (hr n (λ h → FZ (trans (sym e) h))) e)
reach-sound cmp top v w hr hf = refl
reach-sound cmp bot v w hr hf = refl
reach-sound cmp (neg a) v w hr hf = img1-of znot (reach cmp v a) (evalF w (erase a)) (reach-sound cmp a v w hr hf)
reach-sound cmp (conj a b) v w hr hf = img2-of zand (reach cmp v a) (reach cmp v b) (evalF w (erase a)) (evalF w (erase b)) (reach-sound cmp a v w hr hf) (reach-sound cmp b v w hr hf)
reach-sound cmp (disj a b) v w hr hf = img2-of zor (reach cmp v a) (reach cmp v b) (evalF w (erase a)) (evalF w (erase b)) (reach-sound cmp a v w hr hf) (reach-sound cmp b v w hr hf)
reach-sound cmp (imp a b) v w hr hf = img2-of zimp (reach cmp v a) (reach cmp v b) (evalF w (erase a)) (evalF w (erase b)) (reach-sound cmp a v w hr hf) (reach-sound cmp b v w hr hf)
reach-sound cmp (xor a b) v w hr hf = img2-of zxor (reach cmp v a) (reach cmp v b) (evalF w (erase a)) (evalF w (erase b)) (reach-sound cmp a v w hr hf) (reach-sound cmp b v w hr hf)
reach-sound cmp (xnor a b) v w hr hf = img2-of zxnor (reach cmp v a) (reach cmp v b) (evalF w (erase a)) (evalF w (erase b)) (reach-sound cmp a v w hr hf) (reach-sound cmp b v w hr hf)
reach-sound cmp (enum n a) v w hr hf =
  anyL-of cmp (λ x → reach cmp (upd v n x) a (evalF w (erase a))) (w n) (leaf-mem cmp w hf n) (reach-sound cmp a (upd v n (w n)) w ref' hf)
  where
  tr : {b c : Bool} (P : Bool → Set) → b ≡ c → P b → P c
  tr P refl p = p
  go : (m : ℕ) → ¬ (upd v n (w n) m ≡ Z) → (b : Bool) → eqb m n ≡ b → w m ≡ (if b then w n else v m)
  go m hm true e = cong w (eqb-true m n e)
  go m hm false e = hr m (tr (λ b → ¬ ((if b then w n else v m) ≡ Z)) e hm)
  ref' : Ref (upd v n (w n)) w
  ref' m hm = go m hm (eqb m n) refl

not-reached : (cmp : Bool) (φ : EFm) (v : ℕ → V) (r : V) → reach cmp v φ r ≡ false →
              (w : ℕ → V) → Ref v w → Fills cmp w → ¬ (evalF w (erase φ) ≡ r)
not-reached cmp φ v r hno w hr hf he = true≢false (trans (sym (reach-sound cmp φ v w hr hf)) (trans (cong (reach cmp v φ) he) hno))

only-value : (cmp : Bool) (φ : EFm) (v : ℕ → V) (u : V) → ((r : V) → reach cmp v φ r ≡ true → r ≡ u) →
             (w : ℕ → V) → Ref v w → Fills cmp w → evalF w (erase φ) ≡ u
only-value cmp φ v u honly w hr hf = honly _ (reach-sound cmp φ v w hr hf)
