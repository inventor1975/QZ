-- ZTL.Receipt — the receipt is complete: what it omits could not have mattered. ztljudge answers with a value AND a label
-- (which dirty atoms still hold the answer up). PROVED, for every formula, valuation and never-verified atom: if the label
-- leaves that atom out, changing it changes nothing — for the forced outcome (receipt-complete) AND for the greedy
-- register that issues verdicts (receipt-complete-greedy; the Lean file records that this was predicted FALSE and
-- refuted by the census, and why: greedy-agrees-when-decided). The hypothesis v a = Z is load-bearing (a verified atom
-- can be load-bearing and is deliberately not tracked). NOT proved: exactness — the label also names innocent atoms.
-- Twin of ../ZTL/lean/Receipt.lean. The Lean proof splits 9 phase cells per connective by tactic; here each binary step is
-- one Boolean check over the cells (module Cells), proved sound once and applied to all five connectives.
module ZTL.Receipt where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; setA)
open import ZTL.ZGround using (Ph; t; f; n; phEq; vbeq)
open import ZTL.ZForced using (phAtom; phNot; phAnd; phOr; phImp; phXor; phXnor; foC; phVal)

------------------------------------------------------------------------
-- The label, exactly as the judge computes it

conjL disjL impL xorL : Ph → Ph → Bool → Bool → Bool
conjL t t _ _ = false
conjL t f _ lb = lb
conjL t n la lb = la || lb
conjL f t la _ = la
conjL f f la _ = la
conjL f n la _ = la
conjL n t la lb = la || lb
conjL n f _ lb = lb
conjL n n la lb = la || lb
disjL t t la _ = la
disjL t f la _ = la
disjL t n la _ = la
disjL f t _ lb = lb
disjL f f _ _ = false
disjL f n la lb = la || lb
disjL n t _ lb = lb
disjL n f la lb = la || lb
disjL n n la lb = la || lb
impL t t _ lb = lb
impL t f _ _ = false
impL t n la lb = la || lb
impL f t la _ = la
impL f f la _ = la
impL f n la _ = la
impL n t _ lb = lb
impL n f la lb = la || lb
impL n n la lb = la || lb
xorL t t _ _ = false
xorL t f _ _ = false
xorL f t _ _ = false
xorL f f _ _ = false
xorL t n la lb = la || lb
xorL f n la lb = la || lb
xorL n t la lb = la || lb
xorL n f la lb = la || lb
xorL n n la lb = la || lb

atomL : V → ℕ → ℕ → Bool
atomL T _ _ = false
atomL F _ _ = false
atomL Z k m = eqb k m

-- The judge's label, over the whole language.
labF : (ℕ → V) → Fm → ℕ → Bool
labF v (atom k) m = atomL (v k) k m
labF v top _ = false
labF v bot _ = false
labF v (neg φ) m = labF v φ m
labF v (conj φ ψ) m = conjL (foC v φ) (foC v ψ) (labF v φ m) (labF v ψ m)
labF v (disj φ ψ) m = disjL (foC v φ) (foC v ψ) (labF v φ m) (labF v ψ m)
labF v (imp φ ψ) m = impL (foC v φ) (foC v ψ) (labF v φ m) (labF v ψ m)
labF v (xor φ ψ) m = xorL (foC v φ) (foC v ψ) (labF v φ m) (labF v ψ m)
labF v (xnor φ ψ) m = xorL (foC v φ) (foC v ψ) (labF v φ m) (labF v ψ m)

decidedB : Ph → Bool
decidedB t = true
decidedB f = true
decidedB n = false

------------------------------------------------------------------------
-- Boolean plumbing for the cell checks

allPh : (Ph → Bool) → Bool
allPh q = q t && q f && q n

allPh-sound : (q : Ph → Bool) → allPh q ≡ true → (p : Ph) → q p ≡ true
allPh-sound q h t = &&-l (q t) _ h
allPh-sound q h f = &&-l (q f) _ (&&-r (q t) _ h)
allPh-sound q h n = &&-r (q f) _ (&&-r (q t) _ h)

allBo : (Bool → Bool) → Bool
allBo q = q true && q false

allBo-sound : (q : Bool → Bool) → allBo q ≡ true → (b : Bool) → q b ≡ true
allBo-sound q h true = &&-l (q true) _ h
allBo-sound q h false = &&-r (q true) _ h

imB : Bool → Bool → Bool
imB a b = not a || b

and-in : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
and-in refl refl = refl

mp : (a b : Bool) → (not a || b) ≡ true → a ≡ true → b ≡ true
mp true b h _ = h
mp false b _ ()

-- Hypotheses, as Booleans.
hypEq : (la : Bool) (s p : Ph) → (la ≡ false → s ≡ p) → (la || phEq s p) ≡ true
hypEq true s p _ = refl
hypEq false s p h = from (vbeq s p) (h refl)

hypV : (la : Bool) (x' x : V) → (la ≡ false → x' ≡ x) → (la || (x' ==V x)) ≡ true
hypV true x' x _ = refl
hypV false x' x h = trans (cong (λ y → x' ==V y) (sym (h refl))) (==V-refl x')

hypDec : (d la : Bool) → (d ≡ true → la ≡ false) → imB d (not la) ≡ true
hypDec false la _ = refl
hypDec true la h rewrite h refl = refl

hypVal : (d : Bool) (x y : V) → (d ≡ true → x ≡ y) → imB d (x ==V y) ≡ true
hypVal false x y _ = refl
hypVal true x y h = trans (cong (λ z → x ==V z) (sym (h refl))) (==V-refl x)

notF : (b : Bool) → b ≡ false → not b ≡ true
notF .false refl = refl

-- The four cell checks for one binary connective: phase table P, label rule L, greedy table G.
module Cells (P : Ph → Ph → Ph) (L : Ph → Ph → Bool → Bool → Bool) (G : V → V → V) where

  -- A decided result has an empty label.
  E : Ph → Ph → Bool → Bool → Bool
  E p q la lb = imB (decidedB (P p q) && imB (decidedB p) (not la) && imB (decidedB q) (not lb)) (not (L p q la lb))
  E3 : Ph → Ph → Bool → Bool
  E3 p q la = allBo (E p q la)
  E2 : Ph → Ph → Bool
  E2 p q = allBo (E3 p q)
  E1 : Ph → Bool
  E1 p = allPh (E2 p)

  -- A dropped label leaves the phase where it was.
  R : Ph → Ph → Bool → Bool → Ph → Ph → Bool
  R p q la lb s s' = imB (not (L p q la lb) && (la || phEq s p) && (lb || phEq s' q) && imB (decidedB p) (not la) && imB (decidedB q) (not lb))
                         (phEq (P s s') (P p q))
  R5 : Ph → Ph → Bool → Bool → Ph → Bool
  R5 p q la lb s = allPh (R p q la lb s)
  R4 : Ph → Ph → Bool → Bool → Bool
  R4 p q la lb = allPh (R5 p q la lb)
  R3 : Ph → Ph → Bool → Bool
  R3 p q la = allBo (R4 p q la)
  R2 : Ph → Ph → Bool
  R2 p q = allBo (R3 p q)
  R1 : Ph → Bool
  R1 p = allPh (R2 p)

  -- The greedy verdict agrees with a decided forced outcome.
  A : Ph → Ph → V → V → Bool
  A p q x y = imB (imB (decidedB p) (x ==V phVal p) && imB (decidedB q) (y ==V phVal q) && decidedB (P p q)) (G x y ==V phVal (P p q))
  A3 : Ph → Ph → V → Bool
  A3 p q x = allV (A p q x)
  A2 : Ph → Ph → Bool
  A2 p q = allV (A3 p q)
  A1 : Ph → Bool
  A1 p = allPh (A2 p)

  -- A dropped label leaves the greedy verdict where it was.
  RG : Ph → Ph → Bool → Bool → V → V → V → V → Bool
  RG p q la lb x x' y y' = imB (not (L p q la lb) && (la || (x' ==V x)) && (lb || (y' ==V y)) && imB (decidedB p) (not la) && imB (decidedB q) (not lb)
                                 && imB (decidedB p) (x ==V phVal p) && imB (decidedB q) (y ==V phVal q)) (G x' y' ==V G x y)
  RG7 : Ph → Ph → Bool → Bool → V → V → V → Bool
  RG7 p q la lb x x' y = allV (RG p q la lb x x' y)
  RG6 : Ph → Ph → Bool → Bool → V → V → Bool
  RG6 p q la lb x x' = allV (RG7 p q la lb x x')
  RG5 : Ph → Ph → Bool → Bool → V → Bool
  RG5 p q la lb x = allV (RG6 p q la lb x)
  RG4 : Ph → Ph → Bool → Bool → Bool
  RG4 p q la lb = allV (RG5 p q la lb)
  RG3 : Ph → Ph → Bool → Bool
  RG3 p q la = allBo (RG4 p q la)
  RG2 : Ph → Ph → Bool
  RG2 p q = allBo (RG3 p q)
  RG1 : Ph → Bool
  RG1 p = allPh (RG2 p)

  -- The steps, given that the checks pass.
  e-step : allPh E1 ≡ true → (p q : Ph) (la lb : Bool) → decidedB (P p q) ≡ true → (decidedB p ≡ true → la ≡ false) →
    (decidedB q ≡ true → lb ≡ false) → L p q la lb ≡ false
  e-step ok p q la lb hd hp hq = not-true (mp _ _ (allBo-sound (E p q la) (allBo-sound (E3 p q) (allPh-sound (E2 p) (allPh-sound E1 ok p) q) la) lb)
    (and-in hd (and-in (hypDec _ la hp) (hypDec _ lb hq))))
    where
    not-true : {b : Bool} → not b ≡ true → b ≡ false
    not-true {false} _ = refl
    not-true {true} ()

  r-step : allPh R1 ≡ true → (p q : Ph) (la lb : Bool) (s s' : Ph) → L p q la lb ≡ false → (la ≡ false → s ≡ p) → (lb ≡ false → s' ≡ q) →
    (decidedB p ≡ true → la ≡ false) → (decidedB q ≡ true → lb ≡ false) → P s s' ≡ P p q
  r-step ok p q la lb s s' hL hs hs' hp hq = to (vbeq _ _) (mp _ _
    (allPh-sound (R p q la lb s) (allPh-sound (R5 p q la lb) (allBo-sound (R4 p q la) (allBo-sound (R3 p q) (allPh-sound (R2 p) (allPh-sound R1 ok p) q) la) lb) s) s')
    (and-in (notF _ hL) (and-in (hypEq la s p hs) (and-in (hypEq lb s' q hs') (and-in (hypDec _ la hp) (hypDec _ lb hq))))))

  a-step : allPh A1 ≡ true → (p q : Ph) (x y : V) → (decidedB p ≡ true → x ≡ phVal p) → (decidedB q ≡ true → y ≡ phVal q) →
    decidedB (P p q) ≡ true → G x y ≡ phVal (P p q)
  a-step ok p q x y hx hy hd = ==V-sound _ _ (mp _ _ (allV-sound (A p q x) (allV-sound (A3 p q) (allPh-sound (A2 p) (allPh-sound A1 ok p) q) x) y)
    (and-in (hypVal _ x (phVal p) hx) (and-in (hypVal _ y (phVal q) hy) hd)))

  rg-step : allPh RG1 ≡ true → (p q : Ph) (la lb : Bool) (x x' y y' : V) → L p q la lb ≡ false → (la ≡ false → x' ≡ x) → (lb ≡ false → y' ≡ y) →
    (decidedB p ≡ true → la ≡ false) → (decidedB q ≡ true → lb ≡ false) → (decidedB p ≡ true → x ≡ phVal p) → (decidedB q ≡ true → y ≡ phVal q) →
    G x' y' ≡ G x y
  rg-step ok p q la lb x x' y y' hL hx hy hp hq hvx hvy = ==V-sound _ _ (mp _ _
    (allV-sound (RG p q la lb x x' y) (allV-sound (RG7 p q la lb x x') (allV-sound (RG6 p q la lb x) (allV-sound (RG5 p q la lb)
      (allBo-sound (RG4 p q la) (allBo-sound (RG3 p q) (allPh-sound (RG2 p) (allPh-sound RG1 ok p) q) la) lb) x) x') y) y')
    (and-in (notF _ hL) (and-in (hypV la x' x hx) (and-in (hypV lb y' y hy) (and-in (hypDec _ la hp) (and-in (hypDec _ lb hq)
      (and-in (hypVal _ x (phVal p) hvx) (hypVal _ y (phVal q) hvy))))))))

module CAnd = Cells phAnd conjL zand
module COr = Cells phOr disjL zor
module CImp = Cells phImp impL zimp
module CXor = Cells phXor xorL zxor
module CXnor = Cells phXnor xorL zxnor

------------------------------------------------------------------------
-- A decided matter has an empty receipt

decB-not : (p : Ph) → decidedB (phNot p) ≡ decidedB p
decB-not t = refl
decB-not f = refl
decB-not n = refl

label-empty-of-decided : (v : ℕ → V) (m : ℕ) (φ : Fm) → decidedB (foC v φ) ≡ true → labF v φ m ≡ false
label-empty-of-decided v m (atom k) h with v k
... | T = refl
... | F = refl
... | Z = ⊥-elim (true≢false (sym h))
label-empty-of-decided v m top h = refl
label-empty-of-decided v m bot h = refl
label-empty-of-decided v m (neg φ) h = label-empty-of-decided v m φ (trans (sym (decB-not (foC v φ))) h)
label-empty-of-decided v m (conj φ ψ) h = CAnd.e-step refl (foC v φ) (foC v ψ) _ _ h (label-empty-of-decided v m φ) (label-empty-of-decided v m ψ)
label-empty-of-decided v m (disj φ ψ) h = COr.e-step refl (foC v φ) (foC v ψ) _ _ h (label-empty-of-decided v m φ) (label-empty-of-decided v m ψ)
label-empty-of-decided v m (imp φ ψ) h = CImp.e-step refl (foC v φ) (foC v ψ) _ _ h (label-empty-of-decided v m φ) (label-empty-of-decided v m ψ)
label-empty-of-decided v m (xor φ ψ) h = CXor.e-step refl (foC v φ) (foC v ψ) _ _ h (label-empty-of-decided v m φ) (label-empty-of-decided v m ψ)
label-empty-of-decided v m (xnor φ ψ) h = CXnor.e-step refl (foC v φ) (foC v ψ) _ _ h (label-empty-of-decided v m φ) (label-empty-of-decided v m ψ)

------------------------------------------------------------------------
-- The theorem: whatever the receipt omits could not have mattered

atomL-Z : (y : V) (k m : ℕ) → y ≡ Z → atomL y k m ≡ eqb k m
atomL-Z .Z k m refl = refl

setA-miss : (a : ℕ) (x : V) (v : ℕ → V) (k : ℕ) → eqb k a ≡ false → setA a x v k ≡ v k
setA-miss a x v k e rewrite e = refl

atom-case : (a : ℕ) (x : V) (v : ℕ → V) → v a ≡ Z → (k : ℕ) → atomL (v k) k a ≡ false → setA a x v k ≡ v k
atom-case a x v hv k h with eqb k a in e
... | true = ⊥-elim (true≢false (trans (sym e) (trans (sym (atomL-Z (v k) k a (trans (cong v (eqb-true k a e)) hv))) h)))
... | false = refl

-- RECEIPT COMPLETE: an atom that could change the forced outcome is always on the receipt.
receipt-complete : (a : ℕ) (x : V) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → labF v φ a ≡ false → foC (setA a x v) φ ≡ foC v φ
receipt-complete a x v hv (atom k) h = cong phAtom (atom-case a x v hv k h)
receipt-complete a x v hv top h = refl
receipt-complete a x v hv bot h = refl
receipt-complete a x v hv (neg φ) h = cong phNot (receipt-complete a x v hv φ h)
receipt-complete a x v hv (conj φ ψ) h = CAnd.r-step refl (foC v φ) (foC v ψ) _ _ _ _ h
  (receipt-complete a x v hv φ) (receipt-complete a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
receipt-complete a x v hv (disj φ ψ) h = COr.r-step refl (foC v φ) (foC v ψ) _ _ _ _ h
  (receipt-complete a x v hv φ) (receipt-complete a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
receipt-complete a x v hv (imp φ ψ) h = CImp.r-step refl (foC v φ) (foC v ψ) _ _ _ _ h
  (receipt-complete a x v hv φ) (receipt-complete a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
receipt-complete a x v hv (xor φ ψ) h = CXor.r-step refl (foC v φ) (foC v ψ) _ _ _ _ h
  (receipt-complete a x v hv φ) (receipt-complete a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
receipt-complete a x v hv (xnor φ ψ) h = CXnor.r-step refl (foC v φ) (foC v ψ) _ _ _ _ h
  (receipt-complete a x v hv φ) (receipt-complete a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)

------------------------------------------------------------------------
-- The register that issues verdicts

neg-agree : (p : Ph) (x : V) → (decidedB p ≡ true → x ≡ phVal p) → decidedB (phNot p) ≡ true → znot x ≡ phVal (phNot p)
neg-agree t x h _ = cong znot (h refl)
neg-agree f x h _ = cong znot (h refl)
neg-agree n x h ()

-- GREEDY AGREES WHEN DECIDED: whenever the forced outcome commits, the greedy one agrees with it.
greedy-agrees-when-decided : (v : ℕ → V) (φ : Fm) → decidedB (foC v φ) ≡ true → evalF v φ ≡ phVal (foC v φ)
greedy-agrees-when-decided v (atom k) h with v k
... | T = refl
... | F = refl
... | Z = ⊥-elim (true≢false (sym h))
greedy-agrees-when-decided v top h = refl
greedy-agrees-when-decided v bot h = refl
greedy-agrees-when-decided v (neg φ) h = neg-agree (foC v φ) (evalF v φ) (greedy-agrees-when-decided v φ) h
greedy-agrees-when-decided v (conj φ ψ) h = CAnd.a-step refl (foC v φ) (foC v ψ) _ _ (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ) h
greedy-agrees-when-decided v (disj φ ψ) h = COr.a-step refl (foC v φ) (foC v ψ) _ _ (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ) h
greedy-agrees-when-decided v (imp φ ψ) h = CImp.a-step refl (foC v φ) (foC v ψ) _ _ (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ) h
greedy-agrees-when-decided v (xor φ ψ) h = CXor.a-step refl (foC v φ) (foC v ψ) _ _ (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ) h
greedy-agrees-when-decided v (xnor φ ψ) h = CXnor.a-step refl (foC v φ) (foC v ψ) _ _ (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ) h

-- THE RECEIPT CROSSES THE REGISTER: a dirty atom the label omits cannot move the greedy verdict either.
receipt-complete-greedy : (a : ℕ) (x : V) (v : ℕ → V) → v a ≡ Z → (φ : Fm) → labF v φ a ≡ false → evalF (setA a x v) φ ≡ evalF v φ
receipt-complete-greedy a x v hv (atom k) h = atom-case a x v hv k h
receipt-complete-greedy a x v hv top h = refl
receipt-complete-greedy a x v hv bot h = refl
receipt-complete-greedy a x v hv (neg φ) h = cong znot (receipt-complete-greedy a x v hv φ h)
receipt-complete-greedy a x v hv (conj φ ψ) h = CAnd.rg-step refl (foC v φ) (foC v ψ) _ _ _ _ _ _ h
  (receipt-complete-greedy a x v hv φ) (receipt-complete-greedy a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
  (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ)
receipt-complete-greedy a x v hv (disj φ ψ) h = COr.rg-step refl (foC v φ) (foC v ψ) _ _ _ _ _ _ h
  (receipt-complete-greedy a x v hv φ) (receipt-complete-greedy a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
  (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ)
receipt-complete-greedy a x v hv (imp φ ψ) h = CImp.rg-step refl (foC v φ) (foC v ψ) _ _ _ _ _ _ h
  (receipt-complete-greedy a x v hv φ) (receipt-complete-greedy a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
  (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ)
receipt-complete-greedy a x v hv (xor φ ψ) h = CXor.rg-step refl (foC v φ) (foC v ψ) _ _ _ _ _ _ h
  (receipt-complete-greedy a x v hv φ) (receipt-complete-greedy a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
  (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ)
receipt-complete-greedy a x v hv (xnor φ ψ) h = CXnor.rg-step refl (foC v φ) (foC v ψ) _ _ _ _ _ _ h
  (receipt-complete-greedy a x v hv φ) (receipt-complete-greedy a x v hv ψ) (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ)
  (greedy-agrees-when-decided v φ) (greedy-agrees-when-decided v ψ)
