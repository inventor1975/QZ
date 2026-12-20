-- VR.Numbers.RealsBrouwerN — Brouwer on the n-CUBE, approximately, for EVERY dimension n, by SpernerN (2026-12-19,
-- stage N3 of ZTL addendum 53, 56c6760). Twin of ../VR/VRCycle/VR/Numbers/RealsBrouwerN.lean.
--   an n-dimensional act mapping the cube into itself: for every k the computed rational point afpN k is moved by
--   ≤ ε_k in every coordinate
--   label = n − (first negative position of the shrunk displacement), else 0; the face conditions hold (UFN.boundaryN)
--   in a fully labelled cell the first label-0 vertex is nearly fixed                         (UFN.near)
--   back to the map                                                                            (UFN.brouwerN)
-- Not claimed: an exact fixed point (addendum 50: already 2D exact costs LLPO); f with real values.
-- The label function here shifts the test (`labF neg r`, neg ∘ suc in the recursion) where the Lean file carries a
-- start index `i`; the same function at i = 0.
-- Linear steps are checked Farkas certificates (generated from tools/gen/RealsBrouwerN.agda.in by tools/gen/vrgen.py).
-- --safe --without-K.
module VR.Numbers.RealsBrouwerN where

open import Prelude.Base
open import Prelude.Nat
open import Prelude.List
open import VR.Arithmetic.Core
open import VR.Numbers.Integers
open import VR.Numbers.IntegersOp
open import VR.Numbers.IntegersOrd
open import VR.Numbers.IntegersCR
open import VR.Numbers.RationalsOp
open import VR.Numbers.Ordered
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.RealsOp
open import VR.Numbers.RealsComplete using (rc-qeps-anti)
open import VR.Numbers.RealsIVT using (inUnit)
open import VR.Numbers.RealsBrouwer2 using (dbool; dbool-true; dbool-false; qleB; le-of-not; gp; gp-mono; gp-unit; gp-pow;
  sign-lo; sign-hi; unshrink; total-eps)
open import VR.Numbers.RealsBrouwer3 using (shr; box-close; osc-one)
open import VR.Numbers.SpernerN using (G; Cell; InG; InC; InBoxN; Bnd; side-of; FaceAt; nthN; cov; cnt; cov-ge1;
  findCell; spernerN; AllL; AllL-and; beqN; beqN-eq; firstT; add-lcancel; ge1)

open OCRN qocr using (hypsOK) renaming (le-of-cert to lin)
open CRN qcr using () renaming (eq-of-normC to qring)

-- ── points ────────────────────────────────────────────────────────────────────────────────────────────────────────
-- n coordinates, all in [0,1].
InCube : ℕ → List QExpr → Set
InCube zero [] = ⊤
InCube zero (x ∷ p) = ⊥
InCube (suc n) [] = ⊥
InCube (suc n) (x ∷ p) = inUnit x × InCube n p

-- Two points within e in every coordinate.
CloseL : QExpr → List QExpr → List QExpr → Set
CloseL e [] [] = ⊤
CloseL e [] (y ∷ q) = ⊥
CloseL e (x ∷ p) [] = ⊥
CloseL e (x ∷ p) (y ∷ q) = qclose x y e × CloseL e p q

-- The coordinate at position d (0 beyond the end).
nthQ : List QExpr → ℕ → QExpr
nthQ [] d = qzero
nthQ (x ∷ p) zero = x
nthQ (x ∷ p) (suc d) = nthQ p d

-- The grid point w·ε_m.
ptm : ℕ → List ℕ → List QExpr
ptm m w = map (gp m) w

nth-ptm : (m : ℕ) (w : List ℕ) (d : ℕ) → nthQ (ptm m w) d ≡ gp m (nthN w d)
nth-ptm m [] d = refl
nth-ptm m (x ∷ w) zero = refl
nth-ptm m (x ∷ w) (suc d) = nth-ptm m w d

ptm-cube : (m n : ℕ) (w : List ℕ) → InG (2 ^ m) n w → InCube n (ptm m w)
ptm-cube m zero [] h = tt
ptm-cube m zero (x ∷ w) ()
ptm-cube m (suc n) [] ()
ptm-cube m (suc n) (x ∷ w) (hx , hw) = gp-unit m x hx , ptm-cube m n w hw

close-zz : (e : QExpr) → qle qzero e → qclose qzero qzero e
close-zz e he = (lin (envR ((e) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (padd pzero (pneg pzero)) (atom 0) ((he) , tt) refl) , (lin (envR ((e) ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 0)) (padd pzero (pneg pzero)) ((he) , tt) refl)

close-nth : (e : QExpr) → qle qzero e → (p q : List QExpr) → CloseL e p q → (d : ℕ) → qclose (nthQ p d) (nthQ q d) e
close-nth e he [] [] h d = close-zz e he
close-nth e he [] (y ∷ q) () d
close-nth e he (x ∷ p) [] () d
close-nth e he (x ∷ p) (y ∷ q) (c , h) zero = c
close-nth e he (x ∷ p) (y ∷ q) (c , h) (suc d) = close-nth e he p q h d

closeL-mono : (e e' : QExpr) → qle e e' → (p q : List QExpr) → CloseL e p q → CloseL e' p q
closeL-mono e e' he [] [] h = tt
closeL-mono e e' he [] (y ∷ q) ()
closeL-mono e e' he (x ∷ p) [] ()
closeL-mono e e' he (x ∷ p) (y ∷ q) (c , h) = qclose-mono x y e e' c he , closeL-mono e e' he p q h

box-cl : (m v a b : ℕ) → (a ≡ v) ⊎ (a ≡ suc v) → (b ≡ v) ⊎ (b ≡ suc v) → qclose (gp m a) (gp m b) (qeps m)
box-cl m v a b ha hb = box-close m v (gp m a) (gp m b) (gp-mono m v a (lo a ha)) (gp-mono m a (suc v) (hi a ha))
  (gp-mono m v b (lo b hb)) (gp-mono m b (suc v) (hi b hb))
  where
  lo : (x : ℕ) → (x ≡ v) ⊎ (x ≡ suc v) → v ≤ x
  lo x (inl refl) = ≤-refl
  lo x (inr refl) = ≤-suc
  hi : (x : ℕ) → (x ≡ v) ⊎ (x ≡ suc v) → x ≤ suc v
  hi x (inl refl) = ≤-suc
  hi x (inr refl) = ≤-refl

-- Two corners of one unit box are within one step in every coordinate.
box-closeL : (m : ℕ) (v w w' : List ℕ) → InBoxN v w → InBoxN v w' → CloseL (qeps m) (ptm m w) (ptm m w')
box-closeL m [] [] [] h h' = tt
box-closeL m [] [] (b ∷ w') h ()
box-closeL m [] (a ∷ w) w' () h'
box-closeL m (v ∷ vs) [] w' () h'
box-closeL m (v ∷ vs) (a ∷ w) [] h ()
box-closeL m (v ∷ vs) (a ∷ w) (b ∷ w') (ha , hw) (hb , hw') = box-cl m v a b ha hb , box-closeL m vs w w' hw hw'

-- ── the label ─────────────────────────────────────────────────────────────────────────────────────────────────────
-- With r positions left: r if the first is negative, else the label of the rest.
labF : (ℕ → Bool) → ℕ → ℕ
labF neg zero = 0
labF neg (suc r) = if neg 0 then suc r else labF (λ t → neg (suc t)) r

labF-le : (neg : ℕ → Bool) (r : ℕ) → labF neg r ≤ r
labF-le neg zero = z≤n
labF-le neg (suc r) with neg 0
... | true = ≤-refl
... | false = ≤-trans (labF-le (λ t → neg (suc t)) r) ≤-suc

suc≰' : (c : ℕ) → ¬ (suc c ≤ c)
suc≰' zero ()
suc≰' (suc c) (s≤s h) = suc≰' c h

labF-ne : (neg : ℕ → Bool) (d c r : ℕ) → suc (c + d) ≡ r → neg d ≡ false → ¬ (labF neg r ≡ suc c)
labF-ne neg zero c (suc r) e h with neg 0
... | true = ⊥-elim (true≢false h)
... | false = λ z → suc≰' c (subst (λ t → t ≤ c) z (subst (λ t → labF (λ t → neg (suc t)) r ≤ t)
    (trans (suc-inj (sym e)) (+-zero c)) (labF-le (λ t → neg (suc t)) r)))
labF-ne neg (suc d) c (suc r) e h with neg 0
... | true = λ z → suc≰' c (subst (λ t → suc c ≤ t) (trans (sym (+-suc c d)) (trans (suc-inj e) (suc-inj z))) (s≤s (≤-+-r c d)))
... | false = labF-ne (λ t → neg (suc t)) d c r (trans (sym (+-suc c d)) (suc-inj e)) h

labF-ge : (neg : ℕ → Bool) (d c r : ℕ) → suc (c + d) ≡ r → neg d ≡ true → suc c ≤ labF neg r
labF-ge neg zero c (suc r) e h with neg 0
... | true = subst (λ t → suc c ≤ t) (trans (cong suc (sym (+-zero c))) e) ≤-refl
... | false = ⊥-elim (true≢false (sym h))
labF-ge neg (suc d) c (suc r) e h with neg 0
... | true = subst (λ t → suc c ≤ t) e (s≤s (≤-+-r c (suc d)))
... | false = labF-ge (λ t → neg (suc t)) d c r (trans (sym (+-suc c d)) (suc-inj e)) h

labF-pos : (neg : ℕ → Bool) (r c : ℕ) → labF neg r ≡ suc c → Σ ℕ (λ d → (suc (c + d) ≡ r) × (neg d ≡ true))
labF-pos neg zero c ()
labF-pos neg (suc r) c z with neg 0 in n0
... | true = 0 , trans (cong suc (+-zero c)) (sym z) , n0
... | false with labF-pos (λ t → neg (suc t)) r c z
...   | d , e , h = suc d , cong suc (trans (+-suc c d) e) , h

labF-zero : (neg : ℕ → Bool) (r : ℕ) → labF neg r ≡ 0 → (d : ℕ) → suc d ≤ r → neg d ≡ false
labF-zero neg zero z d ()
labF-zero neg (suc r) z d hd with neg 0 in n0
labF-zero neg (suc r) () d hd | true
labF-zero neg (suc r) z zero hd | false = n0
labF-zero neg (suc r) z (suc d) (s≤s hd) | false = labF-zero (λ t → neg (suc t)) r z d hd

-- ── small arithmetic ──────────────────────────────────────────────────────────────────────────────────────────────
lt-of-pos-add : (c d n : ℕ) → suc (c + d) ≡ n → suc d ≤ n
lt-of-pos-add c d n e = subst (λ t → suc d ≤ t) e (s≤s (≤-+-l c d))

diff : (d n : ℕ) → d ≤ n → Σ ℕ (λ c → c + d ≡ n)
diff zero n z≤n = n , +-zero n
diff (suc d) (suc n) (s≤s h) with diff d n h
... | c , e = c , trans (+-suc c d) (cong suc e)

pos-add-of-lt : (d n : ℕ) → suc d ≤ n → Σ ℕ (λ c → suc (c + d) ≡ n)
pos-add-of-lt d n h with diff (suc d) n h
... | c , e = c , trans (sym (+-suc c d)) e

-- The first entry with label t, when the count of t is positive.
firstT-ex : {P : List ℕ → Set} (L : List ℕ → ℕ) (t : ℕ) (d : List ℕ) (l : List (List ℕ)) → AllL P l →
  ge1 (cnt t (map L l)) ≡ true → P (firstT (λ w → beqN t (L w)) d l) × (L (firstT (λ w → beqN t (L w)) d l) ≡ t)
firstT-ex L t d [] h ()
firstT-ex L t d (a ∷ l) (p , H) h with beqN t (L a) in eq
... | true = p , sym (beqN-eq t (L a) eq)
... | false = firstT-ex L t d l H h

not-true : (b : Bool) → not b ≡ true → b ≡ false
not-true true ()
not-true false _ = refl

not-false : (b : Bool) → not b ≡ false → b ≡ true
not-false true _ = refl
not-false false ()

-- ── an n-dimensional act ──────────────────────────────────────────────────────────────────────────────────────────
record UCFunN (n : ℕ) : Set where
  field
    f : ℕ → List QExpr → QExpr
    ω : ℕ → ℕ
    hω : (k : ℕ) (p q : List QExpr) → InCube n p → InCube n q → CloseL (qeps (ω k)) p q →
      (d : ℕ) → suc d ≤ n → qclose (f d p) (f d q) (qeps k)

module UFN {n : ℕ} (F : UCFunN n) where
  open UCFunN F

  -- The shrunk displacement at position d.
  dq : ℕ → List QExpr → ℕ → QExpr
  dq s p d = shr s (f d p) (nthQ p d)

  neg : ℕ → List QExpr → ℕ → Bool
  neg s p d = not (qleB qzero (dq s p d))

  -- The label: n − d for the first negative position d, 0 if none.
  lab : ℕ → List QExpr → ℕ
  lab s p = labF (neg s p) n

  Lg : ℕ → ℕ → List ℕ → ℕ
  Lg s m w = lab s (ptm m w)

  HMap : Set
  HMap = (p : List QExpr) → InCube n p → (d : ℕ) → suc d ≤ n → inUnit (f d p)

  -- The face conditions of SpernerN hold for the labels of the shrunk displacement.
  boundaryN : HMap → (s m : ℕ) → Bnd (2 ^ m) n (Lg s m)
  boundaryN hmap s m = (λ w _ → labF-le (neg s (ptm m w)) n) , side-of (2 ^ m) n (Lg s m) face
    where
    face : (c d : ℕ) (w : List ℕ) → suc (c + d) ≡ n → InG (2 ^ m) n w → FaceAt (2 ^ m) (Lg s m) c d w
    face c d w e hw =
      (λ h0 → labF-ne (neg s (ptm m w)) d c n e (cong not (sign-lo s (f d (ptm m w)) (nthQ (ptm m w) d) hf
          (subst (λ z → qEq z qzero) (sym (trans (nth-ptm m w d) (cong (gp m) h0))) (qEq-refl qzero))))) ,
      (λ hN → labF-ge (neg s (ptm m w)) d c n e (cong not (sign-hi s (f d (ptm m w)) (nthQ (ptm m w) d) hf
          (subst (λ z → qEq z qone) (sym (trans (nth-ptm m w d) (cong (gp m) hN))) (gp-pow m)))))
      where
      hf : inUnit (f d (ptm m w))
      hf = hmap (ptm m w) (ptm-cube m n w hw) d (lt-of-pos-add c d n e)

  -- In a fully labelled cell a label-0 vertex is nearly fixed by the shrunk map: 0 ≤ dq_d ≤ η for every d.
  near : (s k' m : ℕ) → qle (qeps m) (qeps (ω k')) → (v V : List ℕ) (S : List (List ℕ)) →
    AllL (λ w → InG (2 ^ m) n w × InBoxN v w) S → cov n (map (Lg s m) S) ≡ true →
    InG (2 ^ m) n V × InBoxN v V → Lg s m V ≡ 0 → (d : ℕ) → suc d ≤ n →
    qle qzero (dq s (ptm m V) d) × qle (dq s (ptm m V) d) (qadd (qadd (qeps k') (qeps k')) (qeps m))
  near s k' m hm v V S hS hcov hV hV0 d hd =
    vpos , (lin (envR ((dq s (ptm m V) d) ∷ (dq s (ptm m W) d) ∷ (qadd (qadd (qeps k') (qeps k')) (qeps m)) ∷ [])) (((padd (atom 0) (pneg (atom 1))) , (atom 2)) ∷ ((atom 1) , pzero) ∷ []) (1 ∷ 1 ∷ []) 0 0 (atom 0) (atom 2) ((o1) , (e1) , tt) refl)
    where
    cc : Σ ℕ (λ c → suc (c + d) ≡ n)
    cc = pos-add-of-lt d n hd
    c : ℕ
    c = fst cc
    hc : suc c ≤ n
    hc = subst (λ t → suc c ≤ t) (snd cc) (s≤s (≤-+-r c d))
    fW = firstT-ex (Lg s m) (suc c) [] S hS (cov-ge1 n (suc c) (map (Lg s m) S) hcov hc)
    W : List ℕ
    W = firstT (λ w → beqN (suc c) (Lg s m w)) [] S
    lp : Σ ℕ (λ d' → (suc (c + d') ≡ n) × (neg s (ptm m W) d' ≡ true))
    lp = labF-pos (neg s (ptm m W)) n c (snd fW)
    dd : fst lp ≡ d
    dd = add-lcancel c (fst lp) d (suc-inj (trans (fst (snd lp)) (sym (snd cc))))
    e1 : qle (dq s (ptm m W) d) qzero
    e1 = le-of-not qzero (dq s (ptm m W) d) (dbool-false (qle-dec qzero (dq s (ptm m W) d))
      (not-true _ (subst (λ z → neg s (ptm m W) z ≡ true) dd (snd (snd lp)))))
    vpos : qle qzero (dq s (ptm m V) d)
    vpos = dbool-true (qle-dec qzero (dq s (ptm m V) d)) (not-false _ (labF-zero (neg s (ptm m V)) n hV0 d hd))
    cl : CloseL (qeps m) (ptm m V) (ptm m W)
    cl = box-closeL m v V W (snd hV) (snd (fst fW))
    o1 : qle (qsub (dq s (ptm m V) d) (dq s (ptm m W) d)) (qadd (qadd (qeps k') (qeps k')) (qeps m))
    o1 = fst (osc-one s (f d (ptm m V)) (f d (ptm m W)) (nthQ (ptm m V) d) (nthQ (ptm m W) d) (qeps k') (qeps m)
      (hω k' (ptm m V) (ptm m W) (ptm-cube m n V (fst hV)) (ptm-cube m n W (fst (fst fW)))
        (closeL-mono (qeps m) (qeps (ω k')) hm (ptm m V) (ptm m W) cl) d hd)
      (close-nth (qeps m) (qeps-nonneg m) (ptm m V) (ptm m W) cl d))

  k3 : ℕ → ℕ
  k3 k = suc (suc (suc k))

  mK : ℕ → ℕ
  mK k = k3 k + ω (k3 k)

  -- The fully labelled cell, FOUND by the search of SpernerN, and its first label-0 vertex.
  cell : ℕ → List (List ℕ)
  cell k = findCell (2 ^ mK k) n (Lg (suc (suc k)) (mK k))

  v0 : ℕ → List ℕ
  v0 k = firstT (λ w → beqN 0 (Lg (suc (suc k)) (mK k) w)) [] (cell k)

  -- The approximate fixed point, computed.
  afpN : ℕ → List QExpr
  afpN k = ptm (mK k) (v0 k)

  afpN-near : HMap → (k : ℕ) → InCube n (afpN k) × ((d : ℕ) → suc d ≤ n →
    qle qzero (dq (suc (suc k)) (afpN k) d) ×
    qle (dq (suc (suc k)) (afpN k) d) (qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))))
  afpN-near hmap k = ptm-cube (mK k) n (v0 k) (fst (fst f0)) ,
      near (suc (suc k)) (k3 k) (mK k) (rc-qeps-anti {ω (k3 k)} {mK k} (≤-+-l (k3 k) (ω (k3 k)))) v (v0 k) (cell k) hS (snd sp) (fst f0) (snd f0)
    where
    sp : Cell (2 ^ mK k) n (cell k) × (cov n (map (Lg (suc (suc k)) (mK k)) (cell k)) ≡ true)
    sp = spernerN (2 ^ mK k) n (Lg (suc (suc k)) (mK k)) (boundaryN hmap (suc (suc k)) (mK k))
    v : List ℕ
    v = fst (snd (snd (fst sp)))
    hS : AllL (λ w → InG (2 ^ mK k) n w × InBoxN v w) (cell k)
    hS = AllL-and (cell k) (fst (snd (fst sp))) (snd (snd (snd (snd (fst sp)))))
    f0 = firstT-ex (Lg (suc (suc k)) (mK k)) 0 [] (cell k) hS (cov-ge1 n 0 (map (Lg (suc (suc k)) (mK k)) (cell k)) (snd sp) z≤n)

  -- Brouwer on the n-cube, approximately: the computed rational point afpN k is moved by ≤ ε_k in every coordinate.
  brouwerN : HMap → (k : ℕ) → InCube n (afpN k) × ((d : ℕ) → suc d ≤ n → qclose (f d (afpN k)) (nthQ (afpN k) d) (qeps k))
  brouwerN hmap k = fst nr , comp
    where
    nr = afpN-near hmap k
    e e1 eta : QExpr
    e = qeps (suc (suc k))
    e1 = qeps (k3 k)
    eta = qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))
    z : qle qzero e
    z = qeps-nonneg (suc (suc k))
    h : qEq (qadd e1 e1) e
    h = qeps-succ-add (suc (suc k))
    t : qle (qadd (qadd (qadd (qeps (k3 k)) (qeps (k3 k))) (qeps (mK k))) (qeps (k3 k))) (qeps k) × qle (qeps (k3 k)) (qeps k)
    t = total-eps k (qeps (mK k)) (qeps-le-add (k3 k) (ω (k3 k)))
    comp : (d : ℕ) → suc d ≤ n → qclose (f d (afpN k)) (nthQ (afpN k) d) (qeps k)
    comp d hd = unshrink (f d (afpN k)) (nthQ (afpN k) d) e e1 eta (qeps k) (fst (snd nr d hd)) (snd (snd nr d hd))
      (qmul-nonneg e (f d (afpN k)) z (fst p)) (qmul-le-mul-of-nonneg (f d (afpN k)) qone e (snd p) z) h (fst t) (snd t)
      where
      p : inUnit (f d (afpN k))
      p = hmap (afpN k) (fst nr) d hd
