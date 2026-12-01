-- Q.QZ21 — certificates with numbers beyond the rationals: data from any computable ring read into the field. Twin of
-- ../ZTL/lean/QZ21.lean (Logik1, 2026-11-29). DRing ζ: a ring the type checker computes in, read into the field by h
-- keeping +, −, ·; z2Ring: Q.QZ18's integers; ext: THE STEP — if w·w = h(d), pairs (a, b) read a + b·w are one again
-- (√2 over the integers; a tower by repeating it); the lemmas of Q.QZ18/Q.QZ20 once for every DRing: lit-mul-eq,
-- good-g, lit-obs, prod-g, op-g, scalar-g, held-all, pauli-g, span-g. Field names: Lean's zero/one/add/sub/mul of a
-- DRing are rz/ro/radd/rsub/rmul here (OF's fields are in scope). Ring holes by tools/gen/agdagen.py from
-- tools/gen/QZ21.agda.in. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ21 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import VR.Meta.CSRNorm
open import VR.Meta.CRNorm
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Born
open import Q.GS
open import Q.Span
open import Q.Ray using (ip)
import Q.Cx
import Q.QZ18 as Z18
open Z18 using (Z2; zadd; zsub; zmul; zeqB; zeqB-sound; nthD; and3; isYes)
import Q.QZ20 as Z20

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open CRN crOf using (eq-of-normC)
  open Theory (matAlg F l hn)
  open Steps F I l hn
  open Good
  open Alg (matAlg F l hn) using () renaming
    (≈-refl to mrefl; ≈-sym to msym; ≈-trans to mtrans; add-congr to madd-congr; mul-congr to mmul-congr)

  zi : Z2 → α
  zi = Z18.zi F I l hn

  -- DATA: a ring ζ the type checker computes in, read into the field by h
  record DRing (ζ : Set) : Set where
    field
      h : ζ → α
      rz ro : ζ
      radd rsub rmul : ζ → ζ → ζ
      ofZ : Z2 → ζ
      eqB : ζ → ζ → Bool
      h-zero : h rz ≡ zer
      h-one : h ro ≡ one
      h-add : (x y : ζ) → h (radd x y) ≡ add (h x) (h y)
      h-sub : (x y : ζ) → h (rsub x y) ≡ add (h x) (neg (h y))
      h-mul : (x y : ζ) → h (rmul x y) ≡ mul (h x) (h y)
      h-ofZ : (c : Z2) → h (ofZ c) ≡ zi c
      sound : (x y : ζ) → eqB x y ≡ true → h x ≡ h y
  open DRing

  -- the integers of Q.QZ18
  z2Ring : DRing Z2
  z2Ring = record
    { h = zi ; rz = 0 , 0 ; ro = 1 , 0 ; radd = zadd ; rsub = zsub ; rmul = zmul ; ofZ = λ c → c ; eqB = zeqB
    ; h-zero = Z18.zi-zero F I l hn
    ; h-one = trans (Z18.zi-d0 F I l hn 1) (zero-add one)
    ; h-add = Z18.zi-add F I l hn ; h-sub = Z18.zi-sub F I l hn ; h-mul = Z18.zi-mul F I l hn
    ; h-ofZ = λ _ → refl
    ; sound = λ x y e → Z18.zi-congr F I l hn x y (zeqB-sound x y e) }

  ix1 : (a b c e w : α) → add (add a c) (mul w (add b e)) ≡ add (add a (mul w b)) (add c (mul w e))
  ix1 a b c e w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (e) ∷ (w) ∷ [])) (padd (padd (atom 0) (atom 2)) (pmul (atom 4) (padd (atom 1) (atom 3)))) (padd (padd (atom 0) (pmul (atom 4) (atom 1))) (padd (atom 2) (pmul (atom 4) (atom 3)))) refl)
  ix2 : (a b c e w : α) → add (add a (neg c)) (mul w (add b (neg e))) ≡ add (add a (mul w b)) (neg (add c (mul w e)))
  ix2 a b c e w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (e) ∷ (w) ∷ [])) (padd (padd (atom 0) (pneg (atom 2))) (pmul (atom 4) (padd (atom 1) (pneg (atom 3))))) (padd (padd (atom 0) (pmul (atom 4) (atom 1))) (pneg (padd (atom 2) (pmul (atom 4) (atom 3))))) refl)
  ix3 : (a b c e w : α) → add (add (mul a c) (mul (mul w w) (mul b e))) (mul w (add (mul a e) (mul b c))) ≡
    mul (add a (mul w b)) (add c (mul w e))
  ix3 a b c e w = (eq-of-normC (E ((a) ∷ (b) ∷ (c) ∷ (e) ∷ (w) ∷ [])) (padd (padd (pmul (atom 0) (atom 2)) (pmul (pmul (atom 4) (atom 4)) (pmul (atom 1) (atom 3)))) (pmul (atom 4) (padd (pmul (atom 0) (atom 3)) (pmul (atom 1) (atom 2))))) (pmul (padd (atom 0) (pmul (atom 4) (atom 1))) (padd (atom 2) (pmul (atom 4) (atom 3)))) refl)

  and-l' : (a b : Bool) → (a && b) ≡ true → a ≡ true
  and-l' = Q.Cx.C2.and-l
  and-r' : (a b : Bool) → (a && b) ≡ true → b ≡ true
  and-r' = Q.Cx.C2.and-r

  -- THE STEP: a root added to the data. A pair (a, b) is read a + b·w, where w·w = h(d)
  ext : {ζ : Set} (R : DRing ζ) (d : ζ) (w : α) → mul w w ≡ h R d → DRing (ζ × ζ)
  ext {ζ} R d w hw = record
    { h = H ; rz = rz R , rz R ; ro = ro R , rz R
    ; radd = λ x y → radd R (fst x) (fst y) , radd R (snd x) (snd y)
    ; rsub = λ x y → rsub R (fst x) (fst y) , rsub R (snd x) (snd y)
    ; rmul = M
    ; ofZ = λ c → ofZ R c , rz R
    ; eqB = λ x y → eqB R (fst x) (fst y) && eqB R (snd x) (snd y)
    ; h-zero = trans (cong₂ (λ u v → add u (mul w v)) (h-zero R) (h-zero R)) (trans (cong (add zer) (mul-zero w)) (add-zero zer))
    ; h-one = trans (cong₂ (λ u v → add u (mul w v)) (h-one R) (h-zero R)) (trans (cong (add one) (mul-zero w)) (add-zero one))
    ; h-add = λ x y → trans (cong₂ (λ u v → add u (mul w v)) (h-add R (fst x) (fst y)) (h-add R (snd x) (snd y)))
        (ix1 (h R (fst x)) (h R (snd x)) (h R (fst y)) (h R (snd y)) w)
    ; h-sub = λ x y → trans (cong₂ (λ u v → add u (mul w v)) (h-sub R (fst x) (fst y)) (h-sub R (snd x) (snd y)))
        (ix2 (h R (fst x)) (h R (snd x)) (h R (fst y)) (h R (snd y)) w)
    ; h-mul = hmul
    ; h-ofZ = λ c → trans (cong₂ (λ u v → add u (mul w v)) (h-ofZ R c) (h-zero R)) (trans (cong (add (zi c)) (mul-zero w)) (add-zero (zi c)))
    ; sound = λ x y e → cong₂ (λ u v → add u (mul w v))
        (sound R (fst x) (fst y) (and-l' (eqB R (fst x) (fst y)) (eqB R (snd x) (snd y)) e))
        (sound R (snd x) (snd y) (and-r' (eqB R (fst x) (fst y)) (eqB R (snd x) (snd y)) e))
    }
    where
    H : ζ × ζ → α
    H x = add (h R (fst x)) (mul w (h R (snd x)))
    M : ζ × ζ → ζ × ζ → ζ × ζ
    M x y = radd R (rmul R (fst x) (fst y)) (rmul R d (rmul R (snd x) (snd y))) , radd R (rmul R (fst x) (snd y)) (rmul R (snd x) (fst y))
    hmul : (x y : ζ × ζ) → H (M x y) ≡ mul (H x) (H y)
    hmul x y = trans (cong₂ (λ u v → add u (mul w v)) e1 e2) (ix3 a b c e w)
      where
      a b c e : α
      a = h R (fst x)
      b = h R (snd x)
      c = h R (fst y)
      e = h R (snd y)
      e1 : h R (radd R (rmul R (fst x) (fst y)) (rmul R d (rmul R (snd x) (snd y)))) ≡ add (mul a c) (mul (mul w w) (mul b e))
      e1 = trans (h-add R _ _) (cong₂ add (h-mul R (fst x) (fst y))
        (trans (h-mul R d (rmul R (snd x) (snd y))) (cong₂ mul (sym hw) (h-mul R (snd x) (snd y)))))
      e2 : h R (radd R (rmul R (fst x) (snd y)) (rmul R (snd x) (fst y))) ≡ add (mul a e) (mul b c)
      e2 = trans (h-add R _ _) (cong₂ add (h-mul R (fst x) (snd y)) (h-mul R (snd x) (fst y)))

  -- in the first step over the integers, the datum ((k, 0), (0, 0)) is the natural number k
  ext-h-nat : (d : Z2) (w : α) (hw : mul w w ≡ h z2Ring d) (k : ℕ) → h (ext z2Ring d w hw) ((k , 0) , (0 , 0)) ≡ Z18.nat F I l hn k
  ext-h-nat d w hw k = trans (cong₂ (λ u v → add u (mul w v)) (Z18.zi-d0 F I l hn k) (Z18.zi-zero F I l hn))
    (trans (cong (add (Z18.nat F I l hn k)) (mul-zero w)) (add-zero _))

  -- a matrix of data written by its rows; a vector by its entries
  grows : {ζ : Set} → ζ → List (List ζ) → ℕ → ℕ → ζ
  grows z r i j = nthD z (nthD [] r i) j
  gents : {ζ : Set} → ζ → List ζ → ℕ → ζ
  gents z r i = nthD z r i

  -- ═══ matrices of data and what they stand for ═══
  module G {ζ : Set} (R : DRing ζ) where
    GM GV : Set
    GM = ℕ → ℕ → ζ
    GV = ℕ → ζ

    gS : List ℕ → (ℕ → ζ) → ζ
    gS [] _ = rz R
    gS (k ∷ m) f = radd R (f k) (gS m f)

    h-S : (f : ℕ → ζ) (m : List ℕ) → h R (gS m f) ≡ S m (λ k → h R (f k))
    h-S f [] = h-zero R
    h-S f (k ∷ m) = trans (h-add R (f k) (gS m f)) (cong (add (h R (f k))) (h-S f m))

    gmm : List ℕ → GM → GM → GM
    gmm m A B i j = gS m (λ k → rmul R (A i k) (B k j))
    gmv : List ℕ → GM → GV → GV
    gmv m A v i = gS m (λ k → rmul R (A i k) (v k))
    gaddM : GM → GM → GM
    gaddM A B i j = radd R (A i j) (B i j)
    gscM : ζ → GM → GM
    gscM c A i j = rmul R c (A i j)
    pickG : {P : Set} → Dec P → ζ → ζ → ζ
    pickG (yes _) x y = x
    pickG (no _) x y = y
    -- c times the identity
    gone : ζ → GM
    gone c i j = pickG (i ≟ℕ j) c (rz R)
    gtr : GM → GM
    gtr A i j = A j i
    -- the same matrix in the field
    GEq : List ℕ → GM → GM → Set
    GEq m A B = (i j : ℕ) → i ∈ m → j ∈ m → h R (A i j) ≡ h R (B i j)
    gchk : List ℕ → GM → GM → Bool
    gchk m A B = Q.Cx.C2.allB m (λ i → Q.Cx.C2.allB m (λ j → eqB R (A i j) (B i j)))
    gvchk : List ℕ → GV → GV → Bool
    gvchk m u v = Q.Cx.C2.allB m (λ i → eqB R (u i) (v i))

    gchk-sound : {m : List ℕ} (A B : GM) → gchk m A B ≡ true → GEq m A B
    gchk-sound {m} A B e i j hi hj = sound R (A i j) (B i j)
      (Q.Cx.C2.allB-sound m (λ j' → eqB R (A i j') (B i j')) (Q.Cx.C2.allB-sound m (λ i' → Q.Cx.C2.allB m (λ j' → eqB R (A i' j') (B i' j'))) e i hi) j hj)

    -- 1/d, for the common denominator d (a datum)
    sc : ζ → α
    sc dz = Inv.inv I (h R dz)
    -- THE MATRIX A CERTIFICATE NAMES: (1/d)·N
    lit : ζ → GM → Mat F
    lit dz N i j = mul (sc dz) (h R (N i j))
    lit2 : ζ → GM → Mat F
    lit2 dz N i j = mul (mul (sc dz) (sc dz)) (h R (N i j))
    gvec : GV → Vec F
    gvec v i = h R (v i)
    svec : ζ → GV → Vec F
    svec dz v i = mul (sc dz) (h R (v i))
    -- a matrix of data as it is (an observable)
    gmat : GM → Mat F
    gmat N i j = h R (N i j)

    sc-mul : (dz : ζ) → ¬ (h R dz ≡ zer) → mul (sc dz) (h R dz) ≡ one
    sc-mul dz hd = trans (mul-comm (sc dz) (h R dz)) (Inv.mul-inv I hd)

    mul-lit : (dz : ζ) (A B : GM) → meq F l (matMul F l (lit dz A) (lit dz B)) (lit2 dz (gmm l A B))
    mul-lit dz A B i j _ _ =
      trans (S-congr _ (λ k → mul (mul (sc dz) (sc dz)) (h R (rmul R (A i k) (B k j)))) l
              (λ k _ → trans (Z18.i4 F I l hn (sc dz) (h R (A i k)) (h R (B k j))) (cong (mul (mul (sc dz) (sc dz))) (sym (h-mul R (A i k) (B k j))))))
        (trans (S-mul (mul (sc dz) (sc dz)) (λ k → h R (rmul R (A i k) (B k j))) l)
          (cong (mul (mul (sc dz) (sc dz))) (sym (h-S (λ k → rmul R (A i k) (B k j)) l))))

    lit2-eq : (dz : ζ) → ¬ (h R dz ≡ zer) → {X C : GM} → GEq l X (gscM dz C) → meq F l (lit2 dz X) (lit dz C)
    lit2-eq dz hd {X} {C} e i j hi hj =
      trans (cong (mul (mul (sc dz) (sc dz))) (trans (e i j hi hj) (h-mul R dz (C i j))))
        (trans (Z18.i5 F I l hn (sc dz) (h R dz) (h R (C i j))) (trans (cong (λ t → mul t (mul (sc dz) (h R (C i j)))) (sc-mul dz hd)) (one-mul _)))

    -- A PRODUCT, CHECKED ON DATA: N_A·N_B = d·N_C gives A·B = C
    lit-mul-eq : (dz : ζ) → ¬ (h R dz ≡ zer) → {A B C : GM} → GEq l (gmm l A B) (gscM dz C) →
      meq F l (matMul F l (lit dz A) (lit dz B)) (lit dz C)
    lit-mul-eq dz hd {A} {B} {C} e i j hi hj = trans (mul-lit dz A B i j hi hj) (lit2-eq dz hd {gmm l A B} {C} e i j hi hj)

    lit-congr : (dz : ζ) {N N' : GM} → GEq l N N' → meq F l (lit dz N) (lit dz N')
    lit-congr dz e i j hi hj = cong (mul (sc dz)) (e i j hi hj)

    sc-one : (dz : ζ) → ¬ (h R dz ≡ zer) → (i j : ℕ) → mul (sc dz) (h R (gone dz i j)) ≡ matOne F i j
    sc-one dz hd i j = go (i ≟ℕ j)
      where
      go : (dc : Dec (i ≡ j)) → mul (sc dz) (h R (pickG dc dz (rz R))) ≡ pickA F dc one zer
      go (yes _) = sc-mul dz hd
      go (no _) = trans (cong (mul (sc dz)) (h-zero R)) (mul-zero (sc dz))

    h-one-mat : (i j : ℕ) → h R (gone (ro R) i j) ≡ matOne F i j
    h-one-mat i j = go (i ≟ℕ j)
      where
      go : (dc : Dec (i ≡ j)) → h R (pickG dc (ro R) (rz R)) ≡ pickA F dc one zer
      go (yes _) = h-one R
      go (no _) = h-zero R

    lit-one : (dz : ζ) → ¬ (h R dz ≡ zer) → {N : GM} → GEq l N (gone dz) → meq F l (lit dz N) (matOne F)
    lit-one dz hd {N} e i j hi hj = trans (cong (mul (sc dz)) (e i j hi hj)) (sc-one dz hd i j)

    -- a symmetric projection: Nᵀ = N and N·N = d·N
    goodB : ζ → List ℕ → GM → Bool
    goodB dz m N = gchk m (gtr N) N && gchk m (gmm m N N) (gscM dz N)

    good-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {N : GM} → goodB dz l N ≡ true → Good F l hn (lit dz N)
    good-g dz hd {N} e = record
      { sy = λ i j hi hj → cong (mul (sc dz)) (gchk-sound (gtr N) N (and-l' (gchk l (gtr N) N) (gchk l (gmm l N N) (gscM dz N)) e) j i hj hi)
      ; pr = lit-mul-eq dz hd {N} {N} {N} (gchk-sound (gmm l N N) (gscM dz N) (and-r' (gchk l (gtr N) N) (gchk l (gmm l N N) (gscM dz N)) e)) }

    -- ═══ the functional's operator, on data ═══
    -- 2N − d·1: the observable of the projection (1/d)·N, times d
    gobs : ζ → GM → GM
    gobs dz N i j = rsub R (radd R (N i j) (N i j)) (gone dz i j)

    lit-obs : (dz : ζ) → ¬ (h R dz ≡ zer) → (N : GM) → meq F l (lit dz (gobs dz N)) (Z20.obs F I l hn (lit dz N))
    lit-obs dz hd N i j _ _ =
      trans (cong (mul (sc dz)) (h-sub R (radd R (N i j) (N i j)) (gone dz i j)))
        (trans (sym (Z18.i7 F I l hn (sc dz) (h R (radd R (N i j) (N i j))) (h R (gone dz i j))))
          (cong₂ (λ u v → add u (neg v)) (trans (cong (mul (sc dz)) (h-add R (N i j) (N i j))) (mul-add (sc dz) _ _))
            (sc-one dz hd i j)))

    lit-add : (dz : ζ) (A B : GM) → meq F l (matAdd F (lit dz A) (lit dz B)) (lit dz (gaddM A B))
    lit-add dz A B i j _ _ = sym (trans (cong (mul (sc dz)) (h-add R (A i j) (B i j))) (mul-add (sc dz) _ _))

    lit-smul : (dz : ζ) (c : Z2) (N : GM) → meq F l (Z20.smul F I l hn (zi c) (lit dz N)) (lit dz (gscM (ofZ R c) N))
    lit-smul dz c N i j _ _ = trans (Z20.mul-left-comm F I l hn (zi c) (sc dz) (h R (N i j)))
      (cong (mul (sc dz)) (sym (trans (h-mul R (ofZ R c) (N i j)) (cong (λ t → mul t (h R (N i j))) (h-ofZ R c)))))

    prod-nil : (dz : ζ) → ¬ (h R dz ≡ zer) → (env : ℕ → Mat F) → meq F l (Z20.prodM F I l hn env []) (lit dz (gone dz))
    prod-nil dz hd env i j hi hj = sym (lit-one dz hd {gone dz} (λ _ _ _ _ → refl) i j hi hj)

    -- one more factor: N_A·N_R = d·N_R' gives A·R = R'
    prod-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {env : ℕ → Mat F} {i : ℕ} {is : List ℕ} {A Rm R' : GM} →
      meq F l (env i) (lit dz A) → meq F l (Z20.prodM F I l hn env is) (lit dz Rm) →
      gchk l (gmm l A Rm) (gscM dz R') ≡ true → meq F l (Z20.prodM F I l hn env (i ∷ is)) (lit dz R')
    prod-g dz hd {env} {i} {is} {A} {Rm} {R'} hA hR e =
      mtrans (mmul-congr hA hR) (lit-mul-eq dz hd {A} {Rm} {R'} (gchk-sound (gmm l A Rm) (gscM dz R') e))

    op-nil : (dz : ζ) (env : ℕ → Mat F) → meq F l (Z20.opE F I l hn env []) (lit dz (λ _ _ → rz R))
    op-nil dz env i j _ _ = sym (trans (cong (mul (sc dz)) (h-zero R)) (mul-zero (sc dz)))

    -- one more term: N_S' = c·N_T + N_S
    op-g : (dz : ζ) {env : ℕ → Mat F} {t : Z2 × List ℕ} {ts : List (Z2 × List ℕ)} {T Sm S' : GM} →
      meq F l (Z20.prodM F I l hn env (snd t)) (lit dz T) → meq F l (Z20.opE F I l hn env ts) (lit dz Sm) →
      gchk l S' (gaddM (gscM (ofZ R (fst t)) T) Sm) ≡ true → meq F l (Z20.opE F I l hn env (t ∷ ts)) (lit dz S')
    op-g dz {env} {t} {ts} {T} {Sm} {S'} hT hS e =
      mtrans (madd-congr e1 hS) (mtrans (lit-add dz (gscM (ofZ R (fst t)) T) Sm)
        (msym (lit-congr dz {S'} {gaddM (gscM (ofZ R (fst t)) T) Sm} (gchk-sound S' (gaddM (gscM (ofZ R (fst t)) T) Sm) e))))
      where
      e1 : meq F l (Z20.smul F I l hn (zi (fst t)) (Z20.prodM F I l hn env (snd t))) (lit dz (gscM (ofZ R (fst t)) T))
      e1 i j hi hj = trans (cong (mul (zi (fst t))) (hT i j hi hj)) (lit-smul dz (fst t) T i j hi hj)

    -- N_O·N_K = d·N_T, N_K·N_T = d·N_W, and q·N_W = p·N_K: P·O·P = (p/q)·P on data
    scalarB : ζ → List ℕ → GM → GM → GM → GM → ζ → ζ → Bool
    scalarB dz m NK NO NT NW p q = gchk m (gmm m NO NK) (gscM dz NT) && gchk m (gmm m NK NT) (gscM dz NW) && gchk m (gscM q NW) (gscM p NK)

    -- THE QUANTUM VALUE, CHECKED ON DATA: h(q)·⟨ψ|O|ψ⟩ = h(p)·⟨ψ|ψ⟩ in every state ψ of the knowledge
    scalar-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {NK NO NT NW : GM} {p q : ζ} {O : Mat F} → goodB dz l NK ≡ true →
      meq F l O (lit dz NO) → scalarB dz l NK NO NT NW p q ≡ true → {ψ : Vec F} → veq F l (mv F l (lit dz NK) ψ) ψ →
      mul (h R q) (qf l O ψ) ≡ mul (h R p) (ip F l ψ ψ)
    scalar-g dz hd {NK} {NO} {NT} {NW} {p} {q} {O} GK hO e {ψ} hψ with and3 (gchk l (gmm l NO NK) (gscM dz NT)) (gchk l (gmm l NK NT) (gscM dz NW)) (gchk l (gscM q NW) (gscM p NK)) e
    ... | h1 , h2 , h3 =
      trans (cong (mul (h R q)) (qf-congr l O (lit dz NO) ψ hO))
        (Z20.scalar-on F I l hn {lit dz NK} {lit dz NO} {lit dz NW} (good-g dz hd {NK} GK) hW hab hψ)
      where
      e1 : meq F l (matMul F l (lit dz NO) (lit dz NK)) (lit dz NT)
      e1 = lit-mul-eq dz hd {NO} {NK} {NT} (gchk-sound (gmm l NO NK) (gscM dz NT) h1)
      e2 : meq F l (matMul F l (lit dz NK) (lit dz NT)) (lit dz NW)
      e2 = lit-mul-eq dz hd {NK} {NT} {NW} (gchk-sound (gmm l NK NT) (gscM dz NW) h2)
      hW : meq F l (matMul F l (lit dz NK) (matMul F l (lit dz NO) (lit dz NK))) (lit dz NW)
      hW = mtrans (mmul-congr (mrefl (lit dz NK)) e1) e2
      hab : (i j : ℕ) → i ∈ l → j ∈ l → mul (h R q) (lit dz NW i j) ≡ mul (h R p) (lit dz NK i j)
      hab i j hi hj = trans (Z20.mul-left-comm F I l hn (h R q) (sc dz) (h R (NW i j)))
        (trans (cong (mul (sc dz)) (trans (sym (h-mul R q (NW i j)))
                 (trans (gchk-sound (gscM q NW) (gscM p NK) h3 i j hi hj) (h-mul R p (NK i j)))))
          (Z20.mul-left-comm F I l hn (sc dz) (h R p) (h R (NK i j))))

    -- when nothing is settled the knowledge is everything: every ψ is held
    held-all : (dz : ζ) → ¬ (h R dz ≡ zer) → {NK : GM} → gchk l NK (gone dz) ≡ true → (ψ : Vec F) →
      veq F l (mv F l (lit dz NK) ψ) ψ
    held-all dz hd {NK} e ψ i hi =
      trans (mv-congr F l (lit-one dz hd {NK} (gchk-sound NK (gone dz) e)) (λ _ _ → refl) i hi) (Z20.mv-one F I l hn ψ i hi)

    -- ═══ the questions, on data ═══
    -- a Pauli question: 2·N = d·(1 + O)
    pauliB : ζ → List ℕ → GM → GM → Bool
    pauliB dz m N O = goodB dz m N && gchk m (gaddM N N) (gscM dz (gaddM (gone (ro R)) O))

    pauli-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {N O : GM} → pauliB dz l N O ≡ true →
      meq F l (matAdd F (lit dz N) (lit dz N)) (matAdd F (matOne F) (gmat O)) ×
      meq F l (matMul F l (matAdd F (matOne F) (gmat O)) (lit dz N)) (matAdd F (lit dz N) (lit dz N))
    pauli-g dz hd {N} {O} e = eq , Z18.pauli-cert F I l hn (good-g dz hd {N} g1) eq
      where
      g1 : goodB dz l N ≡ true
      g1 = and-l' (goodB dz l N) (gchk l (gaddM N N) (gscM dz (gaddM (gone (ro R)) O))) e
      g2 : gchk l (gaddM N N) (gscM dz (gaddM (gone (ro R)) O)) ≡ true
      g2 = and-r' (goodB dz l N) (gchk l (gaddM N N) (gscM dz (gaddM (gone (ro R)) O))) e
      eq : meq F l (matAdd F (lit dz N) (lit dz N)) (matAdd F (matOne F) (gmat O))
      eq i j hi hj =
        trans (sym (mul-add (sc dz) (h R (N i j)) (h R (N i j))))
          (trans (cong (mul (sc dz)) (trans (sym (h-add R (N i j) (N i j)))
                   (trans (gchk-sound (gaddM N N) (gscM dz (gaddM (gone (ro R)) O)) g2 i j hi hj) (h-mul R dz (radd R (gone (ro R) i j) (O i j))))))
            (trans (sym (mul-assoc (sc dz) (h R dz) _))
              (trans (cong (λ t → mul t (h R (radd R (gone (ro R) i j) (O i j)))) (sc-mul dz hd))
                (trans (one-mul _) (trans (h-add R (gone (ro R) i j) (O i j)) (cong (λ t → add t (h R (O i j))) (h-one-mat i j)))))))

    gcomb : List (GV × GV) → GM
    gcomb [] i j = rz R
    gcomb (vw ∷ ps) i j = radd R (rmul R (fst vw i) (snd vw j)) (gcomb ps i j)

    gpairs : ζ → List (GV × GV) → List (Vec F × Vec F)
    gpairs dz [] = []
    gpairs dz (vw ∷ ps) = (gvec (fst vw) , svec dz (snd vw)) ∷ gpairs dz ps

    -- the document's vectors (data)
    gvecs : List (GV × GV) → List (Vec F)
    gvecs [] = []
    gvecs (vw ∷ ps) = gvec (fst vw) ∷ gvecs ps

    fsts-gpairs : (dz : ζ) (ps : List (GV × GV)) → Z18.fsts F I l hn (gpairs dz ps) ≡ gvecs ps
    fsts-gpairs dz [] = refl
    fsts-gpairs dz (vw ∷ ps) = cong (λ t → gvec (fst vw) ∷ t) (fsts-gpairs dz ps)

    comb-g : (dz : ζ) (ps : List (GV × GV)) (i j : ℕ) → Z18.comb F I l hn (gpairs dz ps) i j ≡ mul (sc dz) (h R (gcomb ps i j))
    comb-g dz [] i j = sym (trans (cong (mul (sc dz)) (h-zero R)) (mul-zero (sc dz)))
    comb-g dz (vw ∷ ps) i j =
      trans (cong (add (mul (h R (fst vw i)) (mul (sc dz) (h R (snd vw j))))) (comb-g dz ps i j))
        (trans (Z18.i10 F I l hn (sc dz) (h R (fst vw i)) (h R (snd vw j)) (h R (gcomb ps i j)))
          (cong (mul (sc dz)) (sym (trans (h-add R (rmul R (fst vw i) (snd vw j)) (gcomb ps i j))
            (cong (λ t → add t (h R (gcomb ps i j))) (h-mul R (fst vw i) (snd vw j)))))))

    gfixB : ζ → List ℕ → GM → List (GV × GV) → Bool
    gfixB dz m N [] = true
    gfixB dz m N (vw ∷ ps) = gvchk m (gmv m N (fst vw)) (λ i → rmul R dz (fst vw i)) && gfixB dz m N ps

    lit-mv : (dz : ζ) → ¬ (h R dz ≡ zer) → {N : GM} {v : GV} → gvchk l (gmv l N v) (λ i → rmul R dz (v i)) ≡ true →
      veq F l (mv F l (lit dz N) (gvec v)) (gvec v)
    lit-mv dz hd {N} {v} e i hi =
      trans ee (trans (S-mul (sc dz) (λ k → h R (rmul R (N i k) (v k))) l)
        (trans (cong (mul (sc dz)) (trans (sym (h-S (λ k → rmul R (N i k) (v k)) l)) (trans hz (h-mul R dz (v i)))))
          (trans (sym (mul-assoc (sc dz) (h R dz) (h R (v i)))) (trans (cong (λ t → mul t (h R (v i))) (sc-mul dz hd)) (one-mul _)))))
      where
      hz : h R (gmv l N v i) ≡ h R (rmul R dz (v i))
      hz = sound R (gmv l N v i) (rmul R dz (v i)) (Q.Cx.C2.allB-sound l (λ i' → eqB R (gmv l N v i') (rmul R dz (v i'))) e i hi)
      ee : S l (λ k → mul (mul (sc dz) (h R (N i k))) (h R (v k))) ≡ S l (λ k → mul (sc dz) (h R (rmul R (N i k) (v k))))
      ee = S-congr _ _ l (λ k _ → trans (mul-assoc (sc dz) (h R (N i k)) (h R (v k))) (cong (mul (sc dz)) (sym (h-mul R (N i k) (v k)))))

    fixed-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {N : GM} (ps : List (GV × GV)) → gfixB dz l N ps ≡ true →
      Z18.FixedFst F I l hn (lit dz N) (gpairs dz ps)
    fixed-g dz hd [] _ = tt
    fixed-g dz hd {N} (vw ∷ ps) e =
      lit-mv dz hd {N} {fst vw} (and-l' (gvchk l (gmv l N (fst vw)) (λ i → rmul R dz (fst vw i))) (gfixB dz l N ps) e) ,
      fixed-g dz hd {N} ps (and-r' (gvchk l (gmv l N (fst vw)) (λ i → rmul R dz (fst vw i))) (gfixB dz l N ps) e)

    -- a subspace question: N a symmetric projection (times d), holds every vector, and N = Σ_t v_t·w_tᵀ on data
    spanB : ζ → List ℕ → GM → List (GV × GV) → Bool
    spanB dz m N ps = goodB dz m N && gfixB dz m N ps && gchk m N (gcomb ps)

    -- A SUBSPACE QUESTION, CHECKED: the matrix is the kernel's projection of the document's vectors
    span-g : (dz : ζ) → ¬ (h R dz ≡ zer) → {N : GM} {ps : List (GV × GV)} → spanB dz l N ps ≡ true →
      meq F l (lit dz N) (projOf F I l hn (gvecs ps))
    span-g dz hd {N} {ps} e with and3 (goodB dz l N) (gfixB dz l N ps) (gchk l N (gcomb ps)) e
    ... | h1 , h2 , h3 = subst (λ t → meq F l (lit dz N) (projOf F I l hn t)) (fsts-gpairs dz ps)
      (Z18.projOf-cert F I l hn (gpairs dz ps) (good-g dz hd {N} h1) (fixed-g dz hd {N} ps h2) hc)
      where
      hc : meq F l (lit dz N) (Z18.comb F I l hn (gpairs dz ps))
      hc i j hi hj = trans (cong (mul (sc dz)) (gchk-sound N (gcomb ps) h3 i j hi hj)) (sym (comb-g dz ps i j))
