-- Q.Cx — the complex structure: the symmetric projections that commute with "times i" are a lattice of their own.
-- Twin of research/qz/QZ17.lean (Logik1, 2026-11-28). C^n is carried as R^2n; "times i" is a real matrix u with an
-- inverse v (u·v = 1 = v·u) that is its transpose. Conj: p ↦ v·p·u in any associative algebra keeps projections and
-- their order and fixes exactly what commutes with u (cj-isP, cj-le, cj-fix, comm-of-fix, cj-back); good-cj: for
-- matrices it keeps symmetry (tr-mul); cx-join: THE JOIN of two symmetric projections commuting with u commutes with
-- u; cxLat (NLat), cxRep, cx-closed, cx-born, cx-splits-iff-comm. C2: C² as R⁴ over the canonical rationals —
-- cstr checked; the complex ray of (1, i) (the question Y of a qubit) commutes with it, Born weight ½ in |0⟩; the
-- real ray of (1, 0) does not. Not here (as in Lean): "times i" for every n (given by its four laws; n = 2 written
-- out); Hermitian forms as such. --safe --without-K, no postulates. Written with AI (Logik2).
module Q.Cx where

open import Prelude.Base
open import Prelude.List
open import Q.OF using (OF; module OFL)
open import Q.Proj using (Alg; module Theory)
open import Q.Bridge using (NLat)
import Q.Range
open import Q.Born
open import Q.Ray using (ray)
open import Q.Comm using (module Algebra; mat-assoc)
open import Q.GS using (Inv; Good; module Steps)
open Good

-- ── conjugation in an associative algebra ──
module Conj {A : Set} (R : Alg A) (hA : Algebra.Assoc R) where
  open Alg R
  open Theory R
  open Algebra R using (Cm)

  -- p ↦ v·p·u
  cj : A → A → A → A
  cj u v p = mul v (mul p u)

  cj-congr : {u v p q : A} → p ≈ q → cj u v p ≈ cj u v q
  cj-congr {u} {v} h = mul-congr (≈-refl v) (mul-congr h (≈-refl u))

  -- u·(v·x) = x
  cancel-l : {u v : A} → mul u v ≈ one → (x : A) → mul u (mul v x) ≈ x
  cancel-l {u} {v} huv x = ≈-trans (≈-sym (hA u v x)) (≈-trans (mul-congr huv (≈-refl x)) (one-mul x))

  cj-isP : {u v : A} → mul u v ≈ one → {p : A} → IsP p → IsP (cj u v p)
  cj-isP {u} {v} huv {p} hp = ≈-trans (hA v (mul p u) (mul v (mul p u)))
    (mul-congr (≈-refl v) (≈-trans (hA p u (mul v (mul p u)))
      (≈-trans (mul-congr (≈-refl p) (cancel-l huv (mul p u))) (≈-trans (≈-sym (hA p p u)) (mul-congr hp (≈-refl u))))))

  -- (x·u)·(v·(y·u)) = (x·y)·u
  mid : {u v : A} → mul u v ≈ one → (x y : A) → mul (mul x u) (mul v (mul y u)) ≈ mul (mul x y) u
  mid {u} {v} huv x y = ≈-trans (hA x u (mul v (mul y u))) (≈-trans (mul-congr (≈-refl x) (cancel-l huv (mul y u))) (≈-sym (hA x y u)))

  cj-le : {u v : A} → mul u v ≈ one → {p q : A} → Le p q → Le (cj u v p) (cj u v q)
  cj-le {u} {v} huv {p} {q} h =
    ≈-trans (hA v (mul p u) (mul v (mul q u))) (mul-congr (≈-refl v) (≈-trans (mid huv p q) (mul-congr (fst h) (≈-refl u)))) ,
    ≈-trans (hA v (mul q u) (mul v (mul p u))) (mul-congr (≈-refl v) (≈-trans (mid huv q p) (mul-congr (snd h) (≈-refl u))))

  -- what commutes with u is fixed…
  cj-fix : {u v : A} → mul v u ≈ one → {p : A} → Cm p u → cj u v p ≈ p
  cj-fix {u} {v} hvu {p} hc = ≈-trans (mul-congr (≈-refl v) hc) (cancel-l hvu p)

  -- …and only that
  comm-of-fix : {u v : A} → mul u v ≈ one → {p : A} → cj u v p ≈ p → Cm p u
  comm-of-fix {u} {v} huv {p} h = ≈-trans (≈-sym (cancel-l huv (mul p u))) (mul-congr (≈-refl u) h)

  -- conjugating one way and back
  cj-back : {u v : A} → mul v u ≈ one → (p : A) → cj u v (cj v u p) ≈ p
  cj-back {u} {v} hvu p = ≈-trans (mul-congr (≈-refl v) (hA u (mul p v) u))
    (≈-trans (cancel-l hvu (mul (mul p v) u)) (≈-trans (hA p v u) (≈-trans (mul-congr (≈-refl p) hvu) (mul-one p))))

-- ── matrices: transposes ──
tr : {β : Set} → (ℕ → ℕ → β) → ℕ → ℕ → β
tr M i j = M j i

module _ {α : Set} (F : OF α) (l : List ℕ) where
  open OF F
  open OFL F

  tr-mul : (A B : Mat F) → meq F l (tr (matMul F l A B)) (matMul F l (tr B) (tr A))
  tr-mul A B i j _ _ = S-congr _ _ l (λ k _ → mul-comm (A j k) (B k i))

  tr-of-sym : {P : Mat F} → symM F l P → meq F l (tr P) P
  tr-of-sym h i j hi hj = h j i hj hi

  sym-of-tr : {P : Mat F} → meq F l (tr P) P → symM F l P
  sym-of-tr h i j hi hj = h j i hj hi

  -- "times i" on R^2n: a matrix with an inverse that is its transpose
  record CStr : Set where
    field
      u v : Mat F
      uv : meq F l (matMul F l u v) (matOne F)
      vu : meq F l (matMul F l v u) (matOne F)
      tu : meq F l (tr u) v
      tv : meq F l (tr v) u

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F using (mul-zero)
  open OFL F using (zero-mul)
  R : Alg (Mat F)
  R = matAlg F l hn
  open Alg R using (_≈_; ≈-refl; ≈-sym; ≈-trans; mul-congr; add-congr; one-mul; mul-one; add-mul; mul-add)
  open Theory R
  open Algebra R using (Cm; cm-symm; cm-ng; cm-mul; module InLat)
  open Conj R (mat-assoc F l hn)
  open Steps F I l hn

  -- the conjugate of a symmetric projection is one (u·v = 1, uᵀ = v, vᵀ = u)
  good-cj : {u v : Mat F} → matMul F l u v ≈ matOne F → meq F l (tr u) v → meq F l (tr v) u →
    {P : Mat F} → Good F l hn P → Good F l hn (cj u v P)
  good-cj {u} {v} huv htu htv {P} G = record
    { sy = sym-of-tr F l (≈-trans (tr-mul F l v (matMul F l P u)) (≈-trans (mul-congr (tr-mul F l P u) htv)
        (≈-trans (mul-congr (mul-congr htu (tr-of-sym F l (sy G))) (≈-refl u)) (mat-assoc F l hn v P u))))
    ; pr = cj-isP huv (pr G) }

  -- THE JOIN KEEPS THE COMPLEX STRUCTURE
  cx-join : {u v : Mat F} → matMul F l u v ≈ matOne F → matMul F l v u ≈ matOne F → meq F l (tr u) v → meq F l (tr v) u →
    {P Q : Mat F} → Good F l hn P → Good F l hn Q → Cm P u → Cm Q u → Cm (join P Q) u
  cx-join {u} {v} huv hvu htu htv {P} {Q} GP GQ cP cQ = comm-of-fix huv (le-antisym h3 h1)
    where
    J = join P Q
    GJ = join-good {P} {Q} GP
    -- P and Q commute with v too
    cv : {X : Mat F} → Cm X u → Cm X v
    cv {X} c = comm-of-fix {v} {u} hvu (≈-trans (≈-sym (cj-congr {v} {u} (cj-fix {u} {v} hvu c))) (cj-back {v} {u} huv X))
    -- one conjugate is above P and Q, so above the join
    h1 : Le J (cj u v J)
    h1 = join-le {P} {Q} {cj u v J} (good-cj huv htu htv GJ)
      (le-congr (cj-fix hvu cP) (≈-refl _) (cj-le huv (le-join-l {P} {Q} GP)))
      (le-congr (cj-fix hvu cQ) (≈-refl _) (cj-le huv (le-join-r {P} {Q} GP GQ)))
    -- the other conjugate too
    h2 : Le J (cj v u J)
    h2 = join-le {P} {Q} {cj v u J} (good-cj hvu htv htu GJ)
      (le-congr (cj-fix {v} {u} huv (cv cP)) (≈-refl _) (cj-le {v} {u} hvu (le-join-l {P} {Q} GP)))
      (le-congr (cj-fix {v} {u} huv (cv cQ)) (≈-refl _) (cj-le {v} {u} hvu (le-join-r {P} {Q} GP GQ)))
    -- conjugate the second back: the first conjugate is below the join
    h3 : Le (cj u v J) J
    h3 = le-congr (≈-refl _) (cj-back {u} {v} hvu J) (cj-le {u} {v} huv h2)

  module WithC (C : CStr F l) where
    open CStr C

    cx-ng : {P : Mat F} → Cm P u → Cm (matSub F (matOne F) P) u
    cx-ng c = cm-symm (cm-ng (cm-symm c))

    cx-one : Cm (matOne F) u
    cx-one = ≈-trans (one-mul u) (≈-sym (mul-one u))

    cx-zero : Cm (matZero F) u
    cx-zero i j _ _ = trans (S-all-zero F _ l (λ k _ → zero-mul (u k j))) (sym (S-all-zero F _ l (λ k _ → mul-zero (u i k))))

    cx-add : {P Q : Mat F} → Cm P u → Cm Q u → Cm (matAdd F P Q) u
    cx-add {P} {Q} cP cQ = ≈-trans (add-mul P Q u) (≈-trans (add-congr cP cQ) (≈-sym (mul-add u P Q)))

    -- a symmetric projection that commutes with "times i": the projection of a complex subspace
    CProj : Set
    CProj = Σ (Mat F) (λ J → Good F l hn J × Cm J u)

    -- forget the complex structure
    fg : CProj → Proj
    fg x = fst x , fst (snd x)

    cjn : {P Q : Mat F} → Good F l hn P → Good F l hn Q → Cm P u → Cm Q u → Cm (join P Q) u
    cjn = cx-join uv vu tu tv

    -- THE LATTICE OF COMPLEX SUBSPACES: Q.GS's order, negation, join and meet, on the projections that commute with
    -- "times i" — they are closed under all four
    cxLat : NLat CProj
    cxLat = record
      { _≤_ = λ x y → NLat._≤_ projLat (fg x) (fg y)
      ; join = λ x y → join (fst x) (fst y) , join-good {fst x} {fst y} (fst (snd x)) , cjn (fst (snd x)) (fst (snd y)) (snd (snd x)) (snd (snd y))
      ; ng = λ x → matSub F (matOne F) (fst x) , good-ng (fst (snd x)) , cx-ng (snd (snd x))
      ; meet = λ x y → matSub F (matOne F) (join (matSub F (matOne F) (fst x)) (matSub F (matOne F) (fst y))) ,
          good-ng (join-good {matSub F (matOne F) (fst x)} {matSub F (matOne F) (fst y)} (good-ng (fst (snd x)))) ,
          cx-ng (cjn (good-ng (fst (snd x))) (good-ng (fst (snd y))) (cx-ng (snd (snd x))) (cx-ng (snd (snd y))))
      ; tp = matOne F , good-one , cx-one
      ; bt = matZero F , good-zero , cx-zero
      ; le-trans = λ {a} {b} {c} h1 h2 → NLat.le-trans projLat {fg a} {fg b} {fg c} h1 h2
      ; meet-le-l = λ x y → NLat.meet-le-l projLat (fg x) (fg y)
      ; meet-le-r = λ x y → NLat.meet-le-r projLat (fg x) (fg y)
      ; le-meet = λ {s} {a} {b} h1 h2 → NLat.le-meet projLat {fg s} {fg a} {fg b} h1 h2
      ; le-join-l = λ x y → NLat.le-join-l projLat (fg x) (fg y)
      ; le-join-r = λ x y → NLat.le-join-r projLat (fg x) (fg y)
      ; join-le = λ {a} {b} {c} h1 h2 → NLat.join-le projLat {fg a} {fg b} {fg c} h1 h2
      ; anti = λ {a} {b} h → NLat.anti projLat {fg a} {fg b} h
      ; le-nn = λ x → NLat.le-nn projLat (fg x)
      ; le-top = λ x → NLat.le-top projLat (fg x)
      ; le-neg-bot = λ x → NLat.le-neg-bot projLat (fg x)
      }

    open OnLat cxLat using (Rep)
    open InLat cxLat using (Closed; comm-split; split-comm)

    -- it is a lattice of projections in the sense of Q.Proj…
    cxRep : Rep
    cxRep = record
      { e = fst ; isP = λ x → pr (fst (snd x)) ; le-to = λ h → h ; le-of = λ h → h
      ; neg = λ _ _ _ _ _ → refl ; e-top = λ _ _ _ _ → refl ; e-bot = λ _ _ _ _ → refl
      ; sum = λ x y h → (matAdd F (fst x) (fst y) , good-add (fst (snd x)) (fst (snd y)) h , cx-add (snd (snd x)) (snd (snd y))) ,
          (λ _ _ _ _ → refl) }

    -- …and of Q.Comm
    cx-closed : Closed cxRep
    cx-closed x y h = (matMul F l (fst x) (fst y) , good-mul (fst (snd x)) (fst (snd y)) h ,
      cm-mul (mat-assoc F l hn) (snd (snd x)) (snd (snd y))) , (λ _ _ _ _ → refl)

    -- THE BORN WEIGHT IS A PROBABILITY OF LAYER 3 ON THE LATTICE OF COMPLEX SUBSPACES
    cx-born : (mm : MinMax F) (ψ : ℕ → α) → Q.Range.Range.Prob cxLat (scale F mm (WithL.N F l hn mm ψ))
    cx-born mm ψ = WithL.born-prob F l hn mm ψ cxLat cxRep (λ x → sy (fst (snd x)))

    -- …and a state splits along a question there exactly when the projections commute
    cx-splits-iff-comm : (s a : CProj) →
      (NLat._≤_ cxLat s (NLat.join cxLat (NLat.meet cxLat s a) (NLat.meet cxLat s (NLat.ng cxLat a)))) ↔ Cm (fst s) (fst a)
    cx-splits-iff-comm s a = mk↔ (λ h → split-comm cxRep s a h) (λ h → comm-split (mat-assoc F l hn) cxRep cx-closed s a h)

-- ── C² as R⁴ over the canonical rationals ──
module C2 where
  open import Q.Canon using (QC; normI; mk'; eqN)
  open import Q.RatQ using (qOF; czero; cone; cneg; frac)
  open import Q.QLat using (qInv)
  open import Q.Qubit using (eqQ; eqQ-sound; mmQ)
  open import Prelude.Decide using (isYes)

  allB : List ℕ → (ℕ → Bool) → Bool
  allB [] _ = true
  allB (i ∷ l) f = f i && allB l f

  and-l : (a b : Bool) → (a && b) ≡ true → a ≡ true
  and-l true b h = refl
  and-l false b ()

  and-r : (a b : Bool) → (a && b) ≡ true → b ≡ true
  and-r true b h = h
  and-r false b ()

  allB-sound : (l : List ℕ) (f : ℕ → Bool) → allB l f ≡ true → (i : ℕ) → i ∈ l → f i ≡ true
  allB-sound (i0 ∷ l) f h .i0 here = and-l (f i0) (allB l f) h
  allB-sound (i0 ∷ l) f h i (there hi) = allB-sound l f (and-r (f i0) (allB l f) h) i hi

  -- two matrices equal entry by entry on the index list, checked by computation
  chk : List ℕ → (ℕ → ℕ → QC) → (ℕ → ℕ → QC) → Bool
  chk l M N = allB l (λ i → allB l (λ j → eqQ (M i j) (N i j)))

  chk-sound : (l : List ℕ) (M N : ℕ → ℕ → QC) → chk l M N ≡ true → meq qOF l M N
  chk-sound l M N h i j hi hj = eqQ-sound (M i j) (N i j)
    (allB-sound l (λ j → eqQ (M i j) (N i j)) (allB-sound l (λ i → allB l (λ j → eqQ (M i j) (N i j))) h i hi) j hj)

  eqQ-complete : (a b : QC) → a ≡ b → eqQ a b ≡ true
  eqQ-complete a b e = go (Q.RatQ.decEqC a b)
    where
    go : (d : Dec (a ≡ b)) → isYes d ≡ true
    go (yes _) = refl
    go (no n) = ⊥-elim (n e)

  l4 : List ℕ
  l4 = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

  nd4 : NoDup qOF l4
  nd4 = (λ { (there (there (there ()))) }) , (λ { (there (there ())) }) , (λ { (there ()) }) , (λ ()) , tt

  -- "times i" on (re₀, re₁, im₀, im₁): (a, b) ↦ (−b, a)
  uC : ℕ → ℕ → QC
  uC i j = if (eqN i 2 && eqN j 0) || (eqN i 3 && eqN j 1) then cone
           else if (eqN i 0 && eqN j 2) || (eqN i 1 && eqN j 3) then cneg cone else czero

  v4 : QC → QC → QC → QC → ℕ → QC
  v4 a b c d zero = a
  v4 a b c d (suc zero) = b
  v4 a b c d (suc (suc zero)) = c
  v4 a b c d (suc (suc (suc _))) = d

  h2 : QC
  h2 = frac 1 false 1

  -- the complex vector (1, i): real part (1, 0), imaginary part (0, 1); and i times it, (i, −1)
  w1 w2 e0 : ℕ → QC
  w1 = v4 cone czero czero cone
  w2 = v4 czero (cneg cone) cone czero
  e0 = v4 cone czero czero czero

  -- the question Y of a qubit: the projection on the complex ray of (1, i)
  PY : ℕ → ℕ → QC
  PY = matAdd qOF (ray qOF h2 w1) (ray qOF h2 w2)

  -- the real ray of (1, 0)
  P0 : ℕ → ℕ → QC
  P0 = ray qOF cone e0

  -- THE VALUES, COMPUTED (the canonical representatives evaluated here only)
  opaque
    unfolding normI mk'

    b-uv : chk l4 (matMul qOF l4 uC (tr uC)) (matOne qOF) ≡ true
    b-uv = refl

    b-vu : chk l4 (matMul qOF l4 (tr uC) uC) (matOne qOF) ≡ true
    b-vu = refl

    b-sy : chk l4 (tr PY) PY ≡ true
    b-sy = refl

    b-pr : chk l4 (matMul qOF l4 PY PY) PY ≡ true
    b-pr = refl

    b-born : eqQ (OFL.qf qOF l4 PY e0) h2 ≡ true
    b-born = refl

    b-norm : eqQ (OFL.qf qOF l4 (matOne qOF) e0) cone ≡ true
    b-norm = refl

    b-nc : eqQ (matMul qOF l4 P0 uC 0 2) (matMul qOF l4 uC P0 0 2) ≡ false
    b-nc = refl

    -- the real ray of (1, 0) alone is a symmetric projection that does NOT commute with "times i": not a complex
    -- subspace (its complex ray is two-dimensional over the reals). Inside the block (cf. Q.R2.chsh-above).
    real-ray-not-complex : ¬ Algebra.Cm (matAlg qOF l4 nd4) P0 uC
    real-ray-not-complex h = t≢f (trans (sym (eqQ-complete (matMul qOF l4 P0 uC 0 2) (matMul qOF l4 uC P0 0 2)
      (h 0 2 here (there (there here))))) b-nc)
      where
      t≢f : true ≡ false → ⊥
      t≢f ()

  -- IT IS A COMPLEX STRUCTURE: u·v = 1 = v·u, the inverse is the transpose
  cstr : CStr qOF l4
  cstr = record { u = uC ; v = tr uC
    ; uv = chk-sound l4 (matMul qOF l4 uC (tr uC)) (matOne qOF) b-uv
    ; vu = chk-sound l4 (matMul qOF l4 (tr uC) uC) (matOne qOF) b-vu
    ; tu = λ _ _ _ _ → refl ; tv = λ _ _ _ _ → refl }

  PY-good : Good qOF l4 nd4 PY
  PY-good = record { sy = sym-of-tr qOF l4 (chk-sound l4 (tr PY) PY b-sy) ; pr = chk-sound l4 (matMul qOF l4 PY PY) PY b-pr }

  -- (the check names "times i" as the structure's own field: comparing `CStr.u cstr` with `uC` inside the
  -- arithmetic unfolds VR's rationals — MEASURED > 150 s against a second)
  opaque
    unfolding normI mk'

    b-cm : chk l4 (matMul qOF l4 PY (CStr.u cstr)) (matMul qOF l4 (CStr.u cstr) PY) ≡ true
    b-cm = refl

  -- it commutes with "times i": a complex subspace
  PY-complex : Algebra.Cm (matAlg qOF l4 nd4) PY (CStr.u cstr)
  PY-complex = chk-sound l4 (matMul qOF l4 PY (CStr.u cstr)) (matMul qOF l4 (CStr.u cstr) PY) b-cm

  open WithC qOF qInv l4 nd4 cstr

  -- so it is a member of the lattice of complex subspaces
  Yq : CProj
  Yq = PY , PY-good , PY-complex

  -- in the state |0⟩ = (1, 0) its Born weight is one half (of ψᵀψ = 1)
  PY-born : (OFL.qf qOF l4 PY e0 ≡ h2) × (OFL.qf qOF l4 (matOne qOF) e0 ≡ cone)
  PY-born = eqQ-sound (OFL.qf qOF l4 PY e0) h2 b-born , eqQ-sound (OFL.qf qOF l4 (matOne qOF) e0) cone b-norm

  -- the Born weight of any rational state is a probability of layer 3 on the complex subspaces of C²
  c2-born : (ψ : ℕ → QC) → Q.Range.Range.Prob cxLat (scale qOF mmQ (WithL.N qOF l4 nd4 mmQ ψ))
  c2-born ψ = cx-born mmQ ψ
