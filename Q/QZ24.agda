-- Q.QZ24 — a RECORD of measurements made one after another: its weight, and when it cannot happen. Twin of
-- ../ZTL/lean/QZ24.lean (Logik1, 2026-11-29). A record X₁, …, X_m (each a question's projection or its complement) has
-- in a state ψ the weight ⟨X_m⋯X₁ψ, X_m⋯X₁ψ⟩. weight-sand: it is ψᵀ(X₁⋯X_m X_m⋯X₁)ψ for ANY m (the earliest question
-- is the outer one); push-chain: on the states Bᵀc of a knowledge the carried state is (B·X₁⋯X_m)ᵀc; impossible: a
-- zero chain gives weight 0 in EVERY state of the knowledge; prefix-zero: one zero prefix settles every continuation;
-- possible: an entry of the chain ≠ 0 gives a state of weight ≠ 0. On integer data (Q.QZ18): step-z, the tree of
-- records (tree-sound, verdict-tree), one checked record (path-sound, possible-path), recM-no. The meaning of the
-- weight (the Lüders update) is the definition push - proved is what follows from it. --safe --without-K, no
-- postulates. Written with AI (Logik2).
module Q.QZ24 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Born
open import Q.GS
open import Q.Ray using (ip)
open import Q.Cx using (tr)
import Q.Cx
import Q.QZ18 as Z18
open Z18 using (Z2; ZM; ZEq; zeq; zeqB; zeqB-complete; zmm; zcomp; ztr; zchk; zchk-sound; memB)
import Q.QZ20 as Z20

-- ═══ Booleans ═══
t≢f : true ≡ false → ⊥
t≢f ()

band2 : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
band2 true true _ = refl , refl
band2 true false ()
band2 false _ ()

band3 : (a b c : Bool) → (a && (b && c)) ≡ true → (a ≡ true) × ((b ≡ true) × (c ≡ true))
band3 true true true _ = refl , (refl , refl)
band3 true true false ()
band3 true false _ ()
band3 false _ _ ()

band4 : (a b c e : Bool) → (a && (b && (c && e))) ≡ true → (a ≡ true) × ((b ≡ true) × ((c ≡ true) × (e ≡ true)))
band4 true true true true _ = refl , (refl , (refl , refl))
band4 true true true false ()
band4 true true false _ ()
band4 true false _ _ ()
band4 false _ _ _ ()

-- the matrix of an outcome: yes → M, no → its complement
zpick : Bool → ZM → ZM → ZM
zpick true x y = x
zpick false x y = y

zzero : ZM
zzero _ _ = (0 , 0)

-- every question's matrix and its complement are symmetric (checked on integers)
symsB : List ℕ → ℕ → List ZM → Bool
symsB l d [] = true
symsB l d (M ∷ Ms) = zchk l (ztr M) M && (zchk l (ztr (zcomp d M)) (zcomp d M) && symsB l d Ms)

-- every record of k outcomes has p (walked on Booleans - no matrix is touched)
allrec : ℕ → (List Bool → Bool) → Bool
allrec zero p = p []
allrec (suc k) p = allrec k (λ r → p (true ∷ r)) && allrec k (λ r → p (false ∷ r))

allrec-sound : (k : ℕ) (p : List Bool → Bool) → allrec k p ≡ true → (h : List Bool) → length h ≡ k → p h ≡ true
allrec-sound zero p hc [] _ = hc
allrec-sound zero p hc (_ ∷ _) ()
allrec-sound (suc k) p hc [] ()
allrec-sound (suc k) p hc (true ∷ h) hl =
  allrec-sound k (λ r → p (true ∷ r)) (fst (band2 (allrec k (λ r → p (true ∷ r))) (allrec k (λ r → p (false ∷ r))) hc)) h (suc-inj hl)
allrec-sound (suc k) p hc (false ∷ h) hl =
  allrec-sound k (λ r → p (false ∷ r)) (snd (band2 (allrec k (λ r → p (true ∷ r))) (allrec k (λ r → p (false ∷ r))) hc)) h (suc-inj hl)

-- THE TREE OF RECORDS: tzero - the chain so far is zero; tskip - every record below has the property; tleaf - a whole
-- record not shown impossible; tnode Ny ty Nn tn - the chain after the next question answered yes / no
data Tree : Set where
  tzero tskip tleaf : Tree
  tnode : ZM → Tree → ZM → Tree → Tree

treeB : List ℕ → ℕ → Tree → (List Bool → Bool) → ZM → List ZM → Bool
treeB l d tzero p N Ms = zchk l N zzero
treeB l d tskip p N Ms = allrec (length Ms) p
treeB l d tleaf p N [] = p []
treeB l d tleaf p N (_ ∷ _) = false
treeB l d (tnode Ny ty Nn tn) p N [] = false
treeB l d (tnode Ny ty Nn tn) p N (M ∷ Ms) = zchk l (zmm l N M) Ny && (zchk l (zmm l N (zcomp d M)) Nn &&
  (treeB l d ty (λ r → p (true ∷ r)) Ny Ms && treeB l d tn (λ r → p (false ∷ r)) Nn Ms))

-- ONE RECORD, its chain checked step by step
pathB : List ℕ → ℕ → ZM → List ZM → List Bool → List ZM → Bool
pathB l d N [] [] [] = true
pathB l d N [] [] (_ ∷ _) = false
pathB l d N [] (_ ∷ _) Ns = false
pathB l d N (M ∷ Ms) [] Ns = false
pathB l d N (M ∷ Ms) (b ∷ h) [] = false
pathB l d N (M ∷ Ms) (b ∷ h) (N1 ∷ Ns) = zchk l (zmm l N (zpick b M (zcomp d M))) N1 && pathB l d N1 Ms h Ns

plast : ZM → List ZM → ZM
plast N [] = N
plast _ (N1 ∷ Ns) = plast N1 Ns

-- an index is in the list, as a computation
mem-of : {a : ℕ} (l : List ℕ) → memB a l ≡ true → a ∈ l
mem-of l h = Z20.memB-true l h

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F

  -- ═══ the record over any ordered field ═══
  chain : Mat F → List (Mat F) → Mat F
  chain B [] = B
  chain B (X ∷ Xs) = chain (matMul F l B X) Xs

  push : List (Mat F) → Vec F → Vec F
  push [] ψ = ψ
  push (X ∷ Xs) ψ = push Xs (mv F l X ψ)

  sand : List (Mat F) → Mat F
  sand [] = matOne F
  sand (X ∷ Xs) = matMul F l (matMul F l X (sand Xs)) X

  weight : List (Mat F) → Vec F → α
  weight Xs ψ = ip F l (push Xs ψ) (push Xs ψ)

  AllSym : List (Mat F) → Set
  AllSym [] = ⊤
  AllSym (X ∷ Xs) = symM F l X × AllSym Xs

  push-congr : (Xs : List (Mat F)) {u v : Vec F} → veq F l u v → veq F l (push Xs u) (push Xs v)
  push-congr [] h = h
  push-congr (X ∷ Xs) {u} {v} h = push-congr Xs {mv F l X u} {mv F l X v} (mv-congr F l {X} {X} {u} {v} (λ _ _ _ _ → refl) h)

  weight-nonneg : (Xs : List (Mat F)) (ψ : Vec F) → le zer (weight Xs ψ)
  weight-nonneg Xs ψ = S-nonneg (λ i → mul (push Xs ψ i) (push Xs ψ i)) l (λ i _ → sq-nonneg (push Xs ψ i))

  -- THE WEIGHT IS THE SANDWICH: ⟨X_m⋯X₁ψ, X_m⋯X₁ψ⟩ = ψᵀ·(X₁⋯X_m X_m⋯X₁)·ψ
  weight-sand : (Xs : List (Mat F)) → AllSym Xs → (ψ : Vec F) → weight Xs ψ ≡ qf l (sand Xs) ψ
  weight-sand [] _ ψ = sym (trans (Z20.qf-ip F I l hn (matOne F) ψ)
    (ip-congr F l {ψ} {ψ} {mv F l (matOne F) ψ} {ψ} (λ _ _ → refl) (Z20.mv-one F I l hn ψ)))
  weight-sand (X ∷ Xs) (hX , hs) ψ =
    trans (weight-sand Xs hs (mv F l X ψ))
      (trans (Z20.qf-ip F I l hn (sand Xs) (mv F l X ψ))
        (trans (ip-mv-sym F l {X} hX ψ (mv F l (sand Xs) (mv F l X ψ)))
          (sym (trans (Z20.qf-ip F I l hn (sand (X ∷ Xs)) ψ)
            (ip-congr F l {ψ} {ψ} {mv F l (sand (X ∷ Xs)) ψ} {mv F l X (mv F l (sand Xs) (mv F l X ψ))} (λ _ _ → refl) e)))))
    where
    e : veq F l (mv F l (sand (X ∷ Xs)) ψ) (mv F l X (mv F l (sand Xs) (mv F l X ψ)))
    e i _ = trans (mv-mul F l (matMul F l X (sand Xs)) X ψ i) (mv-mul F l X (sand Xs) (mv F l X ψ) i)

  -- on the knowledge spanned by the rows of B the carried state is the chain's: X_m⋯X₁(Bᵀc) = (B·X₁⋯X_m)ᵀc
  push-chain : (Xs : List (Mat F)) → AllSym Xs → (B : Mat F) (c : Vec F) →
    veq F l (push Xs (mv F l (tr B) c)) (mv F l (tr (chain B Xs)) c)
  push-chain [] _ B c i _ = refl
  push-chain (X ∷ Xs) (hX , hs) B c i hi =
    trans (push-congr Xs {mv F l X (mv F l (tr B) c)} {mv F l (tr (matMul F l B X)) c} e i hi)
      (push-chain Xs hs (matMul F l B X) c i hi)
    where
    m : meq F l (matMul F l X (tr B)) (tr (matMul F l B X))
    m a b ha hb = sym (trans (Q.Cx.tr-mul F l B X a b ha hb)
      (S-congr _ _ l (λ k hk → cong (λ t → mul t (tr B k b)) (Q.Cx.tr-of-sym F l {X} hX a k ha hk))))
    e : veq F l (mv F l X (mv F l (tr B) c)) (mv F l (tr (matMul F l B X)) c)
    e j hj = trans (sym (mv-mul F l X (tr B) c j))
      (mv-congr F l {matMul F l X (tr B)} {tr (matMul F l B X)} {c} {c} m (λ _ _ → refl) j hj)

  -- THE RECORD CANNOT HAPPEN: a zero chain gives weight zero in every state of the knowledge
  impossible : {Xs : List (Mat F)} → AllSym Xs → {B : Mat F} → meq F l (chain B Xs) (matZero F) → (c : Vec F) →
    weight Xs (mv F l (tr B) c) ≡ zer
  impossible {Xs} hs {B} h c = ip-zero-l F l {push Xs (mv F l (tr B) c)} z (push Xs (mv F l (tr B) c))
    where
    z : veq F l (push Xs (mv F l (tr B) c)) (vzero F)
    z i hi = trans (push-chain Xs hs B c i hi) (S-all-zero F (λ k → mul (chain B Xs k i) (c k)) l
      (λ k hk → trans (cong (λ t → mul t (c k)) (h k i hk hi)) (zero-mul (c k))))

  chain-congr : (Xs : List (Mat F)) {B B' : Mat F} → meq F l B B' → meq F l (chain B Xs) (chain B' Xs)
  chain-congr [] h = h
  chain-congr (X ∷ Xs) {B} {B'} h = chain-congr Xs {matMul F l B X} {matMul F l B' X}
    (λ i j hi _ → S-congr _ _ l (λ k hk → cong (λ t → mul t (X k j)) (h i k hi hk)))

  chain-app : (Xs Ys : List (Mat F)) (B : Mat F) → chain B (Xs ++ Ys) ≡ chain (chain B Xs) Ys
  chain-app [] Ys B = refl
  chain-app (X ∷ Xs) Ys B = chain-app Xs Ys (matMul F l B X)

  chain-zero : (Ys : List (Mat F)) {Z : Mat F} → meq F l Z (matZero F) → meq F l (chain Z Ys) (matZero F)
  chain-zero [] h = h
  chain-zero (Y ∷ Ys) {Z} h = chain-zero Ys {matMul F l Z Y}
    (λ i j hi _ → S-all-zero F (λ k → mul (Z i k) (Y k j)) l (λ k hk → trans (cong (λ t → mul t (Y k j)) (h i k hi hk)) (zero-mul (Y k j))))

  -- A ZERO PREFIX: whatever is measured after it, the record stays impossible
  prefix-zero : {Xs : List (Mat F)} {B : Mat F} → meq F l (chain B Xs) (matZero F) → (Ys : List (Mat F)) →
    meq F l (chain B (Xs ++ Ys)) (matZero F)
  prefix-zero {Xs} {B} h Ys = subst (λ M → meq F l M (matZero F)) (sym (chain-app Xs Ys B)) (chain-zero Ys {chain B Xs} h)

  -- THE RECORD CAN HAPPEN: an entry of the chain that is not zero gives a state of the knowledge of weight ≠ 0
  possible : {Xs : List (Mat F)} → AllSym Xs → {B : Mat F} {i j : ℕ} → i ∈ l → j ∈ l → ¬ (chain B Xs i j ≡ zer) →
    ¬ (weight Xs (mv F l (tr B) (λ k → δ F k i)) ≡ zer)
  possible {Xs} hs {B} {i} {j} hi hj h w =
    h (trans (sym d) (trans (sym (push-chain Xs hs B e j hj)) (zero-of-ip-self F (push Xs (mv F l (tr B) e)) l w j hj)))
    where
    e : Vec F
    e k = δ F k i
    d : mv F l (tr (chain B Xs)) e j ≡ chain B Xs i j
    d = S-delta F (λ k → chain B Xs k j) i l hn hi

  -- ═══ on data: the integer matrices of Q.QZ18 ═══
  zi : Z2 → α
  zi = Z18.zi F I l hn

  mlc : (a b c : α) → mul a (mul b c) ≡ mul b (mul a c)
  mlc = Z20.mul-left-comm F I l hn

  -- (s)·N: an integer matrix under a scalar (Q.QZ18.lit d N is slit (sc d) N)
  slit : α → ZM → Mat F
  slit s N i j = mul s (zi (N i j))

  slit-zero : (s : α) {N : ZM} → ZEq l N zzero → meq F l (slit s N) (matZero F)
  slit-zero s {N} h i j hi hj =
    trans (cong (mul s) (trans (Z18.zi-congr F I l hn (N i j) (0 , 0) (h i j hi hj)) (Z18.zi-zero F I l hn))) (mul-zero s)

  r4 : (s t a b : α) → mul (mul s a) (mul t b) ≡ mul (mul s t) (mul a b)
  r4 s t a b = trans (mul-assoc s a (mul t b)) (trans (cong (mul s) (mlc a t b)) (sym (mul-assoc s t (mul a b))))

  mul-slit : (s t : α) (A B : ZM) → meq F l (matMul F l (slit s A) (slit t B)) (slit (mul s t) (zmm l A B))
  mul-slit s t A B i j _ _ =
    trans (S-congr _ (λ k → mul (mul s t) (zi (Z18.zmul (A i k) (B k j)))) l
        (λ k _ → trans (r4 s t (zi (A i k)) (zi (B k j))) (cong (mul (mul s t)) (sym (Z18.zi-mul F I l hn (A i k) (B k j))))))
      (trans (S-mul (mul s t) (λ k → zi (Z18.zmul (A i k) (B k j))) l)
        (cong (mul (mul s t)) (sym (Z18.zi-S F I l hn (λ k → Z18.zmul (A i k) (B k j)) l))))

  -- ONE STEP, CHECKED ON INTEGERS: N·M = N₁ gives (s·N)·(t·M) = (s·t)·N₁
  step-z : (s t : α) {N M N1 : ZM} → zchk l (zmm l N M) N1 ≡ true →
    meq F l (matMul F l (slit s N) (slit t M)) (slit (mul s t) N1)
  step-z s t {N} {M} {N1} h i j hi hj = trans (mul-slit s t N M i j hi hj)
    (cong (mul (mul s t)) (Z18.zi-congr F I l hn (zmm l N M i j) (N1 i j) (zchk-sound {l} (zmm l N M) N1 h i j hi hj)))

  -- the matrices of a record on data: for each question M (yes) or d·1 − M (no)
  recM : ℕ → α → List ZM → List Bool → List (Mat F)
  recM d t [] _ = []
  recM d t (M ∷ Ms) [] = []
  recM d t (M ∷ Ms) (b ∷ h) = slit t (zpick b M (zcomp d M)) ∷ recM d t Ms h

  slit-sym : (t : α) {M : ZM} → zchk l (ztr M) M ≡ true → symM F l (slit t M)
  slit-sym t {M} h i j hi hj = cong (mul t) (Z18.zi-congr F I l hn (M i j) (M j i) (zchk-sound {l} (ztr M) M h j i hj hi))

  recM-sym : (d : ℕ) (t : α) (Ms : List ZM) → symsB l d Ms ≡ true → (h : List Bool) → AllSym (recM d t Ms h)
  recM-sym d t [] _ h = tt
  recM-sym d t (M ∷ Ms) _ [] = tt
  recM-sym d t (M ∷ Ms) hs (true ∷ h) = slit-sym t {M} (fst b3) , recM-sym d t Ms (snd (snd b3)) h
    where b3 = band3 (zchk l (ztr M) M) (zchk l (ztr (zcomp d M)) (zcomp d M)) (symsB l d Ms) hs
  recM-sym d t (M ∷ Ms) hs (false ∷ h) = slit-sym t {zcomp d M} (fst (snd b3)) , recM-sym d t Ms (snd (snd b3)) h
    where b3 = band3 (zchk l (ztr M) M) (zchk l (ztr (zcomp d M)) (zcomp d M)) (symsB l d Ms) hs

  -- THE TREE IS SOUND: a whole record without p has a zero chain on the knowledge (s)·N
  tree-sound : (d : ℕ) (t : α) (T : Tree) (p : List Bool → Bool) (N : ZM) (Ms : List ZM) (s : α) →
    treeB l d T p N Ms ≡ true → (h : List Bool) → length h ≡ length Ms → p h ≡ false →
    meq F l (chain (slit s N) (recM d t Ms h)) (matZero F)
  tree-sound d t tzero p N Ms s hc h hl hp = chain-zero (recM d t Ms h) {slit s N} (slit-zero s {N} (zchk-sound {l} N zzero hc))
  tree-sound d t tskip p N Ms s hc h hl hp = ⊥-elim (t≢f (trans (sym (allrec-sound (length Ms) p hc h hl)) hp))
  tree-sound d t tleaf p N [] s hc [] hl hp = ⊥-elim (t≢f (trans (sym hc) hp))
  tree-sound d t tleaf p N [] s hc (_ ∷ _) () hp
  tree-sound d t tleaf p N (_ ∷ _) s () h hl hp
  tree-sound d t (tnode _ _ _ _) p N [] s () h hl hp
  tree-sound d t (tnode _ _ _ _) p N (_ ∷ _) s hc [] () hp
  tree-sound d t (tnode Ny ty Nn tn) p N (M ∷ Ms) s hc (true ∷ h) hl hp i j hi hj =
    trans (chain-congr (recM d t Ms h) {matMul F l (slit s N) (slit t M)} {slit (mul s t) Ny} (step-z s t {N} {M} {Ny} (fst b4)) i j hi hj)
      (tree-sound d t ty (λ r → p (true ∷ r)) Ny Ms (mul s t) (fst (snd (snd b4))) h (suc-inj hl) hp i j hi hj)
    where b4 = band4 (zchk l (zmm l N M) Ny) (zchk l (zmm l N (zcomp d M)) Nn)
                 (treeB l d ty (λ r → p (true ∷ r)) Ny Ms) (treeB l d tn (λ r → p (false ∷ r)) Nn Ms) hc
  tree-sound d t (tnode Ny ty Nn tn) p N (M ∷ Ms) s hc (false ∷ h) hl hp i j hi hj =
    trans (chain-congr (recM d t Ms h) {matMul F l (slit s N) (slit t (zcomp d M))} {slit (mul s t) Nn}
        (step-z s t {N} {zcomp d M} {Nn} (fst (snd b4))) i j hi hj)
      (tree-sound d t tn (λ r → p (false ∷ r)) Nn Ms (mul s t) (snd (snd (snd b4))) h (suc-inj hl) hp i j hi hj)
    where b4 = band4 (zchk l (zmm l N M) Ny) (zchk l (zmm l N (zcomp d M)) Nn)
                 (treeB l d ty (λ r → p (true ∷ r)) Ny Ms) (treeB l d tn (λ r → p (false ∷ r)) Nn Ms) hc

  -- THE VERDICT OF A TREE: a whole record without p has weight zero in EVERY state of the knowledge
  verdict-tree : (d : ℕ) (s t : α) {T : Tree} {p : List Bool → Bool} {NB : ZM} {Ms : List ZM} →
    symsB l d Ms ≡ true → treeB l d T p NB Ms ≡ true → (h : List Bool) → length h ≡ length Ms → p h ≡ false → (c : Vec F) →
    weight (recM d t Ms h) (mv F l (tr (slit s NB)) c) ≡ zer
  verdict-tree d s t {T} {p} {NB} {Ms} hs hc h hl hp c =
    impossible {recM d t Ms h} (recM-sym d t Ms hs h) {slit s NB} (tree-sound d t T p NB Ms s hc h hl hp) c

  -- the scalar of the chain: s·t·…·t
  sacc : α → α → List ZM → α
  sacc s t [] = s
  sacc s t (_ ∷ Ns) = sacc (mul s t) t Ns

  path-sound : (d : ℕ) (t : α) (Ms : List ZM) (h : List Bool) (Ns : List ZM) (N : ZM) (s : α) →
    pathB l d N Ms h Ns ≡ true → meq F l (chain (slit s N) (recM d t Ms h)) (slit (sacc s t Ns) (plast N Ns))
  path-sound d t [] [] [] N s _ i j _ _ = refl
  path-sound d t [] [] (_ ∷ _) N s ()
  path-sound d t [] (_ ∷ _) Ns N s ()
  path-sound d t (M ∷ Ms) [] Ns N s ()
  path-sound d t (M ∷ Ms) (b ∷ h) [] N s ()
  path-sound d t (M ∷ Ms) (b ∷ h) (N1 ∷ Ns) N s hc i j hi hj =
    trans (chain-congr (recM d t Ms h) {matMul F l (slit s N) (slit t (zpick b M (zcomp d M)))} {slit (mul s t) N1}
        (step-z s t {N} {zpick b M (zcomp d M)} {N1} (fst b2)) i j hi hj)
      (path-sound d t Ms h Ns N1 (mul s t) (snd b2) i j hi hj)
    where b2 = band2 (zchk l (zmm l N (zpick b M (zcomp d M))) N1) (pathB l d N1 Ms h Ns) hc

  nz-mul : {a b : α} → ¬ (a ≡ zer) → ¬ (b ≡ zer) → ¬ (mul a b ≡ zer)
  nz-mul {a} {b} ha hb e = go (mul-eq-zero e)
    where
    go : (a ≡ zer) ⊎ (b ≡ zer) → ⊥
    go (inl x) = ha x
    go (inr x) = hb x

  sacc-ne : {t : α} → ¬ (t ≡ zer) → (Ns : List ZM) {s : α} → ¬ (s ≡ zer) → ¬ (sacc s t Ns ≡ zer)
  sacc-ne ht [] hs = hs
  sacc-ne {t} ht (_ ∷ Ns) {s} hs = sacc-ne ht Ns {mul s t} (nz-mul hs ht)

  -- A RECORD THAT CAN HAPPEN: its chain, checked, has an entry that is not zero
  possible-path : ¬ (one ≡ zer) → (d : ℕ) {s t : α} → ¬ (s ≡ zer) → ¬ (t ≡ zer) →
    {Ms : List ZM} {h : List Bool} {Ns : List ZM} {N : ZM} → symsB l d Ms ≡ true → pathB l d N Ms h Ns ≡ true →
    {i j : ℕ} → i ∈ l → j ∈ l → zeqB (plast N Ns i j) (0 , 0) ≡ false →
    ¬ (weight (recM d t Ms h) (mv F l (tr (slit s N)) (λ k → δ F k i)) ≡ zer)
  possible-path h1 d {s} {t} hs ht {Ms} {h} {Ns} {N} hy hc {i} {j} hi hj hz =
    possible {recM d t Ms h} (recM-sym d t Ms hy h) {slit s N} {i} {j} hi hj ne
    where
    ne : ¬ (chain (slit s N) (recM d t Ms h) i j ≡ zer)
    ne e = go (mul-eq-zero e')
      where
      e' : mul (sacc s t Ns) (zi (plast N Ns i j)) ≡ zer
      e' = trans (sym (path-sound d t Ms h Ns N s hc i j hi hj)) e
      go : (sacc s t Ns ≡ zer) ⊎ (zi (plast N Ns i j) ≡ zer) → ⊥
      go (inl a) = sacc-ne ht Ns hs a
      go (inr a) = t≢f (trans (sym (zeqB-complete (plast N Ns i j) (0 , 0)
        (Z18.zi-inj F I l hn h1 {plast N Ns i j} {0 , 0} (trans a (sym (Z18.zi-zero F I l hn)))))) hz)

  -- the matrix of the outcome NO is the complement: (1/d)·(d·1 − M) = 1 − (1/d)·M
  recM-no : (d : ℕ) → ¬ (Z18.nat F I l hn d ≡ zer) → (M : ZM) →
    meq F l (slit (Z18.sc F I l hn d) (zcomp d M)) (Z18.mng F I l hn (Z18.lit F I l hn d M))
  recM-no d hd M = Z18.lit-ng F I l hn d hd M

  sc-ne : ¬ (one ≡ zer) → (d : ℕ) → ¬ (Z18.nat F I l hn d ≡ zer) → ¬ (Z18.sc F I l hn d ≡ zer)
  sc-ne h1 d hd e = h1 (trans (sym (Z18.sc-mul F I l hn d hd)) (trans (cong (λ x → mul x (Z18.nat F I l hn d)) e) (zero-mul _)))

-- ═══ CONTROLS: one question on a line, the knowledge = the whole line ═══
module Controls where
  one1 : ZM
  one1 _ _ = (1 , 0)
  hd : List Bool → Bool
  hd [] = false
  hd (b ∷ _) = b

  -- "the answer is yes": the record "no" has a zero chain, the tree is accepted
  yes-only : treeB (0 ∷ []) 1 (tnode one1 tleaf zzero tzero) hd one1 (one1 ∷ []) ≡ true
  yes-only = refl

  -- NEGATIVE CONTROL: "the answer is no" is refused by the same tree
  no-refused : treeB (0 ∷ []) 1 (tnode one1 tleaf zzero tzero) (λ r → not (hd r)) one1 (one1 ∷ []) ≡ false
  no-refused = refl

  -- NEGATIVE CONTROL: a wrong chain matrix (yes-branch 0 instead of 1) is refused
  bad-chain : treeB (0 ∷ []) 1 (tnode zzero tleaf zzero tzero) hd one1 (one1 ∷ []) ≡ false
  bad-chain = refl
