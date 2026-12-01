-- Q.QZ26 — the PROBABILITY of a claim on a record of measurements, given what is recorded. Twin of
-- ../ZTL/lean/QZ26.lean (Logik1, 2026-11-29). weight-gram: the weight of a record in the state Bᵀc is cᵀ·(C·Cᵀ)·c for
-- its chain C; wsum-z / wsum-paths: the sum of the weights of listed records is (s·s)·qf(Σ N·Nᵀ); prob-paths: from the
-- integer check q·Σ_sat N·Nᵀ = p·Σ_rec N·Nᵀ, q·(weight of Sat) = p·(weight of Rec) in EVERY state of the knowledge (one
-- number for the whole knowledge; where the recorded outcomes cannot happen both sides are 0); not-comm-z: two
-- projections do not commute, from one failed integer check (that a record is ERASED is the judge's reading, not
-- proved). memLB / nodupLB / allLB and what they MEAN (v1.2): memLB-sound / -complete, allLB-sound, nodupLB-sound,
-- listed-all (every record with p is listed), listed-iff (a list is exactly the records of another with q). --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ26 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (subst)
open import Q.OF
open import Q.Born
open import Q.GS
open import Q.Ray using (ip)
open import Q.Cx using (tr)
import Q.QZ18 as Z18
open Z18 using (Z2; ZM; ZEq; zmm; zcomp; ztr; zchk; zchk-sound; zchk-complete; zaddM; zscM)
import Q.QZ20 as Z20
import Q.QZ24 as Z24

-- ═══ on integers, no field ═══
zgram : List ℕ → ZM → ZM
zgram l N = zmm l N (ztr N)

zsum : List ℕ → List ZM → ZM
zsum l [] = Z24.zzero
zsum l (N ∷ Ns) = zaddM (zgram l N) (zsum l Ns)

-- every listed record's chain is checked
pathsB : List ℕ → ℕ → ZM → List ZM → List (List Bool × List ZM) → Bool
pathsB l d N Ms [] = true
pathsB l d N Ms (hp ∷ ps) = Z24.pathB l d N Ms (fst hp) (snd hp) && pathsB l d N Ms ps

-- the last matrices of the listed chains
ends : ZM → List (List Bool × List ZM) → List ZM
ends N [] = []
ends N (hp ∷ ps) = Z24.plast N (snd hp) ∷ ends N ps

-- which records are listed, as computations (read by eye - see the header)
beqB : Bool → Bool → Bool
beqB true true = true
beqB true false = false
beqB false true = false
beqB false false = true

beqL : List Bool → List Bool → Bool
beqL [] [] = true
beqL [] (_ ∷ _) = false
beqL (_ ∷ _) [] = false
beqL (x ∷ xs) (y ∷ ys) = beqB x y && beqL xs ys

memLB : List Bool → List (List Bool) → Bool
memLB h [] = false
memLB h (x ∷ xs) = beqL h x || memLB h xs

nodupLB : List (List Bool) → Bool
nodupLB [] = true
nodupLB (x ∷ xs) = not (memLB x xs) && nodupLB xs

allLB : (List Bool → Bool) → List (List Bool) → Bool
allLB p [] = true
allLB p (x ∷ xs) = p x && allLB p xs

-- the records of a list of checked chains
recs : List (List Bool × List ZM) → List (List Bool)
recs [] = []
recs (hp ∷ ps) = fst hp ∷ recs ps

-- ═══ what those computations MEAN (v1.2: Logic2's finding at the landing - they had no theorem that reads them) ═══
f≢t : false ≡ true → ⊥
f≢t ()

bor2 : (a b : Bool) → (a || b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
bor2 true _ _ = inl refl
bor2 false true _ = inr refl
bor2 false false ()

or-true : (a : Bool) → (a || true) ≡ true
or-true true = refl
or-true false = refl

bimp : (a b : Bool) → (not a || b) ≡ true → a ≡ true → b ≡ true
bimp true b e _ = e
bimp false b _ ()

beqB-sound : (x y : Bool) → beqB x y ≡ true → x ≡ y
beqB-sound true true _ = refl
beqB-sound true false ()
beqB-sound false true ()
beqB-sound false false _ = refl

beqB-refl : (x : Bool) → beqB x x ≡ true
beqB-refl true = refl
beqB-refl false = refl

beqL-sound : (a b : List Bool) → beqL a b ≡ true → a ≡ b
beqL-sound [] [] _ = refl
beqL-sound [] (_ ∷ _) ()
beqL-sound (_ ∷ _) [] ()
beqL-sound (x ∷ xs) (y ∷ ys) h = cong₂ _∷_ (beqB-sound x y (fst b)) (beqL-sound xs ys (snd b))
  where b = Z24.band2 (beqB x y) (beqL xs ys) h

beqL-refl : (a : List Bool) → beqL a a ≡ true
beqL-refl [] = refl
beqL-refl (x ∷ xs) = cong₂ _&&_ (beqB-refl x) (beqL-refl xs)

-- memLB says "is in the list", both ways
memLB-sound : {h : List Bool} (xs : List (List Bool)) → memLB h xs ≡ true → h ∈ xs
memLB-sound [] ()
memLB-sound {h} (x ∷ xs) e = go (bor2 (beqL h x) (memLB h xs) e)
  where
  go : (beqL h x ≡ true) ⊎ (memLB h xs ≡ true) → h ∈ (x ∷ xs)
  go (inl a) = subst (λ y → h ∈ (y ∷ xs)) (beqL-sound h x a) here
  go (inr a) = there (memLB-sound xs a)

memLB-complete : {h : List Bool} (xs : List (List Bool)) → h ∈ xs → memLB h xs ≡ true
memLB-complete {h} (x ∷ xs) here = cong (λ t → t || memLB h xs) (beqL-refl h)
memLB-complete {h} (x ∷ xs) (there m) = trans (cong (λ t → beqL h x || t) (memLB-complete xs m)) (or-true (beqL h x))

-- allLB p says "every one of the list has p"
allLB-sound : {p : List Bool → Bool} (xs : List (List Bool)) → allLB p xs ≡ true → (h : List Bool) → h ∈ xs → p h ≡ true
allLB-sound {p} (x ∷ xs) e h here = fst (Z24.band2 (p x) (allLB p xs) e)
allLB-sound {p} (x ∷ xs) e h (there m) = allLB-sound xs (snd (Z24.band2 (p x) (allLB p xs) e)) h m

-- no record is in the list twice
NoTwice : List (List Bool) → Set
NoTwice [] = ⊤
NoTwice (x ∷ xs) = ¬ (x ∈ xs) × NoTwice xs

nodupLB-sound : (xs : List (List Bool)) → nodupLB xs ≡ true → NoTwice xs
nodupLB-sound [] _ = tt
nodupLB-sound (x ∷ xs) e = (λ m → f≢t (trans (sym (cong not (memLB-complete {x} xs m))) (fst b))) , nodupLB-sound xs (snd b)
  where b = Z24.band2 (not (memLB x xs)) (nodupLB xs) e

-- EVERY record of m outcomes that has p IS LISTED: from one walk over the 2^m records
listed-all : {m : ℕ} {p : List Bool → Bool} {xs : List (List Bool)} →
  Z24.allrec m (λ h → not (p h) || memLB h xs) ≡ true → (h : List Bool) → length h ≡ m → p h ≡ true → h ∈ xs
listed-all {m} {p} {xs} hc h hl hp =
  memLB-sound xs (bimp (p h) (memLB h xs) (Z24.allrec-sound m (λ h → not (p h) || memLB h xs) hc h hl) hp)

-- THE LIST ys IS EXACTLY the records of xs that have q, among the records of m outcomes
listed-iff : {m : ℕ} {q : List Bool → Bool} {xs ys : List (List Bool)} →
  Z24.allrec m (λ h → beqB (memLB h ys) (memLB h xs && q h)) ≡ true → (h : List Bool) → length h ≡ m →
  ((h ∈ ys) → (h ∈ xs) × (q h ≡ true)) × ((h ∈ xs) → q h ≡ true → h ∈ ys)
listed-iff {m} {q} {xs} {ys} hc h hl = one , two
  where
  e : memLB h ys ≡ (memLB h xs && q h)
  e = beqB-sound (memLB h ys) (memLB h xs && q h) (Z24.allrec-sound m (λ h → beqB (memLB h ys) (memLB h xs && q h)) hc h hl)
  one : (h ∈ ys) → (h ∈ xs) × (q h ≡ true)
  one my = memLB-sound xs (fst b) , snd b
    where b = Z24.band2 (memLB h xs) (q h) (trans (sym e) (memLB-complete ys my))
  two : (h ∈ xs) → q h ≡ true → h ∈ ys
  two mx hq = memLB-sound ys (trans e (cong₂ _&&_ (memLB-complete xs mx) hq))

module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F

  mlc : (a b c : α) → mul a (mul b c) ≡ mul b (mul a c)
  mlc = Z20.mul-left-comm F I l hn

  -- the Gram matrix of a chain: C·Cᵀ
  gram : Mat F → Mat F
  gram C = matMul F l C (tr C)

  gram-congr : {C D : Mat F} → meq F l C D → meq F l (gram C) (gram D)
  gram-congr {C} {D} h i j hi hj = S-congr _ _ l (λ k hk → cong₂ mul (h i k hi hk) (h j k hj hk))

  -- THE WEIGHT IS THE QUADRATIC FORM OF THE CHAIN'S GRAM MATRIX: in the state Bᵀc, weight = cᵀ·(C·Cᵀ)·c
  weight-gram : {Xs : List (Mat F)} → Z24.AllSym F I l hn Xs → (B : Mat F) (c : Vec F) →
    Z24.weight F I l hn Xs (mv F l (tr B) c) ≡ qf l (gram (Z24.chain F I l hn B Xs)) c
  weight-gram {Xs} hs B c =
    trans (ip-congr F l {Z24.push F I l hn Xs (mv F l (tr B) c)} {mv F l (tr (Z24.chain F I l hn B Xs)) c}
            {Z24.push F I l hn Xs (mv F l (tr B) c)} {mv F l (tr (Z24.chain F I l hn B Xs)) c}
            (Z24.push-chain F I l hn Xs hs B c) (Z24.push-chain F I l hn Xs hs B c))
      (sym (qf-rtr l (tr (Z24.chain F I l hn B Xs)) c))

  qf-smul : (t : α) (M : Mat F) (x : Vec F) → qf l (λ i j → mul t (M i j)) x ≡ mul t (qf l M x)
  qf-smul t M x = trans (S-congr _ (λ i → mul t (S l (λ j → mul (x i) (mul (M i j) (x j))))) l
      (λ i _ → trans (S-congr _ (λ j → mul t (mul (x i) (mul (M i j) (x j)))) l (λ j _ → e i j))
        (S-mul t (λ j → mul (x i) (mul (M i j) (x j))) l)))
    (S-mul t (λ i → S l (λ j → mul (x i) (mul (M i j) (x j)))) l)
    where
    e : (i j : ℕ) → mul (x i) (mul (mul t (M i j)) (x j)) ≡ mul t (mul (x i) (mul (M i j) (x j)))
    e i j = trans (cong (mul (x i)) (mul-assoc t (M i j) (x j))) (mlc (x i) t (mul (M i j) (x j)))

  -- ═══ on data ═══
  zmat : ZM → Mat F
  zmat = Z18.zmat F I l hn

  gram-slit : (s : α) (N : ZM) → meq F l (gram (Z24.slit F I l hn s N)) (Z24.slit F I l hn (mul s s) (zgram l N))
  gram-slit s N = Z24.mul-slit F I l hn s s N (ztr N)

  qf-slit : (t : α) (G : ZM) (c : Vec F) → qf l (Z24.slit F I l hn t G) c ≡ mul t (qf l (zmat G) c)
  qf-slit t G c = qf-smul t (zmat G) c

  qf-zzero : (c : Vec F) → qf l (zmat Z24.zzero) c ≡ zer
  qf-zzero c = S-all-zero F (λ i → S l (λ j → mul (c i) (mul (zmat Z24.zzero i j) (c j)))) l
    (λ i _ → S-all-zero F (λ j → mul (c i) (mul (zmat Z24.zzero i j) (c j))) l
      (λ j _ → trans (cong (λ t → mul (c i) (mul t (c j))) (Z18.zi-zero F I l hn)) (trans (cong (mul (c i)) (zero-mul (c j))) (mul-zero (c i)))))

  qf-zadd : (A B : ZM) (c : Vec F) → qf l (zmat (zaddM A B)) c ≡ add (qf l (zmat A) c) (qf l (zmat B) c)
  qf-zadd A B c = trans (qf-congr l (zmat (zaddM A B)) (λ i j → add (zmat A i j) (zmat B i j)) c
      (λ i j _ _ → Z18.zi-add F I l hn (A i j) (B i j)))
    (qf-add l (zmat A) (zmat B) c)

  -- the sum of the weights of chains that end in the matrices Ns, all under the scalar s
  wsumG : α → Vec F → List ZM → α
  wsumG s c [] = zer
  wsumG s c (N ∷ Ns) = add (qf l (gram (Z24.slit F I l hn s N)) c) (wsumG s c Ns)

  wsum-z : (s : α) (c : Vec F) (Ns : List ZM) → wsumG s c Ns ≡ mul (mul s s) (qf l (zmat (zsum l Ns)) c)
  wsum-z s c [] = sym (trans (cong (mul (mul s s)) (qf-zzero c)) (mul-zero (mul s s)))
  wsum-z s c (N ∷ Ns) =
    trans (cong₂ add (trans (qf-congr l (gram (Z24.slit F I l hn s N)) (Z24.slit F I l hn (mul s s) (zgram l N)) c (gram-slit s N))
                        (qf-slit (mul s s) (zgram l N) c))
                     (wsum-z s c Ns))
      (trans (sym (mul-add (mul s s) (qf l (zmat (zgram l N)) c) (qf l (zmat (zsum l Ns)) c)))
        (cong (mul (mul s s)) (sym (qf-zadd (zgram l N) (zsum l Ns) c))))

  qf-zsc : (k : ℕ) (G : ZM) (c : Vec F) → qf l (zmat (zscM k G)) c ≡ mul (Z18.nat F I l hn k) (qf l (zmat G) c)
  qf-zsc k G c = trans (qf-congr l (zmat (zscM k G)) (λ i j → mul (Z18.nat F I l hn k) (zmat G i j)) c
      (λ i j _ _ → Z18.zi-sc F I l hn k (G i j)))
    (qf-smul (Z18.nat F I l hn k) (zmat G) c)

  -- THE PROBABILITY ON DATA: q·Σ_sat N·Nᵀ = p·Σ_rec N·Nᵀ on integers gives q·(weight of Sat) = p·(weight of Rec)
  prob-z : (s : α) (c : Vec F) {p q : ℕ} {Sat Rec : List ZM} →
    zchk l (zscM q (zsum l Sat)) (zscM p (zsum l Rec)) ≡ true →
    mul (Z18.nat F I l hn q) (wsumG s c Sat) ≡ mul (Z18.nat F I l hn p) (wsumG s c Rec)
  prob-z s c {p} {q} {Sat} {Rec} h =
    trans (cong (mul (Z18.nat F I l hn q)) (wsum-z s c Sat))
      (trans (mlc (Z18.nat F I l hn q) (mul s s) (qf l (zmat (zsum l Sat)) c))
        (trans (cong (mul (mul s s)) e')
          (trans (mlc (mul s s) (Z18.nat F I l hn p) (qf l (zmat (zsum l Rec)) c))
            (cong (mul (Z18.nat F I l hn p)) (sym (wsum-z s c Rec))))))
    where
    e : qf l (zmat (zscM q (zsum l Sat))) c ≡ qf l (zmat (zscM p (zsum l Rec))) c
    e = qf-congr l (zmat (zscM q (zsum l Sat))) (zmat (zscM p (zsum l Rec))) c
      (λ i j hi hj → Z18.zi-congr F I l hn (zscM q (zsum l Sat) i j) (zscM p (zsum l Rec) i j) (zchk-sound {l} (zscM q (zsum l Sat)) (zscM p (zsum l Rec)) h i j hi hj))
    e' : mul (Z18.nat F I l hn q) (qf l (zmat (zsum l Sat)) c) ≡ mul (Z18.nat F I l hn p) (qf l (zmat (zsum l Rec)) c)
    e' = trans (sym (qf-zsc q (zsum l Sat) c)) (trans e (qf-zsc p (zsum l Rec) c))

  -- ═══ the records themselves ═══
  wsumR : ℕ → α → α → ZM → List ZM → Vec F → List (List Bool × List ZM) → α
  wsumR d s t N Ms c [] = zer
  wsumR d s t N Ms c (hp ∷ ps) =
    add (Z24.weight F I l hn (Z24.recM F I l hn d t Ms (fst hp)) (mv F l (tr (Z24.slit F I l hn s N)) c)) (wsumR d s t N Ms c ps)

  -- the scalar of a checked chain depends on the number of measurements only
  sacc-len : (d : ℕ) (t : α) (Ms : List ZM) (h : List Bool) (Ns : List ZM) (N : ZM) (s : α) →
    Z24.pathB l d N Ms h Ns ≡ true → Z24.sacc F I l hn s t Ns ≡ Z24.sacc F I l hn s t Ms
  sacc-len d t [] [] [] N s _ = refl
  sacc-len d t [] [] (_ ∷ _) N s ()
  sacc-len d t [] (_ ∷ _) Ns N s ()
  sacc-len d t (M ∷ Ms) [] Ns N s ()
  sacc-len d t (M ∷ Ms) (b ∷ h) [] N s ()
  sacc-len d t (M ∷ Ms) (b ∷ h) (N1 ∷ Ns) N s hc =
    sacc-len d t Ms h Ns N1 (mul s t) (snd (Z24.band2 (zchk l (zmm l N (Z24.zpick b M (zcomp d M))) N1) (Z24.pathB l d N1 Ms h Ns) hc))

  wsum-paths : (d : ℕ) (s t : α) (N : ZM) (Ms : List ZM) → Z24.symsB l d Ms ≡ true → (c : Vec F) →
    (ps : List (List Bool × List ZM)) → pathsB l d N Ms ps ≡ true →
    wsumR d s t N Ms c ps ≡ wsumG (Z24.sacc F I l hn s t Ms) c (ends N ps)
  wsum-paths d s t N Ms hy c [] _ = refl
  wsum-paths d s t N Ms hy c (hp ∷ ps) hc = cong₂ add e1 (wsum-paths d s t N Ms hy c ps (snd b))
    where
    b = Z24.band2 (Z24.pathB l d N Ms (fst hp) (snd hp)) (pathsB l d N Ms ps) hc
    e1 : Z24.weight F I l hn (Z24.recM F I l hn d t Ms (fst hp)) (mv F l (tr (Z24.slit F I l hn s N)) c) ≡
      qf l (gram (Z24.slit F I l hn (Z24.sacc F I l hn s t Ms) (Z24.plast N (snd hp)))) c
    e1 = trans (weight-gram {Z24.recM F I l hn d t Ms (fst hp)} (Z24.recM-sym F I l hn d t Ms hy (fst hp)) (Z24.slit F I l hn s N) c)
      (trans (qf-congr l _ _ c (gram-congr (Z24.path-sound F I l hn d t Ms (fst hp) (snd hp) N s (fst b))))
        (cong (λ u → qf l (gram (Z24.slit F I l hn u (Z24.plast N (snd hp)))) c) (sacc-len d t Ms (fst hp) (snd hp) N s (fst b))))

  -- THE PROBABILITY OF THE CLAIM GIVEN THE RECORDED OUTCOMES IS p/q, in every state of the knowledge
  prob-paths : (d : ℕ) (s t : α) {N : ZM} {Ms : List ZM} {p q : ℕ} {Sat Rec : List (List Bool × List ZM)} →
    Z24.symsB l d Ms ≡ true → pathsB l d N Ms Sat ≡ true → pathsB l d N Ms Rec ≡ true →
    zchk l (zscM q (zsum l (ends N Sat))) (zscM p (zsum l (ends N Rec))) ≡ true → (c : Vec F) →
    mul (Z18.nat F I l hn q) (wsumR d s t N Ms c Sat) ≡ mul (Z18.nat F I l hn p) (wsumR d s t N Ms c Rec)
  prob-paths d s t {N} {Ms} {p} {q} {Sat} {Rec} hy hs hr h c =
    trans (cong (mul (Z18.nat F I l hn q)) (wsum-paths d s t N Ms hy c Sat hs))
      (trans (prob-z (Z24.sacc F I l hn s t Ms) c {p} {q} {ends N Sat} {ends N Rec} h)
        (cong (mul (Z18.nat F I l hn p)) (sym (wsum-paths d s t N Ms hy c Rec hr))))

  -- ═══ two questions that cannot be asked together ═══
  -- TWO PROJECTIONS DO NOT COMMUTE, from one failed integer check (1 ≠ 0 is used). The judge reads from it that a
  -- record kept only inside the measured system is erased by the later measurement; proved is the non-commutation only.
  not-comm-z : (d : ℕ) → ¬ (Z18.nat F I l hn d ≡ zer) → ¬ (one ≡ zer) → {A B : ZM} → zchk l (zmm l A B) (zmm l B A) ≡ false →
    ¬ (meq F l (matMul F l (Z18.lit F I l hn d A) (Z18.lit F I l hn d B)) (matMul F l (Z18.lit F I l hn d B) (Z18.lit F I l hn d A)))
  not-comm-z d hd h1 {A} {B} h hm = Z24.t≢f (trans (sym (zchk-complete {l} (zmm l A B) (zmm l B A) hz)) h)
    where
    nd : α
    nd = Z18.nat F I l hn d
    sd : α
    sd = Z18.sc F I l hn d
    cancel : (z : α) → mul nd (mul nd (mul (mul sd sd) z)) ≡ z
    cancel z = trans (Z18.i8a F I l hn sd nd z)
      (trans (cong₂ (λ u v → mul u (mul v z)) (Z18.sc-mul F I l hn d hd) (Z18.sc-mul F I l hn d hd)) (trans (one-mul _) (one-mul z)))
    hz : ZEq l (zmm l A B) (zmm l B A)
    hz i j hi hj = Z18.zi-inj F I l hn h1 {zmm l A B i j} {zmm l B A i j}
      (trans (sym (cancel (Z18.zi F I l hn (zmm l A B i j)))) (trans (cong (λ t → mul nd (mul nd t)) e) (cancel (Z18.zi F I l hn (zmm l B A i j)))))
      where
      e : mul (mul sd sd) (Z18.zi F I l hn (zmm l A B i j)) ≡ mul (mul sd sd) (Z18.zi F I l hn (zmm l B A i j))
      e = trans (sym (Z18.mul-lit F I l hn d A B i j hi hj)) (trans (hm i j hi hj) (Z18.mul-lit F I l hn d B A i j hi hj))

-- ═══ CONTROLS: one question on a line, the knowledge = the whole line, the record "yes" ═══
module Controls where
  one1 : ZM
  one1 _ _ = (1 , 0)
  rec1 : List (List Bool × List ZM)
  rec1 = (true ∷ [] , one1 ∷ []) ∷ []

  -- the chain is checked, and probability 1/1 is accepted
  path-ok : pathsB (0 ∷ []) 1 one1 (one1 ∷ []) rec1 ≡ true
  path-ok = refl
  prob-one : zchk (0 ∷ []) (zscM 1 (zsum (0 ∷ []) (ends one1 rec1))) (zscM 1 (zsum (0 ∷ []) (ends one1 rec1))) ≡ true
  prob-one = refl

  -- NEGATIVE CONTROL: probability 0/1 is refused
  prob-zero-refused : zchk (0 ∷ []) (zscM 1 (zsum (0 ∷ []) (ends one1 rec1))) (zscM 0 (zsum (0 ∷ []) (ends one1 rec1))) ≡ false
  prob-zero-refused = refl

  -- NEGATIVE CONTROL: a record listed twice is caught
  twice : nodupLB ((true ∷ []) ∷ (true ∷ []) ∷ []) ≡ false
  twice = refl
