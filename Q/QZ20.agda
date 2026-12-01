-- Q.QZ20 — an inequality between averages, re-checked by the type checker: the classical bound and the quantum value.
-- Twin of ../ZTL/lean/QZ20.lean (Logik1, 2026-11-28). The functional is a list of terms (an integer coefficient and
-- the questions multiplied). Classical: fval s ts its value under an assignment of ±1 values (true = −1); allS the
-- sweep over EVERY assignment of the named questions; allS-sound (no assignment is left out); classical-bound /
-- classical-floor: "at every assignment at most / at least c" from one computation. Quantum: opE the same terms as an
-- operator (a question read as 2P − 1, obs); scalar-on: P·O·P = W and a·W = b·P give a·⟨ψ|O|ψ⟩ = b·⟨ψ|ψ⟩ for every
-- ψ the knowledge P holds. On integers (Q.QZ18's lit d N = (1/d)·N): lit-obs, prod-z, op-z, scalar-z, held-all.
-- Not here (as in Lean): a functional that is not one number on the knowledge; amplitudes outside the rationals.
-- --safe --without-K, no postulates. Written with AI (Logik2).
module Q.QZ20 where

open import Prelude.Base
open import Prelude.List
open import Prelude.Nat using (_≤_; z≤n; s≤s; subst)
open import Agda.Builtin.Nat using (_+_; _*_)
open import Q.OF
open import Q.Proj using (Alg; module Theory)
open import Q.Born
open import Q.GS
open import Q.Ray using (ip)
import Q.Cx
import Q.QZ18 as Z18
open Z18 using (Z2; ZM; zadd; zsub; zmul; zsc; zeq; zone; zmm; zscM; zaddM; ZEq; zchk; zchk-sound; goodB; memB;
  memB-false; isYes; or-false; and3)

-- ═══ the classical side: every assignment of definite values ═══

-- an integer is at most another ((p, n) stands for p − n)
zle : Z2 → Z2 → Set
zle x y = fst x + snd y ≤ fst y + snd x

leb : ℕ → ℕ → Bool
leb zero _ = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

leb-sound : (m n : ℕ) → leb m n ≡ true → m ≤ n
leb-sound zero n _ = z≤n
leb-sound (suc m) zero ()
leb-sound (suc m) (suc n) h = s≤s (leb-sound m n h)

zleB : Z2 → Z2 → Bool
zleB x y = leb (fst x + snd y) (fst y + snd x)

zleB-sound : (x y : Z2) → zleB x y ≡ true → zle x y
zleB-sound x y h = leb-sound (fst x + snd y) (fst y + snd x) h

bxor : Bool → Bool → Bool
bxor true b = not b
bxor false b = b

-- the sign of a product of ±1 values: true = −1 (an odd number of the factors show −1)
odd : (ℕ → Bool) → List ℕ → Bool
odd s [] = false
odd s (i ∷ is) = bxor (s i) (odd s is)

zneg : Z2 → Z2
zneg x = snd x , fst x

tsgn : Bool → Z2 → Z2
tsgn true c = zneg c
tsgn false c = c

-- THE VALUE of the functional under an assignment of definite values
fval : (ℕ → Bool) → List (Z2 × List ℕ) → Z2
fval s [] = 0 , 0
fval s (t ∷ ts) = zadd (tsgn (odd s (snd t)) (fst t)) (fval s ts)

odd-congr : {s s' : ℕ → Bool} (is : List ℕ) → ((i : ℕ) → i ∈ is → s i ≡ s' i) → odd s is ≡ odd s' is
odd-congr [] _ = refl
odd-congr (i ∷ is) h = cong₂ bxor (h i here) (odd-congr is (λ j hj → h j (there hj)))

memB-true : {a : ℕ} (l : List ℕ) → memB a l ≡ true → a ∈ l
memB-true [] ()
memB-true {a} (b ∷ l) h = go (a ≟ℕ b) h
  where
  go : (dc : Dec (a ≡ b)) → (isYes dc || memB a l) ≡ true → a ∈ (b ∷ l)
  go (yes refl) _ = here
  go (no _) k = there (memB-true l k)

-- every question of every term is in the list vs
covB : List ℕ → List (Z2 × List ℕ) → Bool
covB vs [] = true
covB vs (t ∷ ts) = Q.Cx.C2.allB (snd t) (λ i → memB i vs) && covB vs ts

fval-congr : {s s' : ℕ → Bool} {vs : List ℕ} → ((i : ℕ) → i ∈ vs → s i ≡ s' i) →
  (ts : List (Z2 × List ℕ)) → covB vs ts ≡ true → fval s ts ≡ fval s' ts
fval-congr h [] _ = refl
fval-congr {s} {s'} {vs} h (t ∷ ts) hc =
  cong₂ zadd (cong (λ b → tsgn b (fst t)) e) (fval-congr h ts (Q.Cx.C2.and-r _ _ hc))
  where
  e : odd s (snd t) ≡ odd s' (snd t)
  e = odd-congr (snd t) (λ i hi → h i (memB-true vs (Q.Cx.C2.allB-sound (snd t) _ (Q.Cx.C2.and-l _ _ hc) i hi)))

pickB : {P : Set} → Dec P → Bool → Bool → Bool
pickB (yes _) x y = x
pickB (no _) x y = y

-- the assignment s with the question v set to b
setv : (ℕ → Bool) → ℕ → Bool → ℕ → Bool
setv s v b i = pickB (i ≟ℕ v) b (s i)

setv-same : (s : ℕ → Bool) (v : ℕ) (b : Bool) → setv s v b v ≡ b
setv-same s v b = go (v ≟ℕ v)
  where
  go : (dc : Dec (v ≡ v)) → pickB dc b (s v) ≡ b
  go (yes _) = refl
  go (no n) = ⊥-elim (n refl)

setv-other : (s : ℕ → Bool) (v : ℕ) (b : Bool) {i : ℕ} → ¬ (i ≡ v) → setv s v b i ≡ s i
setv-other s v b {i} ne = go (i ≟ℕ v)
  where
  go : (dc : Dec (i ≡ v)) → pickB dc b (s i) ≡ s i
  go (yes e) = ⊥-elim (ne e)
  go (no _) = refl

-- THE SWEEP: p on every assignment of the questions vs (the others as in s)
allS : List ℕ → (ℕ → Bool) → ((ℕ → Bool) → Bool) → Bool
allS [] s p = p s
allS (v ∷ vs) s p = allS vs (setv s v false) p && allS vs (setv s v true) p

Agrees : ((ℕ → Bool) → Bool) → List ℕ → (ℕ → Bool) → (ℕ → Bool) → (ℕ → Bool) → Set
Agrees p vs s0 s t = (p t ≡ true) × ((i : ℕ) → i ∈ vs → t i ≡ s i) × ((i : ℕ) → ¬ (i ∈ vs) → t i ≡ s0 i)

-- the sweep leaves no assignment out: for every s it visited one that agrees with s on vs
allS-sound : (p : (ℕ → Bool) → Bool) (vs : List ℕ) (s0 : ℕ → Bool) → allS vs s0 p ≡ true →
  (s : ℕ → Bool) → Σ (ℕ → Bool) (Agrees p vs s0 s)
allS-sound p [] s0 h s = s0 , h , (λ _ ()) , (λ _ _ → refl)
allS-sound p (v ∷ vs) s0 h s = go (s v) refl
  where
  hb : (b : Bool) → allS vs (setv s0 v b) p ≡ true
  hb false = Q.Cx.C2.and-l _ _ h
  hb true = Q.Cx.C2.and-r _ _ h
  go : (b : Bool) → s v ≡ b → Σ (ℕ → Bool) (Agrees p (v ∷ vs) s0 s)
  go b eb = fin (allS-sound p vs (setv s0 v b) (hb b) s)
    where
    fin : Σ (ℕ → Bool) (Agrees p vs (setv s0 v b) s) → Σ (ℕ → Bool) (Agrees p (v ∷ vs) s0 s)
    fin (t , ht1 , ht2 , ht3) = t , ht1 , p2 , p3
      where
      q : (m : Bool) → memB v vs ≡ m → t v ≡ s v
      q true e = ht2 v (memB-true vs e)
      q false e = trans (ht3 v (memB-false vs e)) (trans (setv-same s0 v b) (sym eb))
      p2 : (i : ℕ) → i ∈ (v ∷ vs) → t i ≡ s i
      p2 .v here = q (memB v vs) refl
      p2 i (there hi') = ht2 i hi'
      p3 : (i : ℕ) → ¬ (i ∈ (v ∷ vs)) → t i ≡ s0 i
      p3 i hi = trans (ht3 i (λ hm → hi (there hm))) (setv-other s0 v b (λ e → hi (subst (λ u → u ∈ (v ∷ vs)) (sym e) here)))

-- THE SWEEP IS SOUND for any property of the value: checked on every assignment of vs, it holds of every assignment
sweep : (q : Z2 → Bool) {ts : List (Z2 × List ℕ)} {vs : List ℕ} → covB vs ts ≡ true →
  allS vs (λ _ → false) (λ s → q (fval s ts)) ≡ true → (s : ℕ → Bool) → q (fval s ts) ≡ true
sweep q {ts} {vs} hc h s = go (allS-sound (λ s' → q (fval s' ts)) vs (λ _ → false) h s)
  where
  go : Σ (ℕ → Bool) (Agrees (λ s' → q (fval s' ts)) vs (λ _ → false) s) → q (fval s ts) ≡ true
  go (t , ht1 , ht2 , _) = trans (cong q (fval-congr (λ i hi → sym (ht2 i hi)) ts hc)) ht1

-- THE CLASSICAL BOUND: the functional is at most c under EVERY assignment of definite values
classical-bound : {ts : List (Z2 × List ℕ)} {vs : List ℕ} {c : Z2} → covB vs ts ≡ true →
  allS vs (λ _ → false) (λ s → zleB (fval s ts) c) ≡ true → (s : ℕ → Bool) → zle (fval s ts) c
classical-bound {ts} {vs} {c} hc h s = zleB-sound (fval s ts) c (sweep (λ x → zleB x c) {ts} {vs} hc h s)

-- … and at least c
classical-floor : {ts : List (Z2 × List ℕ)} {vs : List ℕ} {c : Z2} → covB vs ts ≡ true →
  allS vs (λ _ → false) (λ s → zleB c (fval s ts)) ≡ true → (s : ℕ → Bool) → zle c (fval s ts)
classical-floor {ts} {vs} {c} hc h s = zleB-sound c (fval s ts) (sweep (λ x → zleB c x) {ts} {vs} hc h s)

-- 2N − d·1: the observable of the projection (1/d)·N, times d; an integer times an integer matrix
zobs : ℕ → ZM → ZM
zobs d N i j = zsub (zadd (N i j) (N i j)) (zone d i j)

zcM : Z2 → ZM → ZM
zcM c N i j = zmul c (N i j)

-- N_O·N_K = d·N_T, N_K·N_T = d·N_W, and q·N_W = p·N_K: P·O·P = (p/q)·P on integers
scalarB : List ℕ → ℕ → ZM → ZM → ZM → ZM → Z2 → ℕ → Bool
scalarB l d NK NO NT NW p q = zchk l (zmm l NO NK) (zscM d NT) && zchk l (zmm l NK NT) (zscM d NW) && zchk l (zscM q NW) (zcM p NK)

-- ═══ the quantum side: the same terms as an operator ═══
module _ {α : Set} (F : OF α) (I : Inv F) (l : List ℕ) (hn : NoDup F l) where
  open OF F
  open OFL F
  open Theory (matAlg F l hn)
  open Good
  open Alg (matAlg F l hn) using () renaming
    (≈-refl to mrefl; ≈-sym to msym; ≈-trans to mtrans; add-congr to madd-congr; mul-congr to mmul-congr)

  -- Q.QZ18's integer layer at this field
  nat : ℕ → α
  nat = Z18.nat F I l hn
  zi : Z2 → α
  zi = Z18.zi F I l hn
  sc : ℕ → α
  sc = Z18.sc F I l hn
  lit : ℕ → ZM → Mat F
  lit = Z18.lit F I l hn

  -- the ±1 observable of a question with projection P: 2P − 1
  obs : Mat F → Mat F
  obs P = matSub F (matAdd F P P) (matOne F)

  prodM : (ℕ → Mat F) → List ℕ → Mat F
  prodM env [] = matOne F
  prodM env (i ∷ is) = matMul F l (env i) (prodM env is)

  smul : α → Mat F → Mat F
  smul c M i j = mul c (M i j)

  -- THE OPERATOR of the functional: Σ c · Π (observables)
  opE : (ℕ → Mat F) → List (Z2 × List ℕ) → Mat F
  opE env [] = matZero F
  opE env (t ∷ ts) = matAdd F (smul (zi (fst t)) (prodM env (snd t))) (opE env ts)

  mul-left-comm : (a b c : α) → mul a (mul b c) ≡ mul b (mul a c)
  mul-left-comm a b c = trans (sym (mul-assoc a b c)) (trans (cong (λ t → mul t c) (mul-comm a b)) (mul-assoc b a c))

  qf-ip : (M : Mat F) (ψ : Vec F) → qf l M ψ ≡ ip F l ψ (mv F l M ψ)
  qf-ip M ψ = S-congr _ _ l (λ i _ → S-mul (ψ i) (λ j → mul (M i j) (ψ j)) l)

  ip-smul-r : (c : α) (u v : Vec F) → ip F l u (λ i → mul c (v i)) ≡ mul c (ip F l u v)
  ip-smul-r c u v = trans (S-congr _ _ l (λ i _ → mul-left-comm (u i) c (v i))) (S-mul c (λ i → mul (u i) (v i)) l)

  mv-smul : (c : α) (M : Mat F) (v : Vec F) (i : ℕ) → mv F l (smul c M) v i ≡ mul c (mv F l M v i)
  mv-smul c M v i = trans (S-congr _ _ l (λ k _ → mul-assoc c (M i k) (v k))) (S-mul c (λ k → mul (M i k) (v k)) l)

  -- ONE VALUE ON THE KNOWLEDGE: if P·O·P = W and a·W = b·P, then a·⟨ψ|O|ψ⟩ = b·⟨ψ|ψ⟩ for every ψ that P holds
  scalar-on : {P O W : Mat F} {a b : α} → Good F l hn P → meq F l (matMul F l P (matMul F l O P)) W →
    ((i j : ℕ) → i ∈ l → j ∈ l → mul a (W i j) ≡ mul b (P i j)) → {ψ : Vec F} → veq F l (mv F l P ψ) ψ →
    mul a (qf l O ψ) ≡ mul b (ip F l ψ ψ)
  scalar-on {P} {O} {W} {a} {b} GP hW hab {ψ} hψ =
    trans (cong (mul a) (trans (qf-ip O ψ) (trans e1 (trans e2 e4)))) (trans e5 (trans e6 e7))
    where
    rv : {u : Vec F} → veq F l u u
    rv _ _ = refl
    hψ' : veq F l ψ (mv F l P ψ)
    hψ' i hi = sym (hψ i hi)
    -- ⟨ψ|O|ψ⟩ = ⟨Pψ|O|Pψ⟩ = ⟨ψ|P O P|ψ⟩ = ⟨ψ|W|ψ⟩
    e1 : ip F l ψ (mv F l O ψ) ≡ ip F l (mv F l P ψ) (mv F l O (mv F l P ψ))
    e1 = ip-congr F l hψ' (mv-congr F l {O} {O} (λ _ _ _ _ → refl) hψ')
    e2 : ip F l (mv F l P ψ) (mv F l O (mv F l P ψ)) ≡ ip F l ψ (mv F l P (mv F l O (mv F l P ψ)))
    e2 = ip-mv-sym F l (sy GP) ψ (mv F l O (mv F l P ψ))
    e3 : veq F l (mv F l P (mv F l O (mv F l P ψ))) (mv F l W ψ)
    e3 i hi = trans (trans (sym a3) (sym a1)) a4
      where
      a1 : mv F l (matMul F l P (matMul F l O P)) ψ i ≡ mv F l P (mv F l (matMul F l O P) ψ) i
      a1 = mv-mul F l P (matMul F l O P) ψ i
      a2 : veq F l (mv F l (matMul F l O P) ψ) (mv F l O (mv F l P ψ))
      a2 k _ = mv-mul F l O P ψ k
      a3 : mv F l P (mv F l (matMul F l O P) ψ) i ≡ mv F l P (mv F l O (mv F l P ψ)) i
      a3 = mv-congr F l {P} {P} (λ _ _ _ _ → refl) a2 i hi
      a4 : mv F l (matMul F l P (matMul F l O P)) ψ i ≡ mv F l W ψ i
      a4 = mv-congr F l hW rv i hi
    e4 : ip F l ψ (mv F l P (mv F l O (mv F l P ψ))) ≡ ip F l ψ (mv F l W ψ)
    e4 = ip-congr F l rv e3
    -- a·⟨ψ|W|ψ⟩ = ⟨ψ|aW|ψ⟩ = ⟨ψ|bP|ψ⟩ = b·⟨ψ|Pψ⟩ = b·⟨ψ|ψ⟩
    e5 : mul a (ip F l ψ (mv F l W ψ)) ≡ ip F l ψ (mv F l (smul a W) ψ)
    e5 = trans (sym (ip-smul-r a ψ (mv F l W ψ))) (ip-congr F l rv (λ i _ → sym (mv-smul a W ψ i)))
    e6 : ip F l ψ (mv F l (smul a W) ψ) ≡ ip F l ψ (mv F l (smul b P) ψ)
    e6 = ip-congr F l rv (mv-congr F l {smul a W} {smul b P} hab rv)
    e7 : ip F l ψ (mv F l (smul b P) ψ) ≡ mul b (ip F l ψ ψ)
    e7 = trans (trans (ip-congr F l rv (λ i _ → mv-smul b P ψ i)) (ip-smul-r b ψ (mv F l P ψ))) (cong (mul b) (ip-congr F l rv hψ))

  -- ── on integer data (Q.QZ18: a matrix N of integers stands for lit d N = (1/d)·N) ──
  lit-obs : (d : ℕ) → ¬ (nat d ≡ zer) → (N : ZM) → meq F l (lit d (zobs d N)) (obs (lit d N))
  lit-obs d hd N i j _ _ =
    trans (cong (mul (sc d)) (Z18.zi-sub F I l hn (zadd (N i j) (N i j)) (zone d i j)))
      (trans (sym (Z18.i7 F I l hn (sc d) (zi (zadd (N i j) (N i j))) (zi (zone d i j))))
        (cong₂ (λ u v → add u (neg v)) (trans (cong (mul (sc d)) (Z18.zi-add F I l hn (N i j) (N i j))) (mul-add (sc d) _ _))
          (Z18.sc-zone F I l hn d hd i j)))

  lit-add : (d : ℕ) (A B : ZM) → meq F l (matAdd F (lit d A) (lit d B)) (lit d (zaddM A B))
  lit-add d A B i j _ _ = sym (trans (cong (mul (sc d)) (Z18.zi-add F I l hn (A i j) (B i j))) (mul-add (sc d) _ _))

  lit-smul : (d : ℕ) (c : Z2) (N : ZM) → meq F l (smul (zi c) (lit d N)) (lit d (zcM c N))
  lit-smul d c N i j _ _ = trans (mul-left-comm (zi c) (sc d) (zi (N i j))) (cong (mul (sc d)) (sym (Z18.zi-mul F I l hn c (N i j))))

  -- the empty product is 1
  prod-nil : (d : ℕ) → ¬ (nat d ≡ zer) → (env : ℕ → Mat F) → meq F l (prodM env []) (lit d (zone d))
  prod-nil d hd env i j hi hj = sym (Z18.lit-one F I l hn d hd {zone d} (λ _ _ _ _ → refl) i j hi hj)

  -- one more factor: N_A·N_R = d·N_R' gives A·R = R'
  prod-z : (d : ℕ) → ¬ (nat d ≡ zer) → {env : ℕ → Mat F} {i : ℕ} {is : List ℕ} {A R R' : ZM} →
    meq F l (env i) (lit d A) → meq F l (prodM env is) (lit d R) → zchk l (zmm l A R) (zscM d R') ≡ true →
    meq F l (prodM env (i ∷ is)) (lit d R')
  prod-z d hd {env} {i} {is} {A} {R} {R'} hA hR h =
    mtrans (mmul-congr hA hR) (Z18.lit-mul-eq F I l hn d hd {A} {R} {R'} (zchk-sound (zmm l A R) (zscM d R') h))

  op-nil : (d : ℕ) (env : ℕ → Mat F) → meq F l (opE env []) (lit d (λ _ _ → 0 , 0))
  op-nil d env i j _ _ = sym (trans (cong (mul (sc d)) (Z18.zi-zero F I l hn)) (mul-zero (sc d)))

  -- one more term: N_S' = c·N_T + N_S
  op-z : (d : ℕ) {env : ℕ → Mat F} {t : Z2 × List ℕ} {ts : List (Z2 × List ℕ)} {T S S' : ZM} →
    meq F l (prodM env (snd t)) (lit d T) → meq F l (opE env ts) (lit d S) →
    zchk l S' (zaddM (zcM (fst t) T) S) ≡ true → meq F l (opE env (t ∷ ts)) (lit d S')
  op-z d {env} {t} {ts} {T} {S} {S'} hT hS h =
    mtrans (madd-congr e1 hS) (mtrans (lit-add d (zcM (fst t) T) S)
      (msym (Z18.lit-congr F I l hn d {S'} {zaddM (zcM (fst t) T) S} (zchk-sound S' (zaddM (zcM (fst t) T) S) h))))
    where
    e1 : meq F l (smul (zi (fst t)) (prodM env (snd t))) (lit d (zcM (fst t) T))
    e1 i j hi hj = trans (cong (mul (zi (fst t))) (hT i j hi hj)) (lit-smul d (fst t) T i j hi hj)

  -- THE QUANTUM VALUE, CHECKED ON INTEGERS: q·⟨ψ|O|ψ⟩ = p·⟨ψ|ψ⟩ in every state ψ of the knowledge
  scalar-z : (d : ℕ) → ¬ (nat d ≡ zer) → {NK NO NT NW : ZM} {p : Z2} {q : ℕ} {O : Mat F} → goodB l d NK ≡ true →
    meq F l O (lit d NO) → scalarB l d NK NO NT NW p q ≡ true → {ψ : Vec F} → veq F l (mv F l (lit d NK) ψ) ψ →
    mul (nat q) (qf l O ψ) ≡ mul (zi p) (ip F l ψ ψ)
  scalar-z d hd {NK} {NO} {NT} {NW} {p} {q} {O} GK hO h {ψ} hψ with and3 _ _ _ h
  ... | h1 , h2 , h3 =
    trans (cong (mul (nat q)) (qf-congr l O (lit d NO) ψ hO))
      (scalar-on {lit d NK} {lit d NO} {lit d NW} (Z18.good-z F I l hn d hd {NK} GK) hW hab hψ)
    where
    e1 : meq F l (matMul F l (lit d NO) (lit d NK)) (lit d NT)
    e1 = Z18.lit-mul-eq F I l hn d hd {NO} {NK} {NT} (zchk-sound (zmm l NO NK) (zscM d NT) h1)
    e2 : meq F l (matMul F l (lit d NK) (lit d NT)) (lit d NW)
    e2 = Z18.lit-mul-eq F I l hn d hd {NK} {NT} {NW} (zchk-sound (zmm l NK NT) (zscM d NW) h2)
    hW : meq F l (matMul F l (lit d NK) (matMul F l (lit d NO) (lit d NK))) (lit d NW)
    hW = mtrans (mmul-congr (mrefl (lit d NK)) e1) e2
    hab : (i j : ℕ) → i ∈ l → j ∈ l → mul (nat q) (lit d NW i j) ≡ mul (zi p) (lit d NK i j)
    hab i j hi hj = trans (mul-left-comm (nat q) (sc d) (zi (NW i j)))
      (trans (cong (mul (sc d)) (trans (sym (Z18.zi-sc F I l hn q (NW i j)))
               (trans (Z18.zi-congr F I l hn (zsc q (NW i j)) (zmul p (NK i j)) (zchk-sound (zscM q NW) (zcM p NK) h3 i j hi hj))
                 (Z18.zi-mul F I l hn p (NK i j)))))
        (mul-left-comm (sc d) (zi p) (zi (NK i j))))

  -- 1·ψ = ψ
  mv-one : (ψ : Vec F) → veq F l (mv F l (matOne F) ψ) ψ
  mv-one ψ i hi = S-delta-l F ψ i l hn hi

  -- when nothing is settled the knowledge is everything: every ψ is held
  held-all : (d : ℕ) → ¬ (nat d ≡ zer) → {NK : ZM} → zchk l NK (zone d) ≡ true → (ψ : Vec F) →
    veq F l (mv F l (lit d NK) ψ) ψ
  held-all d hd {NK} h ψ i hi =
    trans (mv-congr F l (Z18.lit-one F I l hn d hd {NK} (zchk-sound NK (zone d) h)) (λ _ _ → refl) i hi) (mv-one ψ i hi)

-- ═══ CONTROLS: the sweep computes; a false bound is refused by computation ═══
module Controls where
  -- CHSH as ±1 values: a·b + a·b' + a'·b − a'·b' over questions 0, 1 (a, a') and 2, 3 (b, b')
  chsh : List (Z2 × List ℕ)
  chsh = ((1 , 0) , 0 ∷ 2 ∷ []) ∷ ((1 , 0) , 0 ∷ 3 ∷ []) ∷ ((1 , 0) , 1 ∷ 2 ∷ []) ∷ ((0 , 1) , 1 ∷ 3 ∷ []) ∷ []

  qs : List ℕ
  qs = 0 ∷ 1 ∷ 2 ∷ 3 ∷ []

  cov : covB qs chsh ≡ true
  cov = refl

  -- at every assignment at most 2 …
  sweep-2 : allS qs (λ _ → false) (λ s → zleB (fval s chsh) (2 , 0)) ≡ true
  sweep-2 = refl

  chsh-le-2 : (s : ℕ → Bool) → zle (fval s chsh) (2 , 0)
  chsh-le-2 = classical-bound {chsh} {qs} {2 , 0} cov sweep-2

  -- … and the NEGATIVE CONTROL: "at most 1" is refused by the sweep
  not-le-1 : allS qs (λ _ → false) (λ s → zleB (fval s chsh) (1 , 0)) ≡ false
  not-le-1 = refl
