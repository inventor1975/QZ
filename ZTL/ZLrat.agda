-- ZTL.ZLrat — an LRAT checker whose soundness is a theorem: if `check` accepts a proof for a CNF, the CNF has no
-- satisfying assignment, so a SAT solver's refutation is checked by the kernel rather than trusted.
-- Twin of ../ZTL/lean/ZLrat.lean (Logik2, 2026-11-28). Option is Maybe, cond is if, Nat.beq is eqb, Nat.ble is ble,
-- k - 1 is a local monus. CHANGED ENCODING (same behaviour): rup's nested match is split into rupL (the look) and rupU
-- (the unit test); the Lit fields are lv / lneg.
module ZTL.ZLrat where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_)
open import Prelude.List using (_++_)
open import ZTL.ContextClosure using (eqb; eqb-true)

record Lit : Set where
  constructor lit
  field
    lv : ℕ
    lneg : Bool
open Lit

p n : ℕ → Lit
p v = lit v false
n v = lit v true

lval : (ℕ → Bool) → Lit → Bool
lval a l = a (lv l) !=B lneg l

csat : (ℕ → Bool) → List Lit → Bool
csat a [] = false
csat a (l ∷ c) = lval a l || csat a c

fsat : (ℕ → Bool) → List (List Lit) → Bool
fsat a [] = true
fsat a (c ∷ f) = csat a c && fsat a f

nlit : Lit → Lit
nlit l = lit (lv l) (not (lneg l))

leq : Lit → Lit → Bool
leq l m = eqb (lv l) (lv m) && (lneg l ==B lneg m)

memL : Lit → List Lit → Bool
memL l [] = false
memL l (m ∷ A) = leq l m || memL l A

isF : List Lit → Lit → Bool
isF A l = memL (nlit l) A

unk : List Lit → List Lit → List Lit
unk A [] = []
unk A (l ∷ c) = if isF A l then unk A c else (l ∷ unk A c)

negs : List Lit → List Lit
negs [] = []
negs (l ∷ c) = nlit l ∷ negs c

DB : Set
DB = List (ℕ × List Lit)

look : ℕ → DB → Maybe (List Lit)
look i [] = nothing
look i ((j , c) ∷ db) = if eqb i j then just c else look i db

del1 : ℕ → DB → DB
del1 i [] = []
del1 i ((j , c) ∷ db) = if eqb i j then del1 i db else ((j , c) ∷ del1 i db)

delAll : List ℕ → DB → DB
delAll [] db = db
delAll (i ∷ is) db = delAll is (del1 i db)

mutual
  rup : DB → List Lit → List ℕ → Bool
  rup db A [] = false
  rup db A (h ∷ hs) = rupL db A hs (look h db)

  rupL : DB → List Lit → List ℕ → Maybe (List Lit) → Bool
  rupL db A hs nothing = false
  rupL db A hs (just D) = rupU db A hs (unk A D)

  rupU : DB → List Lit → List ℕ → List Lit → Bool
  rupU db A hs [] = true
  rupU db A hs (l ∷ []) = rup db (l ∷ A) hs
  rupU db A hs (_ ∷ _ ∷ _) = false

data Step : Set where
  add : ℕ → List Lit → List ℕ → Step
  del : List ℕ → Step

isNil : List Lit → Bool
isNil [] = true
isNil (_ ∷ _) = false

check : DB → List Step → Bool
check db [] = false
check db (add i c hs ∷ ps) = if rup db (negs c) hs then (if isNil c then true else check ((i , c) ∷ db) ps) else false
check db (del ids ∷ ps) = check (delAll ids db) ps

index : ℕ → List (List Lit) → DB
index i [] = []
index i (c ∷ f) = (i , c) ∷ index (suc i) f

dsat : (ℕ → Bool) → DB → Bool
dsat a [] = true
dsat a ((_ , c) ∷ db) = csat a c && dsat a db

allT : (ℕ → Bool) → List Lit → Bool
allT a [] = true
allT a (l ∷ A) = lval a l && allT a A

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()

and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

and-i : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
and-i refl refl = refl

or-cases : {x y : Bool} → (x || y) ≡ true → (x ≡ true) ⊎ (y ≡ true)
or-cases {true} _ = inl refl
or-cases {false} h = inr h

false-ne-true' : false ≡ true → ⊥
false-ne-true' ()

beq-eq : {i j : ℕ} → eqb i j ≡ true → i ≡ j
beq-eq {i} {j} h = eqb-true i j h

bool-beq-eq : {x y : Bool} → (x ==B y) ≡ true → x ≡ y
bool-beq-eq {true} {true} _ = refl
bool-beq-eq {false} {false} _ = refl
bool-beq-eq {true} {false} ()
bool-beq-eq {false} {true} ()

leq-eq : {l m : Lit} → leq l m ≡ true → l ≡ m
leq-eq {l} {m} h = cong₂ lit (beq-eq (and-l {eqb (lv l) (lv m)} h)) (bool-beq-eq (and-r {eqb (lv l) (lv m)} h))

memL-val : (a : ℕ → Bool) (l : Lit) (A : List Lit) → allT a A ≡ true → memL l A ≡ true → lval a l ≡ true
memL-val a l [] _ ()
memL-val a l (m ∷ A) hA h with or-cases {leq l m} h
... | inl e = trans (cong (lval a) (leq-eq {l} {m} e)) (and-l {lval a m} hA)
... | inr e = memL-val a l A (and-r {lval a m} hA) e

lval-nlit : (a : ℕ → Bool) (l : Lit) → lval a (nlit l) ≡ not (lval a l)
lval-nlit a l with a (lv l) | lneg l
... | true | true = refl
... | true | false = refl
... | false | true = refl
... | false | false = refl

not-true : (b : Bool) → not b ≡ true → b ≡ false
not-true false _ = refl
not-true true ()

isF-false : (a : ℕ → Bool) (A : List Lit) (l : Lit) → allT a A ≡ true → isF A l ≡ true → lval a l ≡ false
isF-false a A l hA h = not-true (lval a l) (trans (sym (lval-nlit a l)) (memL-val a (nlit l) A hA h))

tf : true ≡ false → ⊥
tf ()

unk-nil : (a : ℕ → Bool) (A : List Lit) → allT a A ≡ true → (D : List Lit) → csat a D ≡ true → unk A D ≡ [] → ⊥
unk-nil a A hA [] hD _ = false-ne-true' hD
unk-nil a A hA (m ∷ D) hD hu = go (isF A m) refl hu
  where
  go : (b : Bool) → isF A m ≡ b → (if b then unk A D else (m ∷ unk A D)) ≡ [] → ⊥
  go false _ ()
  go true hf hu' with or-cases {lval a m} hD
  ... | inl e = tf (trans (sym e) (isF-false a A m hA hf))
  ... | inr e = unk-nil a A hA D e hu'

∷-inj : {A : Set} {x y : A} {xs ys : List A} → (x ∷ xs) ≡ (y ∷ ys) → (x ≡ y) × (xs ≡ ys)
∷-inj refl = refl , refl

unk-one : (a : ℕ → Bool) (A : List Lit) → allT a A ≡ true → (D : List Lit) (l : Lit) → csat a D ≡ true → unk A D ≡ (l ∷ []) → lval a l ≡ true
unk-one a A hA [] l () _
unk-one a A hA (m ∷ D) l hD hu = go (isF A m) refl hu
  where
  go : (b : Bool) → isF A m ≡ b → (if b then unk A D else (m ∷ unk A D)) ≡ (l ∷ []) → lval a l ≡ true
  go false _ hu' with or-cases {lval a m} hD
  ... | inl e = trans (cong (lval a) (sym (fst (∷-inj hu')))) e
  ... | inr e = ⊥-elim (unk-nil a A hA D e (snd (∷-inj hu')))
  go true hf hu' with or-cases {lval a m} hD
  ... | inl e = ⊥-elim (tf (trans (sym e) (isF-false a A m hA hf)))
  ... | inr e = unk-one a A hA D l e hu'

look-sat : (a : ℕ → Bool) (i : ℕ) (db : DB) (c : List Lit) → dsat a db ≡ true → look i db ≡ just c → csat a c ≡ true
look-sat a i [] c _ ()
look-sat a i ((j , d) ∷ db) c hd h = go (eqb i j) refl h
  where
  go : (b : Bool) → eqb i j ≡ b → (if b then just d else look i db) ≡ just c → csat a c ≡ true
  go true _ h' = trans (cong (csat a) (sym (just-inj h'))) (and-l {csat a d} hd)
  go false _ h' = look-sat a i db c (and-r {csat a d} hd) h'

rup-sound : (a : ℕ → Bool) (db : DB) → dsat a db ≡ true → (hs : List ℕ) (A : List Lit) → allT a A ≡ true → rup db A hs ≡ true → ⊥
rup-sound a db hdb [] A hA ()
rup-sound a db hdb (h ∷ hs) A hA hr = goL (look h db) refl hr
  where
  goL : (o : Maybe (List Lit)) → look h db ≡ o → rupL db A hs o ≡ true → ⊥
  goL nothing _ ()
  goL (just D) e hr' = goU (unk A D) refl hr'
    where
    hD : csat a D ≡ true
    hD = look-sat a h db D hdb e
    goU : (u : List Lit) → unk A D ≡ u → rupU db A hs u ≡ true → ⊥
    goU [] eu _ = unk-nil a A hA D hD eu
    goU (l ∷ []) eu hr'' = rup-sound a db hdb hs (l ∷ A) (and-i (unk-one a A hA D l hD eu) hA) hr''
    goU (_ ∷ _ ∷ _) _ ()

negs-allT : (a : ℕ → Bool) (c : List Lit) → csat a c ≡ false → allT a (negs c) ≡ true
negs-allT a [] _ = refl
negs-allT a (l ∷ c) h = go (lval a l) refl h
  where
  go : (b : Bool) → lval a l ≡ b → (b || csat a c) ≡ false → allT a (negs (l ∷ c)) ≡ true
  go false e h' = and-i (trans (lval-nlit a l) (cong not e)) (negs-allT a c h')
  go true e ()

add-sound : (a : ℕ → Bool) (db : DB) → dsat a db ≡ true → (c : List Lit) (hs : List ℕ) → rup db (negs c) hs ≡ true → csat a c ≡ true
add-sound a db hdb c hs h = go (csat a c) refl
  where
  go : (b : Bool) → csat a c ≡ b → csat a c ≡ true
  go true e = e
  go false e = ⊥-elim (rup-sound a db hdb hs (negs c) (negs-allT a c e) h)

del1-sat : (a : ℕ → Bool) (i : ℕ) (db : DB) → dsat a db ≡ true → dsat a (del1 i db) ≡ true
del1-sat a i [] h = h
del1-sat a i ((j , c) ∷ db) h = go (eqb i j)
  where
  go : (b : Bool) → dsat a (if b then del1 i db else ((j , c) ∷ del1 i db)) ≡ true
  go true = del1-sat a i db (and-r {csat a c} h)
  go false = and-i (and-l {csat a c} h) (del1-sat a i db (and-r {csat a c} h))

delAll-sat : (a : ℕ → Bool) (is : List ℕ) (db : DB) → dsat a db ≡ true → dsat a (delAll is db) ≡ true
delAll-sat a [] db h = h
delAll-sat a (i ∷ is) db h = delAll-sat a is (del1 i db) (del1-sat a i db h)

check-sound-db : (a : ℕ → Bool) (ps : List Step) (db : DB) → dsat a db ≡ true → check db ps ≡ true → ⊥
check-sound-db a [] db hdb ()
check-sound-db a (add i [] hs ∷ ps) db hdb h = go (rup db [] hs) refl h
  where
  go : (b : Bool) → rup db [] hs ≡ b → (if b then true else false) ≡ true → ⊥
  go true er _ = false-ne-true' (add-sound a db hdb [] hs er)
  go false _ ()
check-sound-db a (add i (l ∷ c') hs ∷ ps) db hdb h = go (rup db (negs (l ∷ c')) hs) refl h
  where
  go : (b : Bool) → rup db (negs (l ∷ c')) hs ≡ b → (if b then check ((i , l ∷ c') ∷ db) ps else false) ≡ true → ⊥
  go true er h' = check-sound-db a ps ((i , l ∷ c') ∷ db) (and-i (add-sound a db hdb (l ∷ c') hs er) hdb) h'
  go false _ ()
check-sound-db a (del ids ∷ ps) db hdb h = check-sound-db a ps (delAll ids db) (delAll-sat a ids db hdb) h

index-sat : (a : ℕ → Bool) (i : ℕ) (f : List (List Lit)) → fsat a f ≡ true → dsat a (index i f) ≡ true
index-sat a i [] _ = refl
index-sat a i (c ∷ f) h = and-i (and-l {csat a c} h) (index-sat a (suc i) f (and-r {csat a c} h))

check-sound : (f : List (List Lit)) (ps : List Step) → check (index 1 f) ps ≡ true → (a : ℕ → Bool) → fsat a f ≡ false
check-sound f ps h a = go (fsat a f) refl
  where
  go : (b : Bool) → fsat a f ≡ b → fsat a f ≡ false
  go false e = e
  go true e = ⊥-elim (check-sound-db a ps (index 1 f) (index-sat a 1 f e) h)

-- the van der Waerden instance builder (definitions; used by ZTL.ZLratVdw)
ble : ℕ → ℕ → Bool
ble zero _ = true
ble (suc _) zero = false
ble (suc a) (suc b) = ble a b

_∸_ : ℕ → ℕ → ℕ
zero ∸ _ = zero
suc m ∸ zero = suc m
suc m ∸ suc k = m ∸ k

kap : ℕ → ℕ → ℕ → List Lit
kap a d zero = []
kap a d (suc i) = p a ∷ kap (a + d) d i

clausesAt : ℕ → ℕ → ℕ → ℕ → List (List Lit)
clausesAt N k d a = (if ble (a + 2 * d) N then ((n a ∷ n (a + d) ∷ n (a + 2 * d) ∷ []) ∷ []) else [])
                 ++ (if ble (a + (k ∸ 1) * d) N then (kap a d k ∷ []) else [])

loopA : ℕ → ℕ → ℕ → ℕ → ℕ → List (List Lit)
loopA N k d _ zero = []
loopA N k d a (suc fuel) = clausesAt N k d a ++ loopA N k d (suc a) fuel

loopD : ℕ → ℕ → ℕ → ℕ → List (List Lit)
loopD N k _ zero = []
loopD N k d (suc fuel) = loopA N k d 1 N ++ loopD N k (suc d) fuel

vdw : ℕ → ℕ → List (List Lit)
vdw N k = loopD N k 1 (N ∸ 1)
