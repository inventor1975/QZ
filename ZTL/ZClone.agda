-- ZTL.ZClone — the CLONES of ZTL's greedy connectives, by tables of the nine cells. The lifted NAND and NOR are NOT
-- functionally complete (they stay in an 18-table cage); the lifted NIMP, the Zhegalkin pair (∧, ⊕) and → each
-- generate exactly the canonical clone of {¬, ∧, ∨}; ∧ alone cannot reach ¬; of the lifted binary operations the
-- four DIRECTIONAL ones reach the canonical clone, the eight others are blocked by an invariant.
-- Twin of ../ZTL/lean/ZClone.lean. `decide` becomes computation (refl) and Boolean checkers with soundness lemmas.
module ZTL.ZClone where

open import Prelude.Base
open import ZTL.Values

znand znor znimp : V → V → V
znand = lift2 (λ a b → not (a && b))
znor = lift2 (λ a b → not (a || b))
znimp = lift2 (λ a b → a && not b)

-- A binary operation's table: the nine cells (x, y) over T F Z.
record Tbl : Set where
  constructor tbl
  field
    c1 c2 c3 c4 c5 c6 c7 c8 c9 : V
open Tbl public

ofOp : (V → V → V) → Tbl
ofOp f = tbl (f T T) (f T F) (f T Z) (f F T) (f F F) (f F Z) (f Z T) (f Z F) (f Z Z)

map2 : (V → V → V) → Tbl → Tbl → Tbl
map2 g a b = tbl (g (c1 a) (c1 b)) (g (c2 a) (c2 b)) (g (c3 a) (c3 b)) (g (c4 a) (c4 b)) (g (c5 a) (c5 b))
                 (g (c6 a) (c6 b)) (g (c7 a) (c7 b)) (g (c8 a) (c8 b)) (g (c9 a) (c9 b))

map1 : (V → V) → Tbl → Tbl
map1 u a = tbl (u (c1 a)) (u (c2 a)) (u (c3 a)) (u (c4 a)) (u (c5 a)) (u (c6 a)) (u (c7 a)) (u (c8 a)) (u (c9 a))

projX projY cnstT cnstF : Tbl
projX = tbl T T T F F F Z Z Z
projY = tbl T F Z T F Z T F Z
cnstT = tbl T T T T T T T T T
cnstF = tbl F F F F F F F F F

-- What g reaches from the projections and constants.
data Reach (g : V → V → V) : Tbl → Set where
  fst' : Reach g projX
  snd' : Reach g projY
  top' : Reach g cnstT
  bot' : Reach g cnstF
  app : {a b : Tbl} → Reach g a → Reach g b → Reach g (map2 g a b)

tbl-eq-of-cells : {s t : Tbl} → c1 s ≡ c1 t → c2 s ≡ c2 t → c3 s ≡ c3 t → c4 s ≡ c4 t → c5 s ≡ c5 t →
  c6 s ≡ c6 t → c7 s ≡ c7 t → c8 s ≡ c8 t → c9 s ≡ c9 t → s ≡ t
tbl-eq-of-cells refl refl refl refl refl refl refl refl refl = refl

tblEq : Tbl → Tbl → Bool
tblEq s t = (c1 s ==V c1 t) && ((c2 s ==V c2 t) && ((c3 s ==V c3 t) && ((c4 s ==V c4 t) && ((c5 s ==V c5 t) &&
            ((c6 s ==V c6 t) && ((c7 s ==V c7 t) && ((c8 s ==V c8 t) && (c9 s ==V c9 t))))))))

tblEq-sound : (s t : Tbl) → tblEq s t ≡ true → s ≡ t
tblEq-sound (tbl a1 a2 a3 a4 a5 a6 a7 a8 a9) (tbl b1 b2 b3 b4 b5 b6 b7 b8 b9) h
  with a1 ==V b1 in e1 | a2 ==V b2 in e2 | a3 ==V b3 in e3 | a4 ==V b4 in e4 | a5 ==V b5 in e5 |
       a6 ==V b6 in e6 | a7 ==V b7 in e7 | a8 ==V b8 in e8 | a9 ==V b9 in e9
... | true | true | true | true | true | true | true | true | true =
  tbl-eq-of-cells (==V-sound a1 b1 e1) (==V-sound a2 b2 e2) (==V-sound a3 b3 e3) (==V-sound a4 b4 e4) (==V-sound a5 b5 e5)
                  (==V-sound a6 b6 e6) (==V-sound a7 b7 e7) (==V-sound a8 b8 e8) (==V-sound a9 b9 e9)
... | false | _ | _ | _ | _ | _ | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | false | _ | _ | _ | _ | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | false | _ | _ | _ | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | false | _ | _ | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | true | false | _ | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | true | true | false | _ | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | true | true | true | false | _ | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | true | true | true | true | false | _ = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()
... | true | true | true | true | true | true | true | true | false = ⊥-elim (tf h)
  where tf : ¬ (false ≡ true)
        tf ()

-- The cage: 18 tables closed under the lifted NAND and NOR.
cage : List Tbl
cage = tbl F F F F F F F F F ∷ tbl F F F F T F F F F ∷ tbl F F F T F T F F F ∷ tbl F F F T T T F F F ∷
       tbl F T F F F F F T F ∷ tbl F T F F T F F T F ∷ tbl F T F T F T F T F ∷ tbl F T F T T T F T F ∷
       tbl T F T F F F T F T ∷ tbl T F T F T F T F T ∷ tbl T F T T F T T F T ∷ tbl T F T T T T T F T ∷
       tbl T F Z T F Z T F Z ∷ tbl T T T F F F T T T ∷ tbl T T T F F F Z Z Z ∷ tbl T T T F T F T T T ∷
       tbl T T T T F T T T T ∷ tbl T T T T T T T T T ∷ []

memb : Tbl → List Tbl → Bool
memb t [] = false
memb t (h ∷ r) = if tblEq t h then true else memb t r

closedUnder : (V → V → V) → List Tbl → Bool
closedUnder g l = all (λ a → all (λ b → memb (map2 g a b) l) l) l

cage-closed-nand : closedUnder znand cage ≡ true
cage-closed-nand = refl

cage-closed-nor : closedUnder znor cage ≡ true
cage-closed-nor = refl

all-at-memb : {p : Tbl → Bool} (l : List Tbl) → all p l ≡ true → (t : Tbl) → memb t l ≡ true → p t ≡ true
all-at-memb [] _ t ()
all-at-memb {p} (h ∷ r) hall t ht with tblEq t h in e
... | true rewrite tblEq-sound t h e = &&-l (p h) _ hall
... | false = all-at-memb r (&&-r (p h) _ hall) t ht

closed-at : {g : V → V → V} {l : List Tbl} → closedUnder g l ≡ true → (a : Tbl) → memb a l ≡ true → (b : Tbl) → memb b l ≡ true →
  memb (map2 g a b) l ≡ true
closed-at {g} {l} hcl a ha b hb = all-at-memb l (all-at-memb l hcl a ha) b hb

reach-in : {g : V → V → V} {l : List Tbl} → closedUnder g l ≡ true → memb projX l ≡ true → memb projY l ≡ true →
  memb cnstT l ≡ true → memb cnstF l ≡ true → {t : Tbl} → Reach g t → memb t l ≡ true
reach-in hcl hX hY hT hF fst' = hX
reach-in hcl hX hY hT hF snd' = hY
reach-in hcl hX hY hT hF top' = hT
reach-in hcl hX hY hT hF bot' = hF
reach-in {g} {l} hcl hX hY hT hF (app {a} {b} ra rb) = closed-at {g} {l} hcl a (reach-in {g} {l} hcl hX hY hT hF ra) b (reach-in {g} {l} hcl hX hY hT hF rb)

reach-nand-in-cage : {t : Tbl} → Reach znand t → memb t cage ≡ true
reach-nand-in-cage = reach-in {znand} {cage} cage-closed-nand refl refl refl refl

reach-nor-in-cage : {t : Tbl} → Reach znor t → memb t cage ≡ true
reach-nor-in-cage = reach-in {znor} {cage} cage-closed-nor refl refl refl refl

-- NAND AND NOR ARE NOT FUNCTIONALLY COMPLETE.
nand-cannot-and : ¬ Reach znand (ofOp zand)
nand-cannot-and h with reach-nand-in-cage h
... | ()
nand-cannot-or : ¬ Reach znand (ofOp zor)
nand-cannot-or h with reach-nand-in-cage h
... | ()
nor-cannot-and : ¬ Reach znor (ofOp zand)
nor-cannot-and h with reach-nor-in-cage h
... | ()
nor-cannot-or : ¬ Reach znor (ofOp zor)
nor-cannot-or h with reach-nor-in-cage h
... | ()

notTbl : Tbl
notTbl = ofOp (λ x _ → znot x)

substR : {g : V → V → V} {s t : Tbl} → s ≡ t → Reach g s → Reach g t
substR refl r = r

nand-reaches-not : Reach znand notTbl
nand-reaches-not = substR refl (app fst' fst')
nor-reaches-not : Reach znor notTbl
nor-reaches-not = substR refl (app fst' fst')
nimp-reaches-not : Reach znimp notTbl
nimp-reaches-not = substR refl (app top' fst')
nimp-reaches-and : Reach znimp (ofOp zand)
nimp-reaches-and = substR refl (app fst' (app fst' (app snd' bot')))
nimp-reaches-or : Reach znimp (ofOp zor)
nimp-reaches-or = substR refl (app top' (app (app top' (app fst' bot')) (app snd' bot')))

-- The canonical clone {¬, ∧, ∨} and the Zhegalkin clone {∧, ⊕}.
data ReachC : Tbl → Set where
  fst' : ReachC projX
  snd' : ReachC projY
  top' : ReachC cnstT
  bot' : ReachC cnstF
  nots : {a : Tbl} → ReachC a → ReachC (map1 znot a)
  ands : {a b : Tbl} → ReachC a → ReachC b → ReachC (map2 zand a b)
  ors : {a b : Tbl} → ReachC a → ReachC b → ReachC (map2 zor a b)

data ReachZh : Tbl → Set where
  fst' : ReachZh projX
  snd' : ReachZh projY
  top' : ReachZh cnstT
  bot' : ReachZh cnstF
  ands : {a b : Tbl} → ReachZh a → ReachZh b → ReachZh (map2 zand a b)
  xors : {a b : Tbl} → ReachZh a → ReachZh b → ReachZh (map2 zxor a b)

cell-not-nimp : (v : V) → znimp T v ≡ znot v
cell-not-nimp = enum₁ (znimp T) znot refl
cell-and-nimp : (x y : V) → znimp x (znimp x (znimp y F)) ≡ zand x y
cell-and-nimp = enum₂ (λ x y → znimp x (znimp x (znimp y F))) zand refl
cell-or-nimp : (x y : V) → znimp T (znimp (znimp T (znimp x F)) (znimp y F)) ≡ zor x y
cell-or-nimp = enum₂ (λ x y → znimp T (znimp (znimp T (znimp x F)) (znimp y F))) zor refl
cell-nimp-canon : (x y : V) → zand x (znot y) ≡ znimp x y
cell-nimp-canon = enum₂ (λ x y → zand x (znot y)) znimp refl
cell-not-zh : (v : V) → zxor v T ≡ znot v
cell-not-zh = enum₁ (λ v → zxor v T) znot refl
cell-or-zh : (x y : V) → zxor (zand x x) (zxor y (zand x y)) ≡ zor x y
cell-or-zh = enum₂ (λ x y → zxor (zand x x) (zxor y (zand x y))) zor refl
cell-xor-canon : (x y : V) → zor (zand x (znot y)) (zand (znot x) y) ≡ zxor x y
cell-xor-canon = enum₂ (λ x y → zor (zand x (znot y)) (zand (znot x) y)) zxor refl

-- Lift a cellwise law to tables.
tbl1 : {u w : V → V} → ((v : V) → u v ≡ w v) → (a : Tbl) → map1 u a ≡ map1 w a
tbl1 e a = tbl-eq-of-cells (e _) (e _) (e _) (e _) (e _) (e _) (e _) (e _) (e _)

tbl2 : (P Q : V → V → V) → ((x y : V) → P x y ≡ Q x y) → (a b : Tbl) →
  tbl (P (c1 a) (c1 b)) (P (c2 a) (c2 b)) (P (c3 a) (c3 b)) (P (c4 a) (c4 b)) (P (c5 a) (c5 b)) (P (c6 a) (c6 b)) (P (c7 a) (c7 b)) (P (c8 a) (c8 b)) (P (c9 a) (c9 b))
  ≡ tbl (Q (c1 a) (c1 b)) (Q (c2 a) (c2 b)) (Q (c3 a) (c3 b)) (Q (c4 a) (c4 b)) (Q (c5 a) (c5 b)) (Q (c6 a) (c6 b)) (Q (c7 a) (c7 b)) (Q (c8 a) (c8 b)) (Q (c9 a) (c9 b))
tbl2 P Q e a b = tbl-eq-of-cells (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _) (e _ _)

substC : {s t : Tbl} → s ≡ t → ReachC s → ReachC t
substC refl r = r

substZh : {s t : Tbl} → s ≡ t → ReachZh s → ReachZh t
substZh refl r = r

-- NIMP GENERATES THE CANONICAL CLONE, and conversely.
nimp-subsumes-canon : {t : Tbl} → ReachC t → Reach znimp t
nimp-subsumes-canon fst' = fst'
nimp-subsumes-canon snd' = snd'
nimp-subsumes-canon top' = top'
nimp-subsumes-canon bot' = bot'
nimp-subsumes-canon (nots {a} h) = substR (tbl2 (λ _ y → znimp T y) (λ _ y → znot y) (λ _ y → cell-not-nimp y) cnstT a) (app top' (nimp-subsumes-canon h))
nimp-subsumes-canon (ands {a} {b} ha hb) =
  substR (tbl2 (λ x y → znimp x (znimp x (znimp y F))) zand cell-and-nimp a b)
    (app (nimp-subsumes-canon ha) (app (nimp-subsumes-canon ha) (app (nimp-subsumes-canon hb) bot')))
nimp-subsumes-canon (ors {a} {b} ha hb) =
  substR (tbl2 (λ x y → znimp T (znimp (znimp T (znimp x F)) (znimp y F))) zor cell-or-nimp a b)
    (app top' (app (app top' (app (nimp-subsumes-canon ha) bot')) (app (nimp-subsumes-canon hb) bot')))

canon-subsumes-nimp : {t : Tbl} → Reach znimp t → ReachC t
canon-subsumes-nimp fst' = fst'
canon-subsumes-nimp snd' = snd'
canon-subsumes-nimp top' = top'
canon-subsumes-nimp bot' = bot'
canon-subsumes-nimp (app {a} {b} ha hb) = substC (tbl2 (λ x y → zand x (znot y)) znimp cell-nimp-canon a b) (ands (canon-subsumes-nimp ha) (nots (canon-subsumes-nimp hb)))

nimp-clone-eq : (t : Tbl) → Reach znimp t ↔ ReachC t
nimp-clone-eq _ = mk↔ canon-subsumes-nimp nimp-subsumes-canon

zh-subsumes-canon : {t : Tbl} → ReachC t → ReachZh t
zh-subsumes-canon fst' = fst'
zh-subsumes-canon snd' = snd'
zh-subsumes-canon top' = top'
zh-subsumes-canon bot' = bot'
zh-subsumes-canon (nots {a} h) = substZh (tbl2 (λ x _ → zxor x T) (λ x _ → znot x) (λ x _ → cell-not-zh x) a cnstT) (xors (zh-subsumes-canon h) top')
zh-subsumes-canon (ands ha hb) = ands (zh-subsumes-canon ha) (zh-subsumes-canon hb)
zh-subsumes-canon (ors {a} {b} ha hb) =
  substZh (tbl2 (λ x y → zxor (zand x x) (zxor y (zand x y))) zor cell-or-zh a b)
    (xors (ands (zh-subsumes-canon ha) (zh-subsumes-canon ha)) (xors (zh-subsumes-canon hb) (ands (zh-subsumes-canon ha) (zh-subsumes-canon hb))))

canon-subsumes-zh : {t : Tbl} → ReachZh t → ReachC t
canon-subsumes-zh fst' = fst'
canon-subsumes-zh snd' = snd'
canon-subsumes-zh top' = top'
canon-subsumes-zh bot' = bot'
canon-subsumes-zh (ands ha hb) = ands (canon-subsumes-zh ha) (canon-subsumes-zh hb)
canon-subsumes-zh (xors {a} {b} ha hb) =
  substC (tbl2 (λ x y → zor (zand x (znot y)) (zand (znot x) y)) zxor cell-xor-canon a b)
    (ors (ands (canon-subsumes-zh ha) (nots (canon-subsumes-zh hb))) (ands (nots (canon-subsumes-zh ha)) (canon-subsumes-zh hb)))

zhegalkin-clone-eq : (t : Tbl) → ReachZh t ↔ ReachC t
zhegalkin-clone-eq _ = mk↔ canon-subsumes-zh zh-subsumes-canon

nimp-eq-zhegalkin : (t : Tbl) → Reach znimp t ↔ ReachZh t
nimp-eq-zhegalkin t = mk↔ (λ h → zh-subsumes-canon (canon-subsumes-nimp h)) (λ h → nimp-subsumes-canon (canon-subsumes-zh h))

-- ∧ alone cannot reach ¬.
andCage : List Tbl
andCage = tbl F F F F F F F F F ∷ tbl T F F F F F F F F ∷ tbl T F F T F F T F F ∷ tbl T F Z T F Z T F Z ∷
          tbl T T T F F F F F F ∷ tbl T T T F F F Z Z Z ∷ tbl T T T T T T T T T ∷ []

andCage-closed : closedUnder zand andCage ≡ true
andCage-closed = refl

reach-and-in-cage : {t : Tbl} → Reach zand t → memb t andCage ≡ true
reach-and-in-cage = reach-in {zand} {andCage} andCage-closed refl refl refl refl

and-cannot-not : ¬ Reach zand notTbl
and-cannot-not h with reach-and-in-cage h
... | ()

-- → GENERATES THE CANONICAL CLONE, and conversely.
cell-not-imp : (v : V) → zimp v F ≡ znot v
cell-not-imp = enum₁ (λ v → zimp v F) znot refl
cell-and-imp : (x y : V) → zimp (zimp (zimp x y) (zimp (zimp T x) F)) F ≡ zand x y
cell-and-imp = enum₂ (λ x y → zimp (zimp (zimp x y) (zimp (zimp T x) F)) F) zand refl
cell-or-imp : (x y : V) → zimp (zimp (zimp T x) y) y ≡ zor x y
cell-or-imp = enum₂ (λ x y → zimp (zimp (zimp T x) y) y) zor refl
cell-imp-canon : (x y : V) → zor (znot x) y ≡ zimp x y
cell-imp-canon = enum₂ (λ x y → zor (znot x) y) zimp refl

imp-subsumes-canon : {t : Tbl} → ReachC t → Reach zimp t
imp-subsumes-canon fst' = fst'
imp-subsumes-canon snd' = snd'
imp-subsumes-canon top' = top'
imp-subsumes-canon bot' = bot'
imp-subsumes-canon (nots {a} h) = substR (tbl2 (λ x _ → zimp x F) (λ x _ → znot x) (λ x _ → cell-not-imp x) a cnstF) (app (imp-subsumes-canon h) bot')
imp-subsumes-canon (ands {a} {b} ha hb) =
  substR (tbl2 (λ x y → zimp (zimp (zimp x y) (zimp (zimp T x) F)) F) zand cell-and-imp a b)
    (app (app (app (imp-subsumes-canon ha) (imp-subsumes-canon hb)) (app (app top' (imp-subsumes-canon ha)) bot')) bot')
imp-subsumes-canon (ors {a} {b} ha hb) =
  substR (tbl2 (λ x y → zimp (zimp (zimp T x) y) y) zor cell-or-imp a b)
    (app (app (app top' (imp-subsumes-canon ha)) (imp-subsumes-canon hb)) (imp-subsumes-canon hb))

canon-subsumes-imp : {t : Tbl} → Reach zimp t → ReachC t
canon-subsumes-imp fst' = fst'
canon-subsumes-imp snd' = snd'
canon-subsumes-imp top' = top'
canon-subsumes-imp bot' = bot'
canon-subsumes-imp (app {a} {b} ha hb) = substC (tbl2 (λ x y → zor (znot x) y) zimp cell-imp-canon a b) (ors (nots (canon-subsumes-imp ha)) (canon-subsumes-imp hb))

imp-clone-eq : (t : Tbl) → Reach zimp t ↔ ReachC t
imp-clone-eq _ = mk↔ canon-subsumes-imp imp-subsumes-canon

------------------------------------------------------------------------
-- The lifted binary operations: which reach the canonical clone

mkF : Bool → Bool → Bool → Bool → Bool → Bool → Bool
mkF b00 b01 b10 b11 false false = b00
mkF b00 b01 b10 b11 false true = b01
mkF b00 b01 b10 b11 true false = b10
mkF b00 b01 b10 b11 true true = b11

liftNegDiffers : Bool → Bool → Bool → Bool → Bool
liftNegDiffers b00 b01 b10 b11 =
  d T T || d T F || d T Z || d F T || d F F || d F Z || d Z T || d Z F || d Z Z
  where
  d : V → V → Bool
  d a b = not (lift2 (λ x y → not (mkF b00 b01 b10 b11 x y)) a b ==V znot (lift2 (mkF b00 b01 b10 b11) a b))

-- The lift of a negated non-constant connective differs from the negated lift.
negated-lift-differs : (b00 b01 b10 b11 : Bool) → ((b00 ==B b01) && (b01 ==B b10) && (b10 ==B b11)) ≡ false → liftNegDiffers b00 b01 b10 b11 ≡ true
negated-lift-differs true true true true = λ ()
negated-lift-differs true true true false = λ _ → refl
negated-lift-differs true true false true = λ _ → refl
negated-lift-differs true true false false = λ _ → refl
negated-lift-differs true false true true = λ _ → refl
negated-lift-differs true false true false = λ _ → refl
negated-lift-differs true false false true = λ _ → refl
negated-lift-differs true false false false = λ _ → refl
negated-lift-differs false true true true = λ _ → refl
negated-lift-differs false true true false = λ _ → refl
negated-lift-differs false true false true = λ _ → refl
negated-lift-differs false true false false = λ _ → refl
negated-lift-differs false false true true = λ _ → refl
negated-lift-differs false false true false = λ _ → refl
negated-lift-differs false false false true = λ _ → refl
negated-lift-differs false false false false = λ ()

negated-lift-constants : (liftNegDiffers true true true true ≡ false) × (liftNegDiffers false false false false ≡ false)
negated-lift-constants = refl , refl

two-nands : (znand Z T ≡ F) × (znot (zand Z T) ≡ T)
two-nands = refl , refl

reach-congr : {g h : V → V → V} → ((x y : V) → g x y ≡ h x y) → {t : Tbl} → Reach g t → Reach h t
reach-congr e fst' = fst'
reach-congr e snd' = snd'
reach-congr e top' = top'
reach-congr e bot' = bot'
reach-congr {g} {h} e (app {a} {b} ra rb) = substR (tbl2 h g (λ x y → sym (e x y)) a b) (app (reach-congr e ra) (reach-congr e rb))

reach-swap : {g : V → V → V} {t : Tbl} → Reach g t → Reach (λ x y → g y x) t
reach-swap fst' = fst'
reach-swap snd' = snd'
reach-swap top' = top'
reach-swap bot' = bot'
reach-swap (app ra rb) = app (reach-swap rb) (reach-swap ra)

-- Invariants: a binary relation on two cells preserved by g; the affine relation on four cells.
reach-inv13 : (g : V → V → V) (R : V → V → Bool) → ((x y u w : V) → R x y ≡ true → R u w ≡ true → R (g x u) (g y w) ≡ true) →
  R (c1 projX) (c3 projX) ≡ true → R (c1 projY) (c3 projY) ≡ true → R T T ≡ true → R F F ≡ true → {t : Tbl} → Reach g t → R (c1 t) (c3 t) ≡ true
reach-inv13 g R hcl hX hY hT hF fst' = hX
reach-inv13 g R hcl hX hY hT hF snd' = hY
reach-inv13 g R hcl hX hY hT hF top' = hT
reach-inv13 g R hcl hX hY hT hF bot' = hF
reach-inv13 g R hcl hX hY hT hF (app ra rb) = hcl _ _ _ _ (reach-inv13 g R hcl hX hY hT hF ra) (reach-inv13 g R hcl hX hY hT hF rb)

reach-inv14 : (g : V → V → V) (R : V → V → Bool) → ((x y u w : V) → R x y ≡ true → R u w ≡ true → R (g x u) (g y w) ≡ true) →
  R (c1 projX) (c4 projX) ≡ true → R (c1 projY) (c4 projY) ≡ true → R T T ≡ true → R F F ≡ true → {t : Tbl} → Reach g t → R (c1 t) (c4 t) ≡ true
reach-inv14 g R hcl hX hY hT hF fst' = hX
reach-inv14 g R hcl hX hY hT hF snd' = hY
reach-inv14 g R hcl hX hY hT hF top' = hT
reach-inv14 g R hcl hX hY hT hF bot' = hF
reach-inv14 g R hcl hX hY hT hF (app ra rb) = hcl _ _ _ _ (reach-inv14 g R hcl hX hY hT hF ra) (reach-inv14 g R hcl hX hY hT hF rb)

notZ : V → Bool
notZ x = not (x ==V Z)

isTv : V → Bool
isTv x = x ==V T

affine4 : V → V → V → V → Bool
affine4 a b c d = (notZ a && notZ b && notZ c && notZ d) && (((isTv a !=B isTv b) !=B (isTv c !=B isTv d)) ==B false)

reach-affine : (g : V → V → V) →
  ((x1 x2 x3 x4 y1 y2 y3 y4 : V) → affine4 x1 x2 x3 x4 ≡ true → affine4 y1 y2 y3 y4 ≡ true → affine4 (g x1 y1) (g x2 y2) (g x3 y3) (g x4 y4) ≡ true) →
  {t : Tbl} → Reach g t → affine4 (c1 t) (c2 t) (c4 t) (c5 t) ≡ true
reach-affine g hcl fst' = refl
reach-affine g hcl snd' = refl
reach-affine g hcl top' = refl
reach-affine g hcl bot' = refl
reach-affine g hcl (app ra rb) = hcl _ _ _ _ _ _ _ _ (reach-affine g hcl ra) (reach-affine g hcl rb)

Rge Rtz : V → V → Bool
Rge x y = (x ==V y) || ((x ==V T) && (y ==V F))
Rtz x y = (x ==V y) || ((x ==V T) && (y ==V Z))

lf : Bool → Bool → Bool → Bool → V → V → V
lf b00 b01 b10 b11 = lift2 (mkF b00 b01 b10 b11)

-- Boolean checkers for the closure hypotheses, with soundness.
impB : (a b : Bool) → (not a || b) ≡ true → a ≡ true → b ≡ true
impB true b h _ = h
impB false b _ ()

module _ (g : V → V → V) (R : V → V → Bool) where
  Q3 : V → V → V → V → Bool
  Q3 x y u w = not (R x y && R u w) || R (g x u) (g y w)
  Q2 : V → V → V → Bool
  Q2 x y u = allV (Q3 x y u)
  Q1 : V → V → Bool
  Q1 x y = allV (Q2 x y)
  Q0 : V → Bool
  Q0 x = allV (Q1 x)

  cl2 : Bool
  cl2 = allV Q0

  cl2-sound : cl2 ≡ true → (x y u w : V) → R x y ≡ true → R u w ≡ true → R (g x u) (g y w) ≡ true
  cl2-sound h x y u w hxy huw = impB (R x y && R u w) _ c (lemma hxy huw)
    where
    c = allV-sound (Q3 x y u) (allV-sound (Q2 x y) (allV-sound (Q1 x) (allV-sound Q0 h x) y) u) w
    lemma : R x y ≡ true → R u w ≡ true → (R x y && R u w) ≡ true
    lemma a b rewrite a | b = refl

module _ (g : V → V → V) where
  A8 : V → V → V → V → V → V → V → V → Bool
  A8 x1 x2 x3 x4 y1 y2 y3 y4 = not (affine4 x1 x2 x3 x4 && affine4 y1 y2 y3 y4) || affine4 (g x1 y1) (g x2 y2) (g x3 y3) (g x4 y4)
  A7 : V → V → V → V → V → V → V → Bool
  A7 x1 x2 x3 x4 y1 y2 y3 = allV (A8 x1 x2 x3 x4 y1 y2 y3)
  A6 : V → V → V → V → V → V → Bool
  A6 x1 x2 x3 x4 y1 y2 = allV (A7 x1 x2 x3 x4 y1 y2)
  A5 : V → V → V → V → V → Bool
  A5 x1 x2 x3 x4 y1 = allV (A6 x1 x2 x3 x4 y1)
  A4 : V → V → V → V → Bool
  A4 x1 x2 x3 x4 = allV (A5 x1 x2 x3 x4)
  A3 : V → V → V → Bool
  A3 x1 x2 x3 = allV (A4 x1 x2 x3)
  A2 : V → V → Bool
  A2 x1 x2 = allV (A3 x1 x2)
  A1 : V → Bool
  A1 x1 = allV (A2 x1)

  cl4 : Bool
  cl4 = allV A1

  cl4-sound : cl4 ≡ true → (x1 x2 x3 x4 y1 y2 y3 y4 : V) → affine4 x1 x2 x3 x4 ≡ true → affine4 y1 y2 y3 y4 ≡ true →
    affine4 (g x1 y1) (g x2 y2) (g x3 y3) (g x4 y4) ≡ true
  cl4-sound h x1 x2 x3 x4 y1 y2 y3 y4 hx hy = impB (affine4 x1 x2 x3 x4 && affine4 y1 y2 y3 y4) _ c (lemma hx hy)
    where
    c = allV-sound (A8 x1 x2 x3 x4 y1 y2 y3) (allV-sound (A7 x1 x2 x3 x4 y1 y2) (allV-sound (A6 x1 x2 x3 x4 y1)
          (allV-sound (A5 x1 x2 x3 x4) (allV-sound (A4 x1 x2 x3) (allV-sound (A3 x1 x2) (allV-sound (A2 x1)
            (allV-sound A1 h x1) x2) x3) x4) y1) y2) y3) y4
    lemma : affine4 x1 x2 x3 x4 ≡ true → affine4 y1 y2 y3 y4 ≡ true → (affine4 x1 x2 x3 x4 && affine4 y1 y2 y3 y4) ≡ true
    lemma a b rewrite a | b = refl

by13 : (b00 b01 b10 b11 : Bool) (t : Tbl) → cl2 (lf b00 b01 b10 b11) Rtz ≡ true → Rtz (c1 t) (c3 t) ≡ false → ¬ Reach (lf b00 b01 b10 b11) t
by13 b00 b01 b10 b11 t hc hn r = ft (trans (sym hn) (reach-inv13 (lf b00 b01 b10 b11) Rtz (cl2-sound (lf b00 b01 b10 b11) Rtz hc) refl refl refl refl r))
  where ft : ¬ (false ≡ true)
        ft ()

by14 : (b00 b01 b10 b11 : Bool) (t : Tbl) → cl2 (lf b00 b01 b10 b11) Rge ≡ true → Rge (c1 t) (c4 t) ≡ false → ¬ Reach (lf b00 b01 b10 b11) t
by14 b00 b01 b10 b11 t hc hn r = ft (trans (sym hn) (reach-inv14 (lf b00 b01 b10 b11) Rge (cl2-sound (lf b00 b01 b10 b11) Rge hc) refl refl refl refl r))
  where ft : ¬ (false ≡ true)
        ft ()

byAff : (b00 b01 b10 b11 : Bool) (t : Tbl) → cl4 (lf b00 b01 b10 b11) ≡ true → affine4 (c1 t) (c2 t) (c4 t) (c5 t) ≡ false → ¬ Reach (lf b00 b01 b10 b11) t
byAff b00 b01 b10 b11 t hc hn r = ft (trans (sym hn) (reach-affine (lf b00 b01 b10 b11) (cl4-sound (lf b00 b01 b10 b11) hc) r))
  where ft : ¬ (false ≡ true)
        ft ()

-- THE EIGHT NON-DIRECTIONAL LIFTED OPERATIONS ARE INCOMPLETE (which invariant blocks which: computed).
nondirectional-incomplete :
  (¬ Reach (lf false false false false) (ofOp zand)) × (¬ Reach (lf true true true true) (ofOp zand)) ×
  (¬ Reach (lf true false false false) (ofOp zand)) × (¬ Reach (lf true true true false) (ofOp zand)) ×
  (¬ Reach (lf true false true false) (ofOp zand)) × (¬ Reach (lf true true false false) (ofOp zand)) ×
  (¬ Reach (lf false false false true) notTbl) × (¬ Reach (lf false true true true) notTbl) ×
  (¬ Reach (lf false false true true) notTbl) × (¬ Reach (lf false true false true) notTbl) ×
  (¬ Reach (lf false true true false) (ofOp zand)) × (¬ Reach (lf true false false true) (ofOp zand))
nondirectional-incomplete =
  by13 false false false false _ refl refl , by13 true true true true _ refl refl ,
  by13 true false false false _ refl refl , by13 true true true false _ refl refl ,
  by13 true false true false _ refl refl , by13 true true false false _ refl refl ,
  by14 false false false true _ refl refl , by14 false true true true _ refl refl ,
  by14 false false true true _ refl refl , by14 false true false true _ refl refl ,
  byAff false true true false _ refl refl , byAff true false false true _ refl refl

-- THE FOUR DIRECTIONAL LIFTED OPERATIONS REACH THE CANONICAL CLONE.
directional-complete :
  ((t : Tbl) → ReachC t → Reach (lf true true false true) t) × ((t : Tbl) → ReachC t → Reach (lf true false true true) t) ×
  ((t : Tbl) → ReachC t → Reach (lf false false true false) t) × ((t : Tbl) → ReachC t → Reach (lf false true false false) t)
directional-complete =
  (λ t h → reach-congr {g = zimp} (enum₂ zimp (lf true true false true) refl) (imp-subsumes-canon h)) ,
  (λ t h → reach-congr {g = λ x y → zimp y x} (enum₂ (λ x y → zimp y x) (lf true false true true) refl) (reach-swap (imp-subsumes-canon h))) ,
  (λ t h → reach-congr {g = znimp} (enum₂ znimp (lf false false true false) refl) (nimp-subsumes-canon h)) ,
  (λ t h → reach-congr {g = λ x y → znimp y x} (enum₂ (λ x y → znimp y x) (lf false true false false) refl) (reach-swap (nimp-subsumes-canon h)))
