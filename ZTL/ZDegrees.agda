-- ZTL.ZDegrees — every table of ZTL is the {lower = 1}-threshold of its degrees. T is the degree [1,1], F is [0,0],
-- Z the whole [0,1]; how two statements are joined is not known (the dirty parameter). The degree of a connective's
-- result is the interval over every joint distribution keeping each argument's own degree (Boole, Fréchet). ZTL's table
-- answers T exactly when every such joint puts all its weight where the connective holds — for EVERY binary and unary
-- connective. A compound is projected NODE BY NODE, not as a whole (compound-is-node-by-node: ¬(a∧b) at Z,Z is T in
-- ZTL while some joint gives it degree 0 — the whole-formula threshold is the judge's reading, not the table's).
-- Weights are natural numbers (the threshold "all the weight" is scale-free). Twin of ../ZTL/lean/ZDegrees.lean:
-- there the proof goes through the truth table `tab` and returns to f by rfl; here it is proved for f directly
-- (allowed worlds, point masses), so `tab` / `table-projection` are not needed.
module ZTL.ZDegrees where

open import Prelude.Base
open import Prelude.Nat using (_+_)
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values

------------------------------------------------------------------------
-- The probability side

record J : Set where
  constructor mkJ
  field
    wtt wtf wft wff : ℕ
open J public

total : J → ℕ
total μ = wtt μ + wtf μ + wft μ + wff μ

sel : Bool → ℕ → ℕ
sel true n = n
sel false _ = 0

mass : (Bool → Bool → Bool) → J → ℕ
mass f μ = sel (f true true) (wtt μ) + sel (f true false) (wtf μ) + sel (f false true) (wft μ) + sel (f false false) (wff μ)

-- A value as a degree, a constraint on one marginal: w1 where true, w0 where false.
deg : V → ℕ → ℕ → Set
deg T _ w0 = w0 ≡ 0
deg F w1 _ = w1 ≡ 0
deg Z _ _ = ⊤

-- The joint keeps each argument's own degree — the Fréchet set.
adm : V → V → J → Set
adm x y μ = deg x (wtt μ + wtf μ) (wft μ + wff μ) × deg y (wtt μ + wft μ) (wtf μ + wff μ)

record J1 : Set where
  constructor mkJ1
  field
    wt wf : ℕ
open J1 public

total1 : J1 → ℕ
total1 μ = wt μ + wf μ

mass1 : (Bool → Bool) → J1 → ℕ
mass1 g μ = sel (g true) (wt μ) + sel (g false) (wf μ)

adm1 : V → J1 → Set
adm1 x μ = deg x (wt μ) (wf μ)

------------------------------------------------------------------------
-- Arithmetic, by hand

z2 : {a b : ℕ} → a + b ≡ 0 → (a ≡ 0) × (b ≡ 0)
z2 {zero} {zero} _ = refl , refl
z2 {zero} {suc _} ()
z2 {suc _} ()

------------------------------------------------------------------------
-- The ZTL side: the allowed readings

okV : V → Bool → Bool
okV T a = a
okV F a = not a
okV Z _ = true

ok-subs : (x : V) (a : Bool) → okV x a ≡ true → a ∈ subs x
ok-subs T true _ = here
ok-subs T false ()
ok-subs F true ()
ok-subs F false _ = here
ok-subs Z true _ = here
ok-subs Z false _ = there here

subs-ok : (x : V) (a : Bool) → a ∈ subs x → okV x a ≡ true
subs-ok T .true here = refl
subs-ok T a (there ())
subs-ok F .false here = refl
subs-ok F a (there ())
subs-ok Z a _ = refl

all-∈ : {A : Set} (P : A → Bool) (l : List A) → all P l ≡ true → (a : A) → a ∈ l → P a ≡ true
all-∈ P (x ∷ xs) h .x here = &&-l (P x) _ h
all-∈ P (x ∷ xs) h a (there m) = all-∈ P xs (&&-r (P x) _ h) a m

∈-all : {A : Set} (P : A → Bool) (l : List A) → ((a : A) → a ∈ l → P a ≡ true) → all P l ≡ true
∈-all P [] _ = refl
∈-all P (x ∷ xs) h with P x | h x here
... | true | _ = ∈-all P xs (λ a m → h a (there m))
... | false | ()

ifT-iff : (c : Bool) → ((if c then T else F) ≡ T) ↔ (c ≡ true)
ifT-iff true = mk↔ (λ _ → refl) (λ _ → refl)
ifT-iff false = mk↔ (λ ()) (λ ())

Allowed : (Bool → Bool → Bool) → V → V → Set
Allowed f x y = (a b : Bool) → okV x a ≡ true → okV y b ≡ true → f a b ≡ true

-- ZTL's lift answers T iff the connective holds on every allowed reading.
lift2-allowed : (f : Bool → Bool → Bool) (x y : V) → (lift2 f x y ≡ T) ↔ Allowed f x y
lift2-allowed f x y = mk↔
  (λ h a b ha hb → all-∈ (λ b' → f a b') (subs y) (all-∈ (λ a' → all (λ b' → f a' b') (subs y)) (subs x) (to (ifT-iff _) h) a (ok-subs x a ha)) b (ok-subs y b hb))
  (λ h → from (ifT-iff _) (∈-all _ (subs x) (λ a ma → ∈-all _ (subs y) (λ b mb → h a b (subs-ok x a ma) (subs-ok y b mb)))))

------------------------------------------------------------------------
-- The bridge

weight : J → Bool → Bool → ℕ
weight μ true true = wtt μ
weight μ true false = wtf μ
weight μ false true = wft μ
weight μ false false = wff μ

-- A world the degrees forbid carries no weight.
forbid-x : (x : V) (μ : J) → deg x (wtt μ + wtf μ) (wft μ + wff μ) → (a b : Bool) → okV x a ≡ false → weight μ a b ≡ 0
forbid-x T μ h false true _ = fst (z2 h)
forbid-x T μ h false false _ = snd (z2 h)
forbid-x T μ h true _ ()
forbid-x F μ h true true _ = fst (z2 h)
forbid-x F μ h true false _ = snd (z2 h)
forbid-x F μ h false _ ()
forbid-x Z μ h a b ()

forbid-y : (y : V) (μ : J) → deg y (wtt μ + wft μ) (wtf μ + wff μ) → (a b : Bool) → okV y b ≡ false → weight μ a b ≡ 0
forbid-y T μ h true false _ = fst (z2 h)
forbid-y T μ h false false _ = snd (z2 h)
forbid-y T μ h _ true ()
forbid-y F μ h true true _ = fst (z2 h)
forbid-y F μ h false true _ = snd (z2 h)
forbid-y F μ h _ false ()
forbid-y Z μ h a b ()

sel-id : (c : Bool) (n : ℕ) → (c ≡ true) ⊎ (n ≡ 0) → sel c n ≡ n
sel-id true n _ = refl
sel-id false .0 (inr refl) = refl
sel-id false n (inl ())

-- Each world: either the connective holds there, or it carries no weight.
world : (f : Bool → Bool → Bool) (x y : V) (μ : J) → adm x y μ → Allowed f x y → (a b : Bool) → sel (f a b) (weight μ a b) ≡ weight μ a b
world f x y μ (hx , hy) al a b with okV x a in ea | okV y b in eb
... | true | true = sel-id (f a b) _ (inl (al a b ea eb))
... | false | _ = sel-id (f a b) _ (inr (forbid-x x μ hx a b ea))
... | true | false = sel-id (f a b) _ (inr (forbid-y y μ hy a b eb))

-- A point mass on a world.
point : Bool → Bool → J
point true true = mkJ 1 0 0 0
point true false = mkJ 0 1 0 0
point false true = mkJ 0 0 1 0
point false false = mkJ 0 0 0 1

deg-pt1 : (x : V) → okV x true ≡ true → deg x 1 0
deg-pt1 T _ = refl
deg-pt1 F ()
deg-pt1 Z _ = tt

deg-pt0 : (x : V) → okV x false ≡ true → deg x 0 1
deg-pt0 T ()
deg-pt0 F _ = refl
deg-pt0 Z _ = tt

point-adm : (x y : V) (a b : Bool) → okV x a ≡ true → okV y b ≡ true → adm x y (point a b)
point-adm x y true true ha hb = deg-pt1 x ha , deg-pt1 y hb
point-adm x y true false ha hb = deg-pt1 x ha , deg-pt0 y hb
point-adm x y false true ha hb = deg-pt0 x ha , deg-pt1 y hb
point-adm x y false false ha hb = deg-pt0 x ha , deg-pt1' y hb
  where
  deg-pt1' : (y : V) → okV y false ≡ true → deg y 0 1
  deg-pt1' = deg-pt0

sel-0 : (c : Bool) → sel c 0 ≡ 0
sel-0 true = refl
sel-0 false = refl

sel-1 : (c : Bool) → sel c 1 ≡ 1 → c ≡ true
sel-1 true _ = refl
sel-1 false ()

-- The mass of a point is the selector of its world.
point-mass : (f : Bool → Bool → Bool) (a b : Bool) → mass f (point a b) ≡ sel (f a b) 1
point-mass f true true rewrite sel-0 (f true false) | sel-0 (f false true) | sel-0 (f false false) = +0 (sel (f true true) 1)
  where
  +0 : (n : ℕ) → n + 0 + 0 + 0 ≡ n
  +0 zero = refl
  +0 (suc n) = cong suc (+0 n)
point-mass f true false rewrite sel-0 (f true true) | sel-0 (f false true) | sel-0 (f false false) = +0 (sel (f true false) 1)
  where
  +0 : (n : ℕ) → n + 0 + 0 ≡ n
  +0 zero = refl
  +0 (suc n) = cong suc (+0 n)
point-mass f false true rewrite sel-0 (f true true) | sel-0 (f true false) | sel-0 (f false false) = +0 (sel (f false true) 1)
  where
  +0 : (n : ℕ) → n + 0 ≡ n
  +0 zero = refl
  +0 (suc n) = cong suc (+0 n)
point-mass f false false rewrite sel-0 (f true true) | sel-0 (f true false) | sel-0 (f false true) = refl

point-total : (a b : Bool) → total (point a b) ≡ 1
point-total true true = refl
point-total true false = refl
point-total false true = refl
point-total false false = refl

-- THE THEOREM: for EVERY binary connective and every pair of inputs among T, F, Z, ZTL's table answers T exactly when
-- every joint keeping the inputs' degrees gives the connective all its weight — the lower end of the Fréchet interval is 1.
projection : (f : Bool → Bool → Bool) (x y : V) → (lift2 f x y ≡ T) ↔ ((μ : J) → adm x y μ → mass f μ ≡ total μ)
projection f x y = mk↔ fwd bwd
  where
  fwd : lift2 f x y ≡ T → (μ : J) → adm x y μ → mass f μ ≡ total μ
  fwd h μ hμ = cong₂ _+_ (cong₂ _+_ (cong₂ _+_ (world f x y μ hμ al true true) (world f x y μ hμ al true false)) (world f x y μ hμ al false true))
                 (world f x y μ hμ al false false)
    where
    al = to (lift2-allowed f x y) h
  bwd : ((μ : J) → adm x y μ → mass f μ ≡ total μ) → lift2 f x y ≡ T
  bwd H = from (lift2-allowed f x y) (λ a b ha hb → sel-1 (f a b) (trans (sym (point-mass f a b)) (trans (H (point a b) (point-adm x y a b ha hb)) (point-total a b))))

------------------------------------------------------------------------
-- The same for one statement

lift1-allowed : (g : Bool → Bool) (x : V) → (lift1 g x ≡ T) ↔ ((a : Bool) → okV x a ≡ true → g a ≡ true)
lift1-allowed g x = mk↔
  (λ h a ha → all-∈ g (subs x) (to (ifT-iff _) h) a (ok-subs x a ha))
  (λ h → from (ifT-iff _) (∈-all g (subs x) (λ a ma → h a (subs-ok x a ma))))

weight1 : J1 → Bool → ℕ
weight1 μ true = wt μ
weight1 μ false = wf μ

forbid1 : (x : V) (μ : J1) → deg x (wt μ) (wf μ) → (a : Bool) → okV x a ≡ false → weight1 μ a ≡ 0
forbid1 T μ h false _ = h
forbid1 T μ h true ()
forbid1 F μ h true _ = h
forbid1 F μ h false ()
forbid1 Z μ h a ()

world1 : (g : Bool → Bool) (x : V) (μ : J1) → adm1 x μ → ((a : Bool) → okV x a ≡ true → g a ≡ true) → (a : Bool) → sel (g a) (weight1 μ a) ≡ weight1 μ a
world1 g x μ hx al a with okV x a in ea
... | true = sel-id (g a) _ (inl (al a ea))
... | false = sel-id (g a) _ (inr (forbid1 x μ hx a ea))

projection1 : (g : Bool → Bool) (x : V) → (lift1 g x ≡ T) ↔ ((μ : J1) → adm1 x μ → mass1 g μ ≡ total1 μ)
projection1 g x = mk↔ fwd bwd
  where
  fwd : lift1 g x ≡ T → (μ : J1) → adm1 x μ → mass1 g μ ≡ total1 μ
  fwd h μ hμ = cong₂ _+_ (world1 g x μ hμ al true) (world1 g x μ hμ al false)
    where
    al = to (lift1-allowed g x) h
  pt : (a : Bool) → okV x a ≡ true → (mass1 g (if a then mkJ1 1 0 else mkJ1 0 1) ≡ total1 (if a then mkJ1 1 0 else mkJ1 0 1)) → g a ≡ true
  pt true _ e = sel-1 (g true) (trans (sym (p0 (sel (g true) 1))) (trans (cong (λ t → sel (g true) 1 + t) (sym (sel-0 (g false)))) e))
    where
    p0 : (n : ℕ) → n + 0 ≡ n
    p0 zero = refl
    p0 (suc n) = cong suc (p0 n)
  pt false _ e = sel-1 (g false) (trans (cong (λ t → t + sel (g false) 1) (sym (sel-0 (g true)))) e)
  adm-pt : (a : Bool) → okV x a ≡ true → adm1 x (if a then mkJ1 1 0 else mkJ1 0 1)
  adm-pt true h = deg-pt1 x h
  adm-pt false h = deg-pt0 x h
  bwd : ((μ : J1) → adm1 x μ → mass1 g μ ≡ total1 μ) → lift1 g x ≡ T
  bwd H = from (lift1-allowed g x) (λ a ha → pt a ha (H _ (adm-pt a ha)))

-- The connectives of the code, as instances.
and-projection : (x y : V) → (zand x y ≡ T) ↔ ((μ : J) → adm x y μ → mass _&&_ μ ≡ total μ)
and-projection = projection _&&_
or-projection : (x y : V) → (zor x y ≡ T) ↔ ((μ : J) → adm x y μ → mass _||_ μ ≡ total μ)
or-projection = projection _||_
imp-projection : (x y : V) → (zimp x y ≡ T) ↔ ((μ : J) → adm x y μ → mass (λ a b → not a || b) μ ≡ total μ)
imp-projection = projection (λ a b → not a || b)
not-projection : (x : V) → (znot x ≡ T) ↔ ((μ : J1) → adm1 x μ → mass1 not μ ≡ total1 μ)
not-projection = projection1 not

-- A COMPOUND IS PROJECTED NODE BY NODE, NOT AS A WHOLE.
compound-is-node-by-node : (znot (zand Z Z) ≡ T) × Σ J (λ μ → adm Z Z μ × ¬ (mass (λ a b → not (a && b)) μ ≡ total μ))
compound-is-node-by-node = refl , mkJ 1 0 0 0 , (tt , tt) , (λ ())
