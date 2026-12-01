-- ZTL.ZGames — two adversaries, one principle. A dirty parameter belongs to an adversary who sets every read of
-- it so as to make the verdict false; reads are addressed by their path in the formula tree (left = false,
-- right = true), so different occurrences are different reads.
--   scope = the whole formula  → the forced reading (formula-scope-is-forced)
--   scope = each check         → ZTL                (check-scope-is-ztl)
-- Twin of ../ZTL/lean/ZGames.lean. Lean's per-connective `decide` lemmas (negS…xnorE) are the generic
-- ZRead.ok-comb / ok-neg here and combE / negE below; glue0/glue1 are pointwise (no function extensionality).
module ZTL.ZGames where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead

atomPlay : V → Bool → Bool
atomPlay T _ = true
atomPlay F _ = false
atomPlay Z b = b

-- Classical value of φ when the adversary's strategy σ answers every dirty read.
play : (ℕ → V) → (List Bool → Bool) → Fm → Bool
play v σ (atom n) = atomPlay (v n) (σ [])
play v σ top = true
play v σ bot = false
play v σ (neg φ) = not (play v (λ p → σ (false ∷ p)) φ)
play v σ (conj φ ψ) = play v (λ p → σ (false ∷ p)) φ && play v (λ p → σ (true ∷ p)) ψ
play v σ (disj φ ψ) = play v (λ p → σ (false ∷ p)) φ || play v (λ p → σ (true ∷ p)) ψ
play v σ (imp φ ψ) = not (play v (λ p → σ (false ∷ p)) φ) || play v (λ p → σ (true ∷ p)) ψ
play v σ (xor φ ψ) = play v (λ p → σ (false ∷ p)) φ !=B play v (λ p → σ (true ∷ p)) ψ
play v σ (xnor φ ψ) = play v (λ p → σ (false ∷ p)) φ ==B play v (λ p → σ (true ∷ p)) ψ

SafeFormula : (ℕ → V) → Fm → Set
SafeFormula v φ = (σ : List Bool → Bool) → play v σ φ ≡ true

AdvReach : (ℕ → V) → Fm → Bool → Set
AdvReach v φ b = Σ (List Bool → Bool) (λ σ → play v σ φ ≡ b)

glue : (List Bool → Bool) → (List Bool → Bool) → List Bool → Bool
glue σ₀ σ₁ (false ∷ p) = σ₀ p
glue σ₀ σ₁ (true ∷ p) = σ₁ p
glue σ₀ σ₁ [] = σ₀ []

glue0 : (σ₀ σ₁ : List Bool → Bool) (p : List Bool) → glue σ₀ σ₁ (false ∷ p) ≡ σ₀ p
glue0 σ₀ σ₁ p = refl
glue1 : (σ₀ σ₁ : List Bool → Bool) (p : List Bool) → glue σ₀ σ₁ (true ∷ p) ≡ σ₁ p
glue1 σ₀ σ₁ p = refl

atomS : (x : V) (b : Bool) → ok (atomPlay x b) (atomR x) ≡ true
atomS T _ = refl
atomS F _ = refl
atomS Z true = refl
atomS Z false = refl

-- The strategy restricted to the left / right subtree.
L R : (List Bool → Bool) → List Bool → Bool
L σ p = σ (false ∷ p)
R σ p = σ (true ∷ p)

-- SOUNDNESS: whatever the adversary does, the value it gets is one the dirty reading allows.
play-sound : (v : ℕ → V) (φ : Fm) (σ : List Bool → Bool) → ok (play v σ φ) (rd v φ) ≡ true
play-sound v (atom n) σ = atomS (v n) (σ [])
play-sound v top σ = refl
play-sound v bot σ = refl
play-sound v (neg φ) σ = ok-neg (play v (L σ) φ) (rd v φ) (play-sound v φ (L σ))
play-sound v (conj φ ψ) σ = ok-comb _&&_ (play v (L σ) φ) (play v (R σ) ψ) (rd v φ) (rd v ψ) (play-sound v φ (L σ)) (play-sound v ψ (R σ))
play-sound v (disj φ ψ) σ = ok-comb _||_ (play v (L σ) φ) (play v (R σ) ψ) (rd v φ) (rd v ψ) (play-sound v φ (L σ)) (play-sound v ψ (R σ))
play-sound v (imp φ ψ) σ = ok-comb (λ a b → not a || b) (play v (L σ) φ) (play v (R σ) ψ) (rd v φ) (rd v ψ) (play-sound v φ (L σ)) (play-sound v ψ (R σ))
play-sound v (xor φ ψ) σ = ok-comb _!=B_ (play v (L σ) φ) (play v (R σ) ψ) (rd v φ) (rd v ψ) (play-sound v φ (L σ)) (play-sound v ψ (R σ))
play-sound v (xnor φ ψ) σ = ok-comb _==B_ (play v (L σ) φ) (play v (R σ) ψ) (rd v φ) (rd v ψ) (play-sound v φ (L σ)) (play-sound v ψ (R σ))

anyTF-ex : (h : Bool → Bool) → anyTF h ≡ true → Σ Bool (λ a → h a ≡ true)
anyTF-ex h e with h true in ht
... | true = true , ht
... | false = false , e

not-true : (b : Bool) → not b ≡ true → b ≡ false
not-true false _ = refl
not-true true ()

-- Every value the reading allows for a binary connective comes from allowed values of the arguments.
combE : (g : Bool → Bool → Bool) (b : Bool) (p q : Pair) → ok b (comb g p q) ≡ true →
  Σ Bool (λ a → Σ Bool (λ c → (ok a p ≡ true) × (ok c q ≡ true) × (g a c ≡ b)))
combE g true p q h with anyTF-ex (λ a → anyTF (λ c → ok a p && ok c q && g a c)) h
... | a , h1 with anyTF-ex (λ c → ok a p && ok c q && g a c) h1
...   | c , h2 = a , c , &&-l _ _ h2 , &&-l _ _ (&&-r (ok a p) _ h2) , &&-r (ok c q) _ (&&-r (ok a p) _ h2)
combE g false p q h with anyTF-ex (λ a → anyTF (λ c → ok a p && ok c q && not (g a c))) h
... | a , h1 with anyTF-ex (λ c → ok a p && ok c q && not (g a c)) h1
...   | c , h2 = a , c , &&-l _ _ h2 , &&-l _ _ (&&-r (ok a p) _ h2) , not-true (g a c) (&&-r (ok c q) _ (&&-r (ok a p) _ h2))

negE : (b : Bool) (p : Pair) → ok b (snd p , fst p) ≡ true → ok (not b) p ≡ true
negE true p h = h
negE false p h = h

atomE : (x : V) (b : Bool) → ok b (atomR x) ≡ true → atomPlay x b ≡ b
atomE T true _ = refl
atomE T false ()
atomE F true ()
atomE F false _ = refl
atomE Z b _ = refl

not-not : (b : Bool) → not (not b) ≡ b
not-not true = refl
not-not false = refl

Reach : (ℕ → V) → Fm → Set
Reach v φ = (b : Bool) → ok b (rd v φ) ≡ true → AdvReach v φ b

binC : (v : ℕ → V) (g : Bool → Bool → Bool) (φ ψ : Fm) (b : Bool) → ok b (comb g (rd v φ) (rd v ψ)) ≡ true →
  Reach v φ → Reach v ψ →
  Σ (List Bool → Bool) (λ σ → g (play v (λ p → σ (false ∷ p)) φ) (play v (λ p → σ (true ∷ p)) ψ) ≡ b)
binC v g φ ψ b h cφ cψ with combE g b (rd v φ) (rd v ψ) h
... | a , c , ha , hc , hg with cφ a ha | cψ c hc
...   | σa , ea | σc , ec = glue σa σc , trans (cong₂ g ea ec) hg

-- COMPLETENESS: every value the dirty reading allows, some strategy of the adversary produces.
play-complete : (v : ℕ → V) (φ : Fm) → Reach v φ
play-complete v (atom n) b h = (λ _ → b) , atomE (v n) b h
play-complete v top true h = (λ _ → true) , refl
play-complete v top false ()
play-complete v bot false h = (λ _ → false) , refl
play-complete v bot true ()
play-complete v (neg φ) b h with play-complete v φ (not b) (negE b (rd v φ) h)
... | σ , e = glue σ σ , trans (cong not e) (not-not b)
play-complete v (conj φ ψ) b h = binC v _&&_ φ ψ b h (play-complete v φ) (play-complete v ψ)
play-complete v (disj φ ψ) b h = binC v _||_ φ ψ b h (play-complete v φ) (play-complete v ψ)
play-complete v (imp φ ψ) b h = binC v (λ a c → not a || c) φ ψ b h (play-complete v φ) (play-complete v ψ)
play-complete v (xor φ ψ) b h = binC v _!=B_ φ ψ b h (play-complete v φ) (play-complete v ψ)
play-complete v (xnor φ ψ) b h = binC v _==B_ φ ψ b h (play-complete v φ) (play-complete v ψ)

okT : (x : Bool) (p : Pair) → ok x p ≡ true → snd p ≡ false → x ≡ true
okT true p _ _ = refl
okT false p h1 h2 = ⊥-elim (true≢false (trans (sym h1) h2))

safe-iff-rd : (v : ℕ → V) (φ : Fm) → SafeFormula v φ ↔ (snd (rd v φ) ≡ false)
safe-iff-rd v φ = mk↔ fwd (λ h σ → okT (play v σ φ) (rd v φ) (play-sound v φ σ) h)
  where
  fwd : SafeFormula v φ → snd (rd v φ) ≡ false
  fwd hs with snd (rd v φ) in e
  ... | false = refl
  ... | true with play-complete v φ false e
  ...   | σ , hσ = ⊥-elim (true≢false (trans (sym (hs σ)) hσ))

-- THE WHOLE-FORMULA ADVERSARY IS THE FORCED READING.
formula-scope-is-forced : (v : ℕ → V) (φ : Fm) → SafeFormula v φ ↔ earnedR v φ
formula-scope-is-forced = safe-iff-rd

------------------------------------------------------------------------
-- The check-scope adversary: each connective is a separate check; an argument that is itself a check enters
-- as its recorded result, a clean fact the adversary no longer controls.

optsOf : (ℕ → V) → Fm → Bool → List Bool
optsOf v (atom n) _ = subs (v n)
optsOf v top _ = true ∷ []
optsOf v bot _ = false ∷ []
optsOf v (neg _) r = r ∷ []
optsOf v (conj _ _) r = r ∷ []
optsOf v (disj _ _) r = r ∷ []
optsOf v (imp _ _) r = r ∷ []
optsOf v (xor _ _) r = r ∷ []
optsOf v (xnor _ _) r = r ∷ []

C2 : (Bool → Bool → Bool) → List Bool → List Bool → Bool
C2 g X Y = all (λ a → all (λ c → g a c) Y) X

record' : (ℕ → V) → Fm → Bool
record' v (atom n) = v n ==V T
record' v top = true
record' v bot = false
record' v (neg φ) = all not (optsOf v φ (record' v φ))
record' v (conj φ ψ) = C2 _&&_ (optsOf v φ (record' v φ)) (optsOf v ψ (record' v ψ))
record' v (disj φ ψ) = C2 _||_ (optsOf v φ (record' v φ)) (optsOf v ψ (record' v ψ))
record' v (imp φ ψ) = C2 (λ a c → not a || c) (optsOf v φ (record' v φ)) (optsOf v ψ (record' v ψ))
record' v (xor φ ψ) = C2 _!=B_ (optsOf v φ (record' v φ)) (optsOf v ψ (record' v ψ))
record' v (xnor φ ψ) = C2 _==B_ (optsOf v φ (record' v φ)) (optsOf v ψ (record' v ψ))

opts : (ℕ → V) → Fm → List Bool
opts v φ = optsOf v φ (record' v φ)

ifTF : (c : Bool) → ((if c then T else F) ==V T) ≡ c
ifTF true = refl
ifTF false = refl

-- A compound's value is classical: its reads are exactly its recorded result.
sc : (c : Bool) → (((if c then T else F) ==V T) ∷ []) ≡ subs (if c then T else F)
sc true = refl
sc false = refl

sc' : (c : Bool) → (c ∷ []) ≡ subs (if c then T else F)
sc' true = refl
sc' false = refl

rnot : (x : V) → (znot x ==V T) ≡ all not (subs x)
rnot x = ifTF (all not (subs x))

rbin : (g : Bool → Bool → Bool) (x y : V) → (lift2 g x y ==V T) ≡ C2 g (subs x) (subs y)
rbin g x y = ifTF (C2 g (subs x) (subs y))

step1 : (X : List Bool) (x : V) → X ≡ subs x → (all not X ≡ (znot x ==V T)) × ((all not X ∷ []) ≡ subs (znot x))
step1 X x refl = sym (rnot x) , sc' (all not (subs x))

step2 : (g : Bool → Bool → Bool) (X Y : List Bool) (x y : V) → X ≡ subs x → Y ≡ subs y →
  (C2 g X Y ≡ (lift2 g x y ==V T)) × ((C2 g X Y ∷ []) ≡ subs (lift2 g x y))
step2 g X Y x y refl refl = sym (rbin g x y) , sc' (C2 g (subs x) (subs y))

-- THE CHECK-SCOPE ADVERSARY IS ZTL: every check's recorded result is its ZTL verdict, and what a check reads of
-- any argument is exactly the readings of that argument's ZTL value.
check-scope-is-ztl : (v : ℕ → V) (φ : Fm) → (record' v φ ≡ (evalF v φ ==V T)) × (opts v φ ≡ subs (evalF v φ))
check-scope-is-ztl v (atom n) = refl , refl
check-scope-is-ztl v top = refl , refl
check-scope-is-ztl v bot = refl , refl
check-scope-is-ztl v (neg φ) = step1 (opts v φ) (evalF v φ) (snd (check-scope-is-ztl v φ))
check-scope-is-ztl v (conj φ ψ) =
  step2 _&&_ (opts v φ) (opts v ψ) (evalF v φ) (evalF v ψ) (snd (check-scope-is-ztl v φ)) (snd (check-scope-is-ztl v ψ))
check-scope-is-ztl v (disj φ ψ) =
  step2 _||_ (opts v φ) (opts v ψ) (evalF v φ) (evalF v ψ) (snd (check-scope-is-ztl v φ)) (snd (check-scope-is-ztl v ψ))
check-scope-is-ztl v (imp φ ψ) =
  step2 (λ a c → not a || c) (opts v φ) (opts v ψ) (evalF v φ) (evalF v ψ) (snd (check-scope-is-ztl v φ)) (snd (check-scope-is-ztl v ψ))
check-scope-is-ztl v (xor φ ψ) =
  step2 _!=B_ (opts v φ) (opts v ψ) (evalF v φ) (evalF v ψ) (snd (check-scope-is-ztl v φ)) (snd (check-scope-is-ztl v ψ))
check-scope-is-ztl v (xnor φ ψ) =
  step2 _==B_ (opts v φ) (opts v ψ) (evalF v φ) (evalF v ψ) (snd (check-scope-is-ztl v φ)) (snd (check-scope-is-ztl v ψ))

-- Same adversary, two scopes: what survives the whole formula survives every check; the converse fails.
formula-safe-implies-checks : (v : ℕ → V) (φ : Fm) → SafeFormula v φ → evalF v φ ≡ T
formula-safe-implies-checks v φ h = never-stricter v φ (to (safe-iff-rd v φ) h)

scopes-differ : (evalF (λ _ → Z) (neg (neg (atom 0))) ≡ T) × ¬ SafeFormula (λ _ → Z) (neg (neg (atom 0)))
scopes-differ = refl , (λ h → true≢false (sym (h (λ _ → false))))
