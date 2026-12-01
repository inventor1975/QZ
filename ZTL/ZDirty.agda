-- ZTL.ZDirty — the hereditary verdict against classical substitutions; the lifts of the negated connectives. EARNED
-- (T under every refinement) dominates every default substitution, in particular Bochvar's (= default false);
-- the lift of a connective is CHARACTERISED as the decisive, sound, maximal reading; Bochvar's negation is not sound.
-- Twin of ../ZTL/lean/ZDirty.lean. (Lean's `subst` → `substD`: Base has subst.)
module ZTL.ZDirty where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead using (covers)
open import ZTL.ZClone using (znand; znor; znimp)
open import ZTL.NoGift using (refines)

up : V → V
up T = T
up F = F
up Z = F

nand-lift : (a b : V) → znand a b ≡ zor (znot a) (znot b)
nand-lift = enum₂ znand (λ a b → zor (znot a) (znot b)) refl
nor-lift : (a b : V) → znor a b ≡ zand (znot a) (znot b)
nor-lift = enum₂ znor (λ a b → zand (znot a) (znot b)) refl
nimp-lift : (a b : V) → znimp a b ≡ zand a (znot b)
nimp-lift = enum₂ znimp (λ a b → zand a (znot b)) refl
nxor-lift : (a b : V) → lift2 (λ a b → not (a !=B b)) a b ≡ zxnor a b
nxor-lift = enum₂ (lift2 (λ a b → not (a !=B b))) zxnor refl
lift-id-is-up : (x : V) → lift1 (λ a → a) x ≡ up x
lift-id-is-up = enum₁ (lift1 (λ a → a)) up refl
and-self-is-up : (x : V) → zand x x ≡ up x
and-self-is-up = enum₁ (λ x → zand x x) up refl

Earned : (ℕ → V) → Fm → Set
Earned v φ = (w : ℕ → V) → refines v w → evalF w φ ≡ T

sd : V → V → V
sd d T = T
sd d F = F
sd d Z = d

-- Substitute the default d for every mark.
substD : (ℕ → V) → V → ℕ → V
substD v d n = sd d (v n)

subst-refines : (v : ℕ → V) (d : V) → refines v (substD v d)
subst-refines v d n hn with v n
... | T = refl
... | F = refl
... | Z = ⊥-elim (hn refl)

default-of-earned : (v : ℕ → V) (φ : Fm) (d : V) → Earned v φ → evalF (substD v d) φ ≡ T
default-of-earned v φ d h = h (substD v d) (subst-refines v d)

substitution-of-earned : (v w : ℕ → V) (φ : Fm) → refines v w → Earned v φ → evalF w φ ≡ T
substitution-of-earned v w φ hr h = h w hr

-- Bochvar's external reading.
bj : V → Bool
bj x = x ==V T

bof : Bool → V
bof true = T
bof false = F

bev : (ℕ → V) → Fm → V
bev v (atom n) = v n
bev v top = T
bev v bot = F
bev v (neg φ) = bof (not (bj (bev v φ)))
bev v (conj φ ψ) = bof (bj (bev v φ) && bj (bev v ψ))
bev v (disj φ ψ) = bof (bj (bev v φ) || bj (bev v ψ))
bev v (imp φ ψ) = bof (not (bj (bev v φ)) || bj (bev v ψ))
bev v (xor φ ψ) = bof (bj (bev v φ) !=B bj (bev v ψ))
bev v (xnor φ ψ) = bof (bj (bev v φ) ==B bj (bev v ψ))

bj-bof : (b : Bool) → bj (bof b) ≡ b
bj-bof true = refl
bj-bof false = refl

bj-T : (x : V) → bj x ≡ true → x ≡ T
bj-T T _ = refl
bj-T F ()
bj-T Z ()

nZ : V → Set
nZ x = ¬ (x ≡ Z)

bNot : (y : V) → nZ y → bj (znot y) ≡ not (bj y)
bNot T _ = refl
bNot F _ = refl
bNot Z h = ⊥-elim (h refl)

bin2 : (op : V → V → V) (bop : Bool → Bool → Bool) → bj (op T T) ≡ bop true true → bj (op T F) ≡ bop true false →
  bj (op F T) ≡ bop false true → bj (op F F) ≡ bop false false → (x y : V) → nZ x → nZ y → bj (op x y) ≡ bop (bj x) (bj y)
bin2 op bop e1 e2 e3 e4 T T _ _ = e1
bin2 op bop e1 e2 e3 e4 T F _ _ = e2
bin2 op bop e1 e2 e3 e4 F T _ _ = e3
bin2 op bop e1 e2 e3 e4 F F _ _ = e4
bin2 op bop e1 e2 e3 e4 Z _ h _ = ⊥-elim (h refl)
bin2 op bop e1 e2 e3 e4 T Z _ h = ⊥-elim (h refl)
bin2 op bop e1 e2 e3 e4 F Z _ h = ⊥-elim (h refl)

bAnd = bin2 zand _&&_ refl refl refl refl
bOr = bin2 zor _||_ refl refl refl refl
bImp = bin2 zimp (λ a b → not a || b) refl refl refl refl
bXor = bin2 zxor _!=B_ refl refl refl refl
bXnor = bin2 zxnor _==B_ refl refl refl refl

bAtom : (x : V) → bj x ≡ bj (sd F x)
bAtom T = refl
bAtom F = refl
bAtom Z = refl

sdF-ne-Z : (x : V) → nZ (sd F x)
sdF-ne-Z T ()
sdF-ne-Z F ()
sdF-ne-Z Z ()

subst-F-ne-Z : (v : ℕ → V) (φ : Fm) → nZ (evalF (substD v F) φ)
subst-F-ne-Z v φ with evalF-classical (substD v F) φ
... | inl (n , refl) = sdF-ne-Z (v n)
... | inr (inl h) = λ e → TZ (trans (sym h) e)
  where TZ : ¬ (T ≡ Z)
        TZ ()
... | inr (inr h) = λ e → FZ (trans (sym h) e)
  where FZ : ¬ (F ≡ Z)
        FZ ()

-- BOCHVAR IS DEFAULT-FALSE: his external reading is the kernel under "every mark is F".
bochvar-is-default-false : (v : ℕ → V) (φ : Fm) → bj (bev v φ) ≡ bj (evalF (substD v F) φ)
bochvar-is-default-false v (atom n) = bAtom (v n)
bochvar-is-default-false v top = refl
bochvar-is-default-false v bot = refl
bochvar-is-default-false v (neg φ) = trans (bj-bof _) (trans (cong not (bochvar-is-default-false v φ)) (sym (bNot _ (subst-F-ne-Z v φ))))
bochvar-is-default-false v (conj φ ψ) = trans (bj-bof _) (trans (cong₂ _&&_ (bochvar-is-default-false v φ) (bochvar-is-default-false v ψ)) (sym (bAnd _ _ (subst-F-ne-Z v φ) (subst-F-ne-Z v ψ))))
bochvar-is-default-false v (disj φ ψ) = trans (bj-bof _) (trans (cong₂ _||_ (bochvar-is-default-false v φ) (bochvar-is-default-false v ψ)) (sym (bOr _ _ (subst-F-ne-Z v φ) (subst-F-ne-Z v ψ))))
bochvar-is-default-false v (imp φ ψ) = trans (bj-bof _) (trans (cong₂ (λ a b → not a || b) (bochvar-is-default-false v φ) (bochvar-is-default-false v ψ)) (sym (bImp _ _ (subst-F-ne-Z v φ) (subst-F-ne-Z v ψ))))
bochvar-is-default-false v (xor φ ψ) = trans (bj-bof _) (trans (cong₂ _!=B_ (bochvar-is-default-false v φ) (bochvar-is-default-false v ψ)) (sym (bXor _ _ (subst-F-ne-Z v φ) (subst-F-ne-Z v ψ))))
bochvar-is-default-false v (xnor φ ψ) = trans (bj-bof _) (trans (cong₂ _==B_ (bochvar-is-default-false v φ) (bochvar-is-default-false v ψ)) (sym (bXnor _ _ (subst-F-ne-Z v φ) (subst-F-ne-Z v ψ))))

refines-refl : (v : ℕ → V) → refines v v
refines-refl v _ _ = refl

-- EARNED DOMINATES BOCHVAR.
earned-dominates-bochvar : (v : ℕ → V) (φ : Fm) → Earned v φ → bev v φ ≡ T
earned-dominates-bochvar v φ h = bj-T _ (trans (bochvar-is-default-false v φ) (cong bj (default-of-earned v φ F h)))

total : (ℕ → V) → Set
total w = (n : ℕ) → nZ (w n)

Enum : (ℕ → V) → Fm → Set
Enum v φ = (w : ℕ → V) → refines v w → total w → evalF w φ ≡ T

enum-of-earned : (v : ℕ → V) (φ : Fm) → Earned v φ → Enum v φ
enum-of-earned v φ h w hr _ = h w hr

-- Evaluation with any choice of connective tables.
mev : (V → V) → (V → V → V) → (V → V → V) → (V → V → V) → (V → V → V) → (V → V → V) → (ℕ → V) → Fm → V
mev n c d i x e v (atom k) = v k
mev n c d i x e v top = T
mev n c d i x e v bot = F
mev n c d i x e v (neg φ) = n (mev n c d i x e v φ)
mev n c d i x e v (conj φ ψ) = c (mev n c d i x e v φ) (mev n c d i x e v ψ)
mev n c d i x e v (disj φ ψ) = d (mev n c d i x e v φ) (mev n c d i x e v ψ)
mev n c d i x e v (imp φ ψ) = i (mev n c d i x e v φ) (mev n c d i x e v ψ)
mev n c d i x e v (xor φ ψ) = x (mev n c d i x e v φ) (mev n c d i x e v ψ)
mev n c d i x e v (xnor φ ψ) = e (mev n c d i x e v φ) (mev n c d i x e v ψ)

two : V → V → ℕ → V
two a b zero = a
two a b (suc _) = b

Refuted : (ℕ → V) → Fm → Set
Refuted v φ = (w : ℕ → V) → refines v w → evalF w φ ≡ F

covers-false-only : (x : V) → covers x (false , true) ≡ true → x ≡ F
covers-false-only T ()
covers-false-only F _ = refl
covers-false-only Z ()

refines-from-Z : (w : ℕ → V) → refines (λ _ → Z) w
refines-from-Z w _ h = ⊥-elim (h refl)

established isMark : V → V
established T = T
established F = T
established Z = F
isMark T = F
isMark F = F
isMark Z = T

-- ZTL SAYS EVIDENCE: a∧a is "up", a∨¬a is "established", ¬(a↔a) is "is a mark".
ztl-says-evidence : ((x : V) → evalF (λ _ → x) (conj (atom 0) (atom 0)) ≡ up x) ×
  ((x : V) → evalF (λ _ → x) (disj (atom 0) (neg (atom 0))) ≡ established x) ×
  ((x : V) → evalF (λ _ → x) (neg (xnor (atom 0) (atom 0))) ≡ isMark x)
ztl-says-evidence = enum₁ (λ x → evalF (λ _ → x) (conj (atom 0) (atom 0))) up refl ,
  enum₁ (λ x → evalF (λ _ → x) (disj (atom 0) (neg (atom 0)))) established refl ,
  enum₁ (λ x → evalF (λ _ → x) (neg (xnor (atom 0) (atom 0)))) isMark refl

-- The lift, characterised.
forced1 : (Bool → Bool) → V → Bool
forced1 g x = all g (subs x)

forced2 : (Bool → Bool → Bool) → V → V → Bool
forced2 g x y = all (λ a → all (λ b → g a b) (subs y)) (subs x)

Decisive1 : (V → V) → Set
Decisive1 t = (x : V) → nZ (t x)
Sound1 : (Bool → Bool) → (V → V) → Set
Sound1 g t = (x : V) → t x ≡ T → forced1 g x ≡ true
Maximal1 : (Bool → Bool) → (V → V) → Set
Maximal1 g t = (x : V) → forced1 g x ≡ true → t x ≡ T
Decisive2 : (V → V → V) → Set
Decisive2 t = (x y : V) → nZ (t x y)
Sound2 : (Bool → Bool → Bool) → (V → V → V) → Set
Sound2 g t = (x y : V) → t x y ≡ T → forced2 g x y ≡ true
Maximal2 : (Bool → Bool → Bool) → (V → V → V) → Set
Maximal2 g t = (x y : V) → forced2 g x y ≡ true → t x y ≡ T

lift1-eq : (g : Bool → Bool) (x : V) → lift1 g x ≡ (if forced1 g x then T else F)
lift1-eq g x = refl

lift2-eq : (g : Bool → Bool → Bool) (x y : V) → lift2 g x y ≡ (if forced2 g x y then T else F)
lift2-eq g x y = refl

ift-ne-Z : (b : Bool) → nZ (if b then T else F)
ift-ne-Z true ()
ift-ne-Z false ()

ift-T : (b : Bool) → (if b then T else F) ≡ T → b ≡ true
ift-T true _ = refl
ift-T false ()

ift-of : (b : Bool) → b ≡ true → (if b then T else F) ≡ T
ift-of .true refl = refl

substV : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
substV P refl p = p

-- THE LIFT IS THE DECISIVE, SOUND, MAXIMAL READING of a classical connective.
lift1-characterized : (g : Bool → Bool) (t : V → V) → (Decisive1 t × Sound1 g t × Maximal1 g t) ↔ ((x : V) → t x ≡ lift1 g x)
lift1-characterized g t = mk↔ fwd bwd
  where
  fwd : Decisive1 t × Sound1 g t × Maximal1 g t → (x : V) → t x ≡ lift1 g x
  fwd (hd , hs , hm) x with forced1 g x in hf
  ... | true = hm x hf
  ... | false with t x in ht
  ...   | T = ⊥-elim (ft (trans (sym hf) (hs x ht)))
    where ft : ¬ (false ≡ true)
          ft ()
  ...   | F = refl
  ...   | Z = ⊥-elim (hd x ht)
  bwd : ((x : V) → t x ≡ lift1 g x) → Decisive1 t × Sound1 g t × Maximal1 g t
  bwd h = (λ x e → ift-ne-Z (forced1 g x) (trans (sym (h x)) e)) , (λ x ht → ift-T (forced1 g x) (trans (sym (h x)) ht)) ,
          (λ x hf → trans (h x) (ift-of (forced1 g x) hf))

lift2-characterized : (g : Bool → Bool → Bool) (t : V → V → V) → (Decisive2 t × Sound2 g t × Maximal2 g t) ↔ ((x y : V) → t x y ≡ lift2 g x y)
lift2-characterized g t = mk↔ fwd bwd
  where
  fwd : Decisive2 t × Sound2 g t × Maximal2 g t → (x y : V) → t x y ≡ lift2 g x y
  fwd (hd , hs , hm) x y with forced2 g x y in hf
  ... | true = hm x y hf
  ... | false with t x y in ht
  ...   | T = ⊥-elim (ft (trans (sym hf) (hs x y ht)))
    where ft : ¬ (false ≡ true)
          ft ()
  ...   | F = refl
  ...   | Z = ⊥-elim (hd x y ht)
  bwd : ((x y : V) → t x y ≡ lift2 g x y) → Decisive2 t × Sound2 g t × Maximal2 g t
  bwd h = (λ x y e → ift-ne-Z (forced2 g x y) (trans (sym (h x y)) e)) , (λ x y ht → ift-T (forced2 g x y) (trans (sym (h x y)) ht)) ,
          (λ x y hf → trans (h x y) (ift-of (forced2 g x y) hf))

-- BOCHVAR'S EXTERNAL CONNECTIVES ARE NOT SOUND.
bochvar-not-sound : (¬ Sound1 not (λ x → bof (not (bj x)))) × (¬ Sound2 (λ a b → not a || b) (λ x y → bof (not (bj x) || bj y)))
bochvar-not-sound = (λ h → ft (h Z refl)) , (λ h → ft (h Z F refl))
  where
  ft : ¬ (false ≡ true)
  ft ()
