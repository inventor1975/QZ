-- ZTL.LabelExact — the receipt names nothing irrelevant, on a LINEAR claim (every dirty atom read at most once).
--   drivable                 a pending linear claim can be driven to T and to F by completions inside it;
--   label-exact-linear       every atom on the receipt is PIVOTAL: under some definite reading of the other dirty atoms,
--                            answering it yes and no gives different verdicts;
--   clash-names-an-idle-atom without linearity it is false (p ∧ ¬p names p, and no reading of p moves the answer).
-- With Linear.linear-no-loss: on a linear claim the judge is exact in both directions. Twin of ../ZTL/lean/LabelExact.lean.
-- The Lean proof splits the 9 phase cells of each connective by hand; here the cells are finite table checks
-- (reachability for drivable, a choice of the side to lift for the label) proved sound once.
module ZTL.LabelExact where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-trans; ≤-+-r; ≤-+-l)
open import Prelude.List using (_∈_; here; there)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; occurs; setA; setA-self)
open import ZTL.ZComplete using (eqb-sym)
open import ZTL.ZGround using (Ph; t; f; n; phEq; vbeq)
open import ZTL.ZForced using (phAtom; phNot; phAnd; phOr; phImp; phXor; phXnor; foC)
open import ZTL.Receipt using (labF; atomL; conjL; disjL; impL; xorL; decidedB; label-empty-of-decided; allPh; allPh-sound; allBo; allBo-sound; imB; mp; and-in; hypDec)
open import ZTL.Linear using (occCount; occCount-zero-iff; z2)

------------------------------------------------------------------------
-- Agreement on the atoms a formula mentions is enough

or-l : {x : Bool} (y : Bool) → x ≡ true → (x || y) ≡ true
or-l y refl = refl
or-r : (x : Bool) {y : Bool} → y ≡ true → (x || y) ≡ true
or-r true _ = refl
or-r false h = h

evalK-congr : (v w : ℕ → V) (φ : Fm) → ((k : ℕ) → occurs k φ ≡ true → v k ≡ w k) → foC v φ ≡ foC w φ
evalK-congr v w (atom k) h = cong phAtom (h k (eqb-refl k))
evalK-congr v w top h = refl
evalK-congr v w bot h = refl
evalK-congr v w (neg φ) h = cong phNot (evalK-congr v w φ h)
evalK-congr v w (conj φ ψ) h = cong₂ phAnd (evalK-congr v w φ (λ k hk → h k (or-l (occurs k ψ) hk))) (evalK-congr v w ψ (λ k hk → h k (or-r (occurs k φ) hk)))
evalK-congr v w (disj φ ψ) h = cong₂ phOr (evalK-congr v w φ (λ k hk → h k (or-l (occurs k ψ) hk))) (evalK-congr v w ψ (λ k hk → h k (or-r (occurs k φ) hk)))
evalK-congr v w (imp φ ψ) h = cong₂ phImp (evalK-congr v w φ (λ k hk → h k (or-l (occurs k ψ) hk))) (evalK-congr v w ψ (λ k hk → h k (or-r (occurs k φ) hk)))
evalK-congr v w (xor φ ψ) h = cong₂ phXor (evalK-congr v w φ (λ k hk → h k (or-l (occurs k ψ) hk))) (evalK-congr v w ψ (λ k hk → h k (or-r (occurs k φ) hk)))
evalK-congr v w (xnor φ ψ) h = cong₂ phXnor (evalK-congr v w φ (λ k hk → h k (or-l (occurs k ψ) hk))) (evalK-congr v w ψ (λ k hk → h k (or-r (occurs k φ) hk)))

------------------------------------------------------------------------
-- Fills, linearity, siblings

-- The completion w differs from v only where v carried a mark AND only inside φ.
fills : (ℕ → V) → (ℕ → V) → Fm → Set
fills v w φ = ((k : ℕ) → ¬ (v k ≡ Z) → w k ≡ v k) × ((k : ℕ) → occurs k φ ≡ false → w k ≡ v k)

-- Marks do not straddle: every marked atom occurs at most once.
linMarks : (ℕ → V) → Fm → Set
linMarks v φ = (k : ℕ) → v k ≡ Z → occCount k φ ≤ 1

Lin2 : (ℕ → V) → Fm → Fm → Set
Lin2 v φ ψ = (k : ℕ) → v k ≡ Z → occCount k φ + occCount k ψ ≤ 1

fills-refl : (v : ℕ → V) (φ : Fm) → fills v v φ
fills-refl v φ = (λ _ _ → refl) , (λ _ _ → refl)

boolCase : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
boolCase true tc fc = tc refl
boolCase false tc fc = fc refl

occCount-pos-of-occurs : (a : ℕ) (φ : Fm) → occurs a φ ≡ true → ¬ (occCount a φ ≡ 0)
occCount-pos-of-occurs a φ h h0 = true≢false (trans (sym h) (occCount-zero-iff a φ h0))

other-zero : (p q : ℕ) → ¬ (p ≡ 0) → p + q ≤ 1 → q ≡ 0
other-zero zero q h _ = ⊥-elim (h refl)
other-zero (suc p) q _ (s≤s le) = snd (z2 {p} (le0 le))
  where
  le0 : {m : ℕ} → m ≤ 0 → m ≡ 0
  le0 z≤n = refl

vZcase : {A : Set} (y : V) → (y ≡ Z → A) → (¬ (y ≡ Z) → A) → A
vZcase T _ g = g (λ ())
vZcase F _ g = g (λ ())
vZcase Z h _ = h refl

-- A completion of one branch leaves the other branch's value alone.
sibling-fixed : (v w : ℕ → V) (φ ψ : Fm) → fills v w ψ → Lin2 v φ ψ → foC w φ ≡ foC v φ
sibling-fixed v w φ ψ hf hlin = evalK-congr w v φ (λ k hk → vZcase (v k)
  (λ hz → snd hf k (occCount-zero-iff k ψ (other-zero (occCount k φ) (occCount k ψ) (occCount-pos-of-occurs k φ hk) (hlin k hz))))
  (λ hnz → fst hf k hnz))

-- Merging two completions.
merge : Fm → (ℕ → V) → (ℕ → V) → ℕ → V
merge φ wφ wψ k = if occurs k φ then wφ k else wψ k

if-true : {A : Set} {x y : A} (c : Bool) → c ≡ true → (if c then x else y) ≡ x
if-true .true refl = refl
if-false : {A : Set} {x y : A} (c : Bool) → c ≡ false → (if c then x else y) ≡ y
if-false .false refl = refl

merge-left : (φ : Fm) (wφ wψ : ℕ → V) (k : ℕ) → occurs k φ ≡ true → merge φ wφ wψ k ≡ wφ k
merge-left φ wφ wψ k h = if-true {x = wφ k} {y = wψ k} _ h

one-le : {p q : ℕ} → ¬ (p ≡ 0) → ¬ (q ≡ 0) → ¬ (p + q ≤ 1)
one-le {zero} hp _ _ = hp refl
one-le {suc zero} {zero} _ hq _ = hq refl
one-le {suc zero} {suc _} _ _ (s≤s ())
one-le {suc (suc _)} _ _ (s≤s ())

merge-right : (v : ℕ → V) (φ ψ : Fm) (wφ wψ : ℕ → V) → fills v wφ φ → fills v wψ ψ → Lin2 v φ ψ →
  (k : ℕ) → occurs k ψ ≡ true → merge φ wφ wψ k ≡ wψ k
merge-right v φ ψ wφ wψ hfφ hfψ hlin k h = boolCase (occurs k φ)
  (λ hp → trans (if-true {x = wφ k} {y = wψ k} _ hp) (vZcase (v k)
     (λ hz → ⊥-elim (one-le (occCount-pos-of-occurs k φ hp) (occCount-pos-of-occurs k ψ h) (hlin k hz)))
     (λ hnz → trans (fst hfφ k hnz) (sym (fst hfψ k hnz)))))
  (λ hp → if-false {x = wφ k} {y = wψ k} _ hp)

orFF : {x y : Bool} → (x || y) ≡ false → (x ≡ false) × (y ≡ false)
orFF {false} {false} _ = refl , refl
orFF {true} ()
orFF {false} {true} ()

-- Fills for the whole compound (op with occurs (op φ ψ) = occurs φ || occurs ψ).
merge-fills : (v : ℕ → V) (φ ψ : Fm) (χ : Fm) → ((k : ℕ) → occurs k χ ≡ (occurs k φ || occurs k ψ)) →
  (wφ wψ : ℕ → V) → fills v wφ φ → fills v wψ ψ → fills v (merge φ wφ wψ) χ
merge-fills v φ ψ χ hocc wφ wψ hfφ hfψ =
  (λ k hnz → boolCase (occurs k φ) (λ hp → trans (if-true {x = wφ k} {y = wψ k} _ hp) (fst hfφ k hnz))
                                   (λ hp → trans (if-false {x = wφ k} {y = wψ k} _ hp) (fst hfψ k hnz))) ,
  (λ k hk → let hb = orFF {occurs k φ} (trans (sym (hocc k)) hk) in trans (if-false {x = wφ k} {y = wψ k} _ (fst hb)) (snd hfψ k (snd hb)))

------------------------------------------------------------------------
-- Drivable: a pending linear claim can be pushed either way

Reach : (ℕ → V) → Fm → Ph → Set
Reach v φ c = Σ (ℕ → V) (λ w → fills v w φ × (foC w φ ≡ c))

reachL : Ph → List Ph
reachL t = t ∷ []
reachL f = f ∷ []
reachL n = t ∷ f ∷ []

-- From the phase of a side and its drivability, every reachable phase.
reach-side : (v : ℕ → V) (φ : Fm) → (foC v φ ≡ n → Reach v φ t × Reach v φ f) → (c : Ph) → c ∈ reachL (foC v φ) → Reach v φ c
reach-side v φ dr c hc with foC v φ in e
reach-side v φ dr .t here | t = v , fills-refl v φ , e
reach-side v φ dr c (there ()) | t
reach-side v φ dr .f here | f = v , fills-refl v φ , e
reach-side v φ dr c (there ()) | f
reach-side v φ dr .t here | n = fst (dr refl)
reach-side v φ dr .f (there here) | n = snd (dr refl)
reach-side v φ dr c (there (there ())) | n

anyL : (Ph → Bool) → List Ph → Bool
anyL q [] = false
anyL q (c ∷ cs) = q c || anyL q cs

anyL-sound : (q : Ph → Bool) (cs : List Ph) → anyL q cs ≡ true → Σ Ph (λ c → (c ∈ cs) × (q c ≡ true))
anyL-sound q [] ()
anyL-sound q (c ∷ cs) h with q c in e
... | true = c , here , e
... | false with anyL-sound q cs h
...   | d , hd , hq = d , there hd , hq

-- The reachability check for one binary table: every pending cell reaches both T and F.
module DriveCells (P : Ph → Ph → Ph) where
  hit : Ph → Ph → Ph → Bool
  hit p q g = anyL (λ cp → anyL (λ cq → phEq (P cp cq) g) (reachL q)) (reachL p)
  D : Ph → Ph → Ph → Bool
  D p q g = imB (phEq (P p q) n) (hit p q g)
  check : Bool
  check = allPh (λ p → allPh (λ q → D p q t && D p q f))

  hit-sound : (p q g : Ph) → hit p q g ≡ true → Σ Ph (λ cp → (cp ∈ reachL p) × Σ Ph (λ cq → (cq ∈ reachL q) × (P cp cq ≡ g)))
  hit-sound p q g h with anyL-sound (λ cp → anyL (λ cq → phEq (P cp cq) g) (reachL q)) (reachL p) h
  ... | cp , hcp , h2 with anyL-sound (λ cq → phEq (P cp cq) g) (reachL q) h2
  ...   | cq , hcq , h3 = cp , hcp , cq , hcq , to (vbeq _ _) h3

  pending : check ≡ true → (p q : Ph) → P p q ≡ n → (g : Ph) → (g ≡ t) ⊎ (g ≡ f) →
    Σ Ph (λ cp → (cp ∈ reachL p) × Σ Ph (λ cq → (cq ∈ reachL q) × (P cp cq ≡ g)))
  pending ok p q hn g hg = hit-sound p q g (mp _ _ (dg hg) (from (vbeq (P p q) n) hn))
    where
    cell : (D p q t && D p q f) ≡ true
    cell = allPh-sound (λ q' → D p q' t && D p q' f) (allPh-sound (λ p' → allPh (λ q' → D p' q' t && D p' q' f)) ok p) q
    dg : (g ≡ t) ⊎ (g ≡ f) → D p q g ≡ true
    dg (inl refl) = &&-l (D p q t) _ cell
    dg (inr refl) = &&-r (D p q t) _ cell

  -- Drive the compound to a target g, merging the two side completions.
  drive : check ≡ true → (v : ℕ → V) (φ ψ χ : Fm) → ((k : ℕ) → occurs k χ ≡ (occurs k φ || occurs k ψ)) →
    ((w : ℕ → V) → foC w χ ≡ P (foC w φ) (foC w ψ)) → Lin2 v φ ψ →
    ((c : Ph) → c ∈ reachL (foC v φ) → Reach v φ c) → ((c : Ph) → c ∈ reachL (foC v ψ) → Reach v ψ c) →
    P (foC v φ) (foC v ψ) ≡ n → (g : Ph) → (g ≡ t) ⊎ (g ≡ f) → Reach v χ g
  drive ok v φ ψ χ hocc hev hlin rφ rψ hn g hg with pending ok (foC v φ) (foC v ψ) hn g hg
  ... | cp , hcp , cq , hcq , hPg with rφ cp hcp | rψ cq hcq
  ...   | wφ , hfφ , eφ | wψ , hfψ , eψ =
    merge φ wφ wψ , merge-fills v φ ψ χ hocc wφ wψ hfφ hfψ ,
    trans (hev (merge φ wφ wψ)) (trans (cong₂ P (trans (evalK-congr (merge φ wφ wψ) wφ φ (merge-left φ wφ wψ)) eφ)
                                                (trans (evalK-congr (merge φ wφ wψ) wψ ψ (merge-right v φ ψ wφ wψ hfφ hfψ hlin)) eψ)) hPg)

module DAnd = DriveCells phAnd
module DOr = DriveCells phOr
module DImp = DriveCells phImp
module DXor = DriveCells phXor
module DXnor = DriveCells phXnor

setA-miss : (a : ℕ) (x : V) (v : ℕ → V) (k : ℕ) → eqb k a ≡ false → setA a x v k ≡ v k
setA-miss a x v k e rewrite e = refl

-- Fills of a single atom set at its own index.
fills-atom : (v : ℕ → V) (a k : ℕ) → v a ≡ Z → eqb k a ≡ true → (x : V) → fills v (setA a x v) (atom k)
fills-atom v a k hva hka x =
  (λ m hm → boolCase (eqb m a) (λ e → ⊥-elim (hm (trans (cong v (eqb-true m a e)) hva))) (λ e → setA-miss a x v m e)) ,
  (λ m hm → setA-miss a x v m (trans (eqb-sym m a) (trans (cong (λ j → eqb a j) refl) (sub hm))))
  where
  sub : {m : ℕ} → eqb k m ≡ false → eqb a m ≡ false
  sub {m} hm = trans (cong (λ j → eqb j m) (sym (eqb-true k a hka))) hm

phAtom-n : (y : V) → phAtom y ≡ n → y ≡ Z
phAtom-n Z _ = refl
phAtom-n T ()
phAtom-n F ()

phNot-n : (p : Ph) → phNot p ≡ n → p ≡ n
phNot-n n _ = refl
phNot-n t ()
phNot-n f ()

sum-le-l : {p q : ℕ} → p + q ≤ 1 → p ≤ 1
sum-le-l {p} {q} h = ≤-trans (≤-+-r p q) h
sum-le-r : {p q : ℕ} → p + q ≤ 1 → q ≤ 1
sum-le-r {p} {q} h = ≤-trans (≤-+-l p q) h

-- DRIVABLE: a pending linear claim can be driven to T and to F.
drivable : (v : ℕ → V) (φ : Fm) → linMarks v φ → foC v φ ≡ n → Reach v φ t × Reach v φ f
drivable v (atom k) _ hz =
  (setA k T v , fills-atom v k k hvk (eqb-refl k) T , cong phAtom (setA-self k T v)) ,
  (setA k F v , fills-atom v k k hvk (eqb-refl k) F , cong phAtom (setA-self k F v))
  where
  hvk : v k ≡ Z
  hvk = phAtom-n (v k) hz
drivable v top _ ()
drivable v bot _ ()
drivable v (neg φ) hlin hz with drivable v φ hlin (phNot-n (foC v φ) hz)
... | (wT , hfT , eT) , (wF , hfF , eF) = (wF , hfF , cong phNot eF) , (wT , hfT , cong phNot eT)
drivable v (conj φ ψ) hlin hz =
  DAnd.drive refl v φ ψ (conj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz t (inl refl) ,
  DAnd.drive refl v φ ψ (conj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz f (inr refl)
  where
  rφ = reach-side v φ (drivable v φ (λ k hk → sum-le-l (hlin k hk)))
  rψ = reach-side v ψ (drivable v ψ (λ k hk → sum-le-r {occCount k φ} (hlin k hk)))
drivable v (disj φ ψ) hlin hz =
  DOr.drive refl v φ ψ (disj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz t (inl refl) ,
  DOr.drive refl v φ ψ (disj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz f (inr refl)
  where
  rφ = reach-side v φ (drivable v φ (λ k hk → sum-le-l (hlin k hk)))
  rψ = reach-side v ψ (drivable v ψ (λ k hk → sum-le-r {occCount k φ} (hlin k hk)))
drivable v (imp φ ψ) hlin hz =
  DImp.drive refl v φ ψ (imp φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz t (inl refl) ,
  DImp.drive refl v φ ψ (imp φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz f (inr refl)
  where
  rφ = reach-side v φ (drivable v φ (λ k hk → sum-le-l (hlin k hk)))
  rψ = reach-side v ψ (drivable v ψ (λ k hk → sum-le-r {occCount k φ} (hlin k hk)))
drivable v (xor φ ψ) hlin hz =
  DXor.drive refl v φ ψ (xor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz t (inl refl) ,
  DXor.drive refl v φ ψ (xor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz f (inr refl)
  where
  rφ = reach-side v φ (drivable v φ (λ k hk → sum-le-l (hlin k hk)))
  rψ = reach-side v ψ (drivable v ψ (λ k hk → sum-le-r {occCount k φ} (hlin k hk)))
drivable v (xnor φ ψ) hlin hz =
  DXnor.drive refl v φ ψ (xnor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz t (inl refl) ,
  DXnor.drive refl v φ ψ (xnor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ hz f (inr refl)
  where
  rφ = reach-side v φ (drivable v φ (λ k hk → sum-le-l (hlin k hk)))
  rψ = reach-side v ψ (drivable v ψ (λ k hk → sum-le-r {occCount k φ} (hlin k hk)))

------------------------------------------------------------------------
-- Pivotal — what it means for a named atom to have been worth naming

pivotal : (ℕ → V) → Fm → ℕ → Set
pivotal v φ a = Σ (ℕ → V) (λ w1 → Σ (ℕ → V) (λ w2 → fills v w1 φ × fills v w2 φ × (w1 a ≡ T) × (w2 a ≡ F) ×
  ((k : ℕ) → ¬ (k ≡ a) → w1 k ≡ w2 k) × ¬ (foC w1 φ ≡ foC w2 φ)))

-- An atom that decides the answer is an atom the claim actually reads.
pivotal-occurs : (v : ℕ → V) (φ : Fm) (a : ℕ) → pivotal v φ a → occurs a φ ≡ true
pivotal-occurs v φ a (w1 , w2 , _ , _ , _ , _ , hd , hne) = boolCase (occurs a φ) (λ e → e)
  (λ ho → ⊥-elim (hne (evalK-congr w1 w2 φ (λ k hk → hd k (λ e → true≢false (trans (sym hk) (trans (cong (λ j → occurs j φ) e) ho)))))))

-- Lift a pivot out of the LEFT branch, holding the sibling at a reading c where the table is injective.
lift-left : (v : ℕ → V) (P : Ph → Ph → Ph) (φ ψ χ : Fm) (a : ℕ) (c : Ph) →
  ((w : ℕ → V) → foC w χ ≡ P (foC w φ) (foC w ψ)) → ((k : ℕ) → occurs k χ ≡ (occurs k φ || occurs k ψ)) → Lin2 v φ ψ →
  (u : ℕ → V) → fills v u ψ → foC u ψ ≡ c → ((x y : Ph) → P x c ≡ P y c → x ≡ y) → pivotal v φ a → pivotal v χ a
lift-left v P φ ψ χ a c hev hocc hlin u hfu hcu hinj hp@(w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne) =
  merge φ w1 u , merge φ w2 u , merge-fills v φ ψ χ hocc w1 u hf1 hfu , merge-fills v φ ψ χ hocc w2 u hf2 hfu ,
  trans (merge-left φ w1 u a hoc) ha1 , trans (merge-left φ w2 u a hoc) ha2 , agree , differ
  where
  hoc = pivotal-occurs v φ a hp
  agree : (k : ℕ) → ¬ (k ≡ a) → merge φ w1 u k ≡ merge φ w2 u k
  agree k hk = boolCase (occurs k φ)
    (λ e → trans (if-true {x = w1 k} {y = u k} _ e) (trans (hd k hk) (sym (if-true {x = w2 k} {y = u k} _ e))))
    (λ e → trans (if-false {x = w1 k} {y = u k} _ e) (sym (if-false {x = w2 k} {y = u k} _ e)))
  side : (w : ℕ → V) → fills v w φ → foC (merge φ w u) χ ≡ P (foC w φ) c
  side w hf = trans (hev _) (cong₂ P (evalK-congr (merge φ w u) w φ (merge-left φ w u))
                                     (trans (evalK-congr (merge φ w u) u ψ (merge-right v φ ψ w u hf hfu hlin)) hcu))
  differ : ¬ (foC (merge φ w1 u) χ ≡ foC (merge φ w2 u) χ)
  differ h = hne (hinj _ _ (trans (sym (side w1 hf1)) (trans h (side w2 hf2))))

-- Lift a pivot out of the RIGHT branch.
lift-right : (v : ℕ → V) (P : Ph → Ph → Ph) (φ ψ χ : Fm) (a : ℕ) (c : Ph) →
  ((w : ℕ → V) → foC w χ ≡ P (foC w φ) (foC w ψ)) → ((k : ℕ) → occurs k χ ≡ (occurs k φ || occurs k ψ)) → Lin2 v φ ψ →
  (u : ℕ → V) → fills v u φ → foC u φ ≡ c → ((x y : Ph) → P c x ≡ P c y → x ≡ y) → pivotal v ψ a → pivotal v χ a
lift-right v P φ ψ χ a c hev hocc hlin u hfu hcu hinj hp@(w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne) =
  merge φ u w1 , merge φ u w2 , merge-fills v φ ψ χ hocc u w1 hfu hf1 , merge-fills v φ ψ χ hocc u w2 hfu hf2 ,
  trans (merge-right v φ ψ u w1 hfu hf1 hlin a hoc) ha1 , trans (merge-right v φ ψ u w2 hfu hf2 hlin a hoc) ha2 , agree , differ
  where
  hoc = pivotal-occurs v ψ a hp
  agree : (k : ℕ) → ¬ (k ≡ a) → merge φ u w1 k ≡ merge φ u w2 k
  agree k hk = boolCase (occurs k φ)
    (λ e → trans (if-true {x = u k} {y = w1 k} _ e) (sym (if-true {x = u k} {y = w2 k} _ e)))
    (λ e → trans (if-false {x = u k} {y = w1 k} _ e) (trans (hd k hk) (sym (if-false {x = u k} {y = w2 k} _ e))))
  side : (w : ℕ → V) → fills v w ψ → foC (merge φ u w) χ ≡ P c (foC w ψ)
  side w hf = trans (hev _) (cong₂ P (trans (evalK-congr (merge φ u w) u φ (merge-left φ u w)) hcu)
                                     (evalK-congr (merge φ u w) w ψ (merge-right v φ ψ u w hfu hf hlin)))
  differ : ¬ (foC (merge φ u w1) χ ≡ foC (merge φ u w2) χ)
  differ h = hne (hinj _ _ (trans (sym (side w1 hf1)) (trans h (side w2 hf2))))

------------------------------------------------------------------------
-- The choice of the side to lift, as a table check

data Sel : Set where
  selL selR : Ph → Sel
  none : Sel

module LabelCells (P : Ph → Ph → Ph) (L : Ph → Ph → Bool → Bool → Bool) where
  injLB injRB : Ph → Bool
  injLB c = allPh (λ x → allPh (λ y → imB (phEq (P x c) (P y c)) (phEq x y)))
  injRB c = allPh (λ x → allPh (λ y → imB (phEq (P c x) (P c y)) (phEq x y)))

  findL findR : List Ph → Sel
  findL [] = none
  findL (c ∷ cs) = if injLB c then selL c else findL cs
  findR [] = none
  findR (c ∷ cs) = if injRB c then selR c else findR cs

  orSel : Sel → Sel → Sel
  orSel none s = s
  orSel (selL c) _ = selL c
  orSel (selR c) _ = selR c

  pickR : Ph → Bool → Sel
  pickR p true = findR (reachL p)
  pickR p false = none

  pick : Ph → Ph → Bool → Bool → Sel
  pick p q true lb = orSel (findL (reachL q)) (pickR p lb)
  pick p q false lb = pickR p lb

  isSome : Sel → Bool
  isSome none = false
  isSome (selL _) = true
  isSome (selR _) = true

  C : Ph → Ph → Bool → Bool → Bool
  C p q la lb = imB (L p q la lb && imB (decidedB p) (not la) && imB (decidedB q) (not lb)) (isSome (pick p q la lb))
  check : Bool
  check = allPh (λ p → allPh (λ q → allBo (λ la → allBo (λ lb → C p q la lb))))

  some : check ≡ true → (p q : Ph) (la lb : Bool) → L p q la lb ≡ true → (decidedB p ≡ true → la ≡ false) → (decidedB q ≡ true → lb ≡ false) →
    isSome (pick p q la lb) ≡ true
  some ok p q la lb hL hp hq = mp _ _
    (allBo-sound (C p q la) (allBo-sound (λ la' → allBo (C p q la')) (allPh-sound (λ q' → allBo (λ la' → allBo (C p q' la')))
      (allPh-sound (λ p' → allPh (λ q' → allBo (λ la' → allBo (C p' q' la')))) ok p) q) la) lb)
    (and-in hL (and-in (hypDec _ la hp) (hypDec _ lb hq)))

  injL-sound : (c : Ph) → injLB c ≡ true → (x y : Ph) → P x c ≡ P y c → x ≡ y
  injL-sound c h x y e = to (vbeq x y) (mp _ _ (allPh-sound (λ y' → imB (phEq (P x c) (P y' c)) (phEq x y')) (allPh-sound (λ x' → allPh (λ y' → imB (phEq (P x' c) (P y' c)) (phEq x' y'))) h x) y)
    (from (vbeq (P x c) (P y c)) e))

  injR-sound : (c : Ph) → injRB c ≡ true → (x y : Ph) → P c x ≡ P c y → x ≡ y
  injR-sound c h x y e = to (vbeq x y) (mp _ _ (allPh-sound (λ y' → imB (phEq (P c x) (P c y')) (phEq x y')) (allPh-sound (λ x' → allPh (λ y' → imB (phEq (P c x') (P c y')) (phEq x' y'))) h x) y)
    (from (vbeq (P c x) (P c y)) e))

  findL-sound : (cs : List Ph) (c : Ph) → findL cs ≡ selL c → (c ∈ cs) × (injLB c ≡ true)
  findL-sound [] c ()
  findL-sound (d ∷ cs) c h with injLB d in e
  findL-sound (d ∷ cs) .d refl | true = here , e
  ... | false with findL-sound cs c h
  ...   | m , i = there m , i

  findL-notR : (cs : List Ph) (c : Ph) → ¬ (findL cs ≡ selR c)
  findL-notR [] c ()
  findL-notR (d ∷ cs) c h with injLB d
  findL-notR (d ∷ cs) c () | true
  ... | false = findL-notR cs c h

  findR-sound : (cs : List Ph) (c : Ph) → findR cs ≡ selR c → (c ∈ cs) × (injRB c ≡ true)
  findR-sound [] c ()
  findR-sound (d ∷ cs) c h with injRB d in e
  findR-sound (d ∷ cs) .d refl | true = here , e
  ... | false with findR-sound cs c h
  ...   | m , i = there m , i

  findR-notL : (cs : List Ph) (c : Ph) → ¬ (findR cs ≡ selL c)
  findR-notL [] c ()
  findR-notL (d ∷ cs) c h with injRB d
  findR-notL (d ∷ cs) c () | true
  ... | false = findR-notL cs c h

  -- What a pick means.
  PickOK : Ph → Ph → Bool → Bool → Set
  PickOK p q la lb = Σ Ph (λ c → (la ≡ true) × (c ∈ reachL q) × (injLB c ≡ true)) ⊎ Σ Ph (λ c → (lb ≡ true) × (c ∈ reachL p) × (injRB c ≡ true))

  pickR-sound : (p : Ph) (lb : Bool) (s : Sel) → pickR p lb ≡ s → isSome s ≡ true → Σ Ph (λ c → (lb ≡ true) × (c ∈ reachL p) × (injRB c ≡ true))
  pickR-sound p false .none refl ()
  pickR-sound p true (selR c) h _ with findR-sound (reachL p) c h
  ... | m , i = c , refl , m , i
  pickR-sound p true (selL c) h _ = ⊥-elim (findR-notL (reachL p) c h)
  pickR-sound p true none h ()

  pick-sound : (p q : Ph) (la lb : Bool) → isSome (pick p q la lb) ≡ true → PickOK p q la lb
  pick-sound p q false lb h = inr (pickR-sound p lb (pickR p lb) refl h)
  pick-sound p q true lb h with findL (reachL q) in e
  ... | selL c with findL-sound (reachL q) c e
  ...   | m , i = inl (c , refl , m , i)
  pick-sound p q true lb h | selR c = ⊥-elim (findL-notR (reachL q) c e)
  pick-sound p q true lb h | none = inr (pickR-sound p lb (pickR p lb) refl h)

  -- The label step: a raised label on a compound lifts a pivot from one side.
  step : check ≡ true → (v : ℕ → V) (a : ℕ) (φ ψ χ : Fm) →
    ((w : ℕ → V) → foC w χ ≡ P (foC w φ) (foC w ψ)) → ((k : ℕ) → occurs k χ ≡ (occurs k φ || occurs k ψ)) → Lin2 v φ ψ →
    ((c : Ph) → c ∈ reachL (foC v φ) → Reach v φ c) → ((c : Ph) → c ∈ reachL (foC v ψ) → Reach v ψ c) →
    (labF v φ a ≡ true → pivotal v φ a) → (labF v ψ a ≡ true → pivotal v ψ a) →
    L (foC v φ) (foC v ψ) (labF v φ a) (labF v ψ a) ≡ true → pivotal v χ a
  step ok v a φ ψ χ hev hocc hlin rφ rψ ihφ ihψ hl
    with pick-sound (foC v φ) (foC v ψ) (labF v φ a) (labF v ψ a)
           (some ok (foC v φ) (foC v ψ) (labF v φ a) (labF v ψ a) hl (label-empty-of-decided v a φ) (label-empty-of-decided v a ψ))
  ... | inl (c , hla , hc , hi) with rψ c hc
  ...   | u , hfu , hcu = lift-left v P φ ψ χ a c hev hocc hlin u hfu hcu (injL-sound c hi) (ihφ hla)
  step ok v a φ ψ χ hev hocc hlin rφ rψ ihφ ihψ hl | inr (c , hlb , hc , hi) with rφ c hc
  ...   | u , hfu , hcu = lift-right v P φ ψ χ a c hev hocc hlin u hfu hcu (injR-sound c hi) (ihψ hlb)

module LAnd = LabelCells phAnd conjL
module LOr = LabelCells phOr disjL
module LImp = LabelCells phImp impL
module LXor = LabelCells phXor xorL
module LXnor = LabelCells phXnor xorL

------------------------------------------------------------------------
-- The receipt names nothing idle — on a linear claim

phNot-inj : (x y : Ph) → phNot x ≡ phNot y → x ≡ y
phNot-inj t t _ = refl
phNot-inj f f _ = refl
phNot-inj n n _ = refl
phNot-inj t f ()
phNot-inj t n ()
phNot-inj f t ()
phNot-inj f n ()
phNot-inj n t ()
phNot-inj n f ()

-- The label of an atom is raised exactly when that atom is the dirty one.
atomL-true : (x : V) (k m : ℕ) → atomL x k m ≡ true → (x ≡ Z) × (eqb k m ≡ true)
atomL-true T k m ()
atomL-true F k m ()
atomL-true Z k m h = refl , h

eqb-false : {m k : ℕ} → ¬ (m ≡ k) → eqb m k ≡ false
eqb-false {m} {k} h = boolCase (eqb m k) (λ e → ⊥-elim (h (eqb-true m k e))) (λ e → e)

tf : ¬ (t ≡ f)
tf ()

-- EVERY ATOM ON THE RECEIPT OF A LINEAR CLAIM IS PIVOTAL.
label-exact-linear : (v : ℕ → V) (a : ℕ) (φ : Fm) → linMarks v φ → labF v φ a ≡ true → pivotal v φ a
label-exact-linear v a (atom k) _ hl with atomL-true (v k) k a hl
... | hz , hka = setA a T v , setA a F v , fills-atom v a k hva hka T , fills-atom v a k hva hka F , setA-self a T v , setA-self a F v ,
    (λ m hm → trans (setA-miss a T v m (eqb-false hm)) (sym (setA-miss a F v m (eqb-false hm)))) ,
    (λ h → tf (trans (sym (cong phAtom (trans (cong (setA a T v) (eqb-true k a hka)) (setA-self a T v))))
                (trans h (cong phAtom (trans (cong (setA a F v) (eqb-true k a hka)) (setA-self a F v))))))
  where
  hva : v a ≡ Z
  hva = trans (cong v (sym (eqb-true k a hka))) hz
label-exact-linear v a top _ ()
label-exact-linear v a bot _ ()
label-exact-linear v a (neg φ) hlin hl with label-exact-linear v a φ hlin hl
... | w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , hne = w1 , w2 , hf1 , hf2 , ha1 , ha2 , hd , (λ h → hne (phNot-inj _ _ h))
label-exact-linear v a (conj φ ψ) hlin hl = LAnd.step refl v a φ ψ (conj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ
  (label-exact-linear v a φ hlφ) (label-exact-linear v a ψ hlψ) hl
  where
  hlφ = λ k hk → sum-le-l (hlin k hk)
  hlψ = λ k hk → sum-le-r {occCount k φ} (hlin k hk)
  rφ = reach-side v φ (drivable v φ hlφ)
  rψ = reach-side v ψ (drivable v ψ hlψ)
label-exact-linear v a (disj φ ψ) hlin hl = LOr.step refl v a φ ψ (disj φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ
  (label-exact-linear v a φ hlφ) (label-exact-linear v a ψ hlψ) hl
  where
  hlφ = λ k hk → sum-le-l (hlin k hk)
  hlψ = λ k hk → sum-le-r {occCount k φ} (hlin k hk)
  rφ = reach-side v φ (drivable v φ hlφ)
  rψ = reach-side v ψ (drivable v ψ hlψ)
label-exact-linear v a (imp φ ψ) hlin hl = LImp.step refl v a φ ψ (imp φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ
  (label-exact-linear v a φ hlφ) (label-exact-linear v a ψ hlψ) hl
  where
  hlφ = λ k hk → sum-le-l (hlin k hk)
  hlψ = λ k hk → sum-le-r {occCount k φ} (hlin k hk)
  rφ = reach-side v φ (drivable v φ hlφ)
  rψ = reach-side v ψ (drivable v ψ hlψ)
label-exact-linear v a (xor φ ψ) hlin hl = LXor.step refl v a φ ψ (xor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ
  (label-exact-linear v a φ hlφ) (label-exact-linear v a ψ hlψ) hl
  where
  hlφ = λ k hk → sum-le-l (hlin k hk)
  hlψ = λ k hk → sum-le-r {occCount k φ} (hlin k hk)
  rφ = reach-side v φ (drivable v φ hlφ)
  rψ = reach-side v ψ (drivable v ψ hlψ)
label-exact-linear v a (xnor φ ψ) hlin hl = LXnor.step refl v a φ ψ (xnor φ ψ) (λ _ → refl) (λ _ → refl) hlin rφ rψ
  (label-exact-linear v a φ hlφ) (label-exact-linear v a ψ hlψ) hl
  where
  hlφ = λ k hk → sum-le-l (hlin k hk)
  hlψ = λ k hk → sum-le-r {occCount k φ} (hlin k hk)
  rφ = reach-side v φ (drivable v φ hlφ)
  rψ = reach-side v ψ (drivable v ψ hlψ)

------------------------------------------------------------------------
-- The hypothesis is not decoration

allZ : ℕ → V
allZ _ = Z

clash : Fm
clash = conj (atom 0) (neg (atom 0))

clash-names-an-idle-atom : (labF allZ clash 0 ≡ true) × ¬ linMarks allZ clash × ¬ pivotal allZ clash 0
clash-names-an-idle-atom = refl , (λ h → two≰one (h 0 refl)) ,
  (λ { (w1 , w2 , _ , _ , ha1 , ha2 , _ , hne) → hne (trans (cong g ha1) (sym (cong g ha2))) })
  where
  two≰one : ¬ (2 ≤ 1)
  two≰one (s≤s ())
  g : V → Ph
  g x = phAnd (phAtom x) (phNot (phAtom x))
