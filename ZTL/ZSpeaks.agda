-- ZTL.ZSpeaks — every disposition of the judge is a ZTL formula over the atoms of φ. Two steps glued:
-- (1) each disposition at v is decided by the dirty reading and a finite search over the completions of the dirty
--     atoms of φ (allC; allR searches the refinements and decides the hereditary grade), so it is a yes/no function
--     of the values of the atoms of φ; (2) every such function is a ZTL formula (ZComplete's J-DNF).
-- Expressible is not cheap: the J-DNF has 3^|atoms| leaves; this is about the language, not the cost.
-- Twin of ../ZTL/lean/ZSpeaks.lean (namespace V.Speak). Lean's `decide (evalF v φ = t)` is `evalF v φ ==V t`.
module ZTL.ZSpeaks where

open import Prelude.Base
open import Prelude.List using (_++_)
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl; occurs)
open import ZTL.NoGift using (refines; evalF-congr-occ)
open import ZTL.ZDirty using (Earned; refines-refl; total; Enum; enum-of-earned; nZ)
open import ZTL.ZComplete using (toV; upd; Dep; dnf; dnf-spec; memB; atomsL; occurs-memB; atomsL-occurs; dnf-atoms; agree-mem; toV-T)

------------------------------------------------------------------------
-- Small Boolean facts

iff-trans : {A B C : Set} → A ↔ B → B ↔ C → A ↔ C
iff-trans p q = mk↔ (λ a → to q (to p a)) (λ c → from p (from q c))

×-iff : {A A' B B' : Set} → A ↔ A' → B ↔ B' → (A × B) ↔ (A' × B')
×-iff p q = mk↔ (λ ab → to p (fst ab) , to q (snd ab)) (λ ab → from p (fst ab) , from q (snd ab))

neg-iff : {A B : Set} → A ↔ B → (¬ A) ↔ (¬ B)
neg-iff p = mk↔ (λ na b → na (from p b)) (λ nb a → nb (to p a))

and2 : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
and2 true b h = refl , h
and2 false b ()

and2-intro : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
and2-intro true true _ _ = refl

and-iff : (a b : Bool) → ((a && b) ≡ true) ↔ ((a ≡ true) × (b ≡ true))
and-iff a b = mk↔ (and2 a b) (λ h → and2-intro a b (fst h) (snd h))

and3 : (a b c : Bool) → (a && b && c) ≡ true → (a ≡ true) × (b ≡ true) × (c ≡ true)
and3 true true c h = refl , refl , h
and3 true false c ()
and3 false b c ()

and3-intro : (a b c : Bool) → a ≡ true → b ≡ true → c ≡ true → (a && b && c) ≡ true
and3-intro true true true _ _ _ = refl

bool-eq-of-iff : (a b : Bool) → (a ≡ true) ↔ (b ≡ true) → a ≡ b
bool-eq-of-iff true true _ = refl
bool-eq-of-iff false false _ = refl
bool-eq-of-iff true false h = sym (to h refl)
bool-eq-of-iff false true h = from h refl

toV-iff : (b : Bool) → (toV b ≡ T) ↔ (b ≡ true)
toV-iff true = mk↔ (λ _ → refl) (λ _ → refl)
toV-iff false = mk↔ (λ ()) (λ ())

eqV-iff : (a b : V) → ((a ==V b) ≡ true) ↔ (a ≡ b)
eqV-iff a b = mk↔ (==V-sound a b) (λ e → trans (cong (λ c → a ==V c) (sym e)) (==V-refl a))

notb-iff : (b : Bool) → (not b ≡ true) ↔ (b ≡ false)
notb-iff true = mk↔ (λ ()) (λ ())
notb-iff false = mk↔ (λ _ → refl) (λ _ → refl)

nb-iff : (b : Bool) → (not b ≡ true) ↔ ¬ (b ≡ true)
nb-iff true = mk↔ (λ ()) (λ h → ⊥-elim (h refl))
nb-iff false = mk↔ (λ _ ()) (λ _ → refl)

nf-iff : (b : Bool) → (b ≡ true) ↔ ¬ (b ≡ false)
nf-iff true = mk↔ (λ _ ()) (λ _ → refl)
nf-iff false = mk↔ (λ ()) (λ h → ⊥-elim (h refl))

not-decide-iff : (a b : V) → (not (a ==V b) ≡ true) ↔ ¬ (a ≡ b)
not-decide-iff a b = iff-trans (nb-iff (a ==V b)) (neg-iff (eqV-iff a b))

upd-eq : (v : ℕ → V) (x : ℕ) (c : V) (n : ℕ) → eqb n x ≡ true → upd v x c n ≡ c
upd-eq v x c n e rewrite e = refl

upd-ne : (v : ℕ → V) (x : ℕ) (c : V) (n : ℕ) → eqb n x ≡ false → upd v x c n ≡ v n
upd-ne v x c n e rewrite e = refl

memB-cons : (n x : ℕ) (xs : List ℕ) → eqb n x ≡ false → memB n xs ≡ false → memB n (x ∷ xs) ≡ false
memB-cons n x xs e h rewrite e = h

-- Case on a Boolean without with-abstraction (the goal keeps its unreduced form).
boolCase : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
boolCase true t f = t refl
boolCase false t f = f refl

nz-of : {x c : V} → x ≡ c → ¬ (c ≡ Z) → ¬ (x ≡ Z)
nz-of e hc z = hc (trans (sym e) z)

no-off : (φ : Fm) (n : ℕ) → occurs n φ ≡ true → memB n (atomsL φ) ≡ false → {A : Set} → A
no-off φ n ho hm = ⊥-elim (true≢false (trans (sym (occurs-memB n φ ho)) hm))

------------------------------------------------------------------------
-- (1) The finite search over refinements

sel3 : V → Bool → Bool → Bool → Bool → Bool
sel3 Z a b c _ = a && b && c
sel3 T _ _ _ d = d
sel3 F _ _ _ d = d

-- Does φ take the value t at every refinement of v? Branch on each dirty atom of xs.
allR : V → Fm → List ℕ → (ℕ → V) → Bool
allR t φ [] v = evalF v φ ==V t
allR t φ (x ∷ xs) v = sel3 (v x) (allR t φ xs (upd v x T)) (allR t φ xs (upd v x F)) (allR t φ xs (upd v x Z)) (allR t φ xs v)

Off : Fm → List ℕ → (ℕ → V) → (ℕ → V) → Set
Off φ xs v w = (n : ℕ) → occurs n φ ≡ true → memB n xs ≡ false → w n ≡ v n

-- Moving the branched atom x into the valuation: refinement and the off-list agreement carry over.
upd-refines : (v w : ℕ → V) (x : ℕ) (c : V) → refines v w → w x ≡ c → refines (upd v x c) w
upd-refines v w x c hr hc n hn = boolCase (eqb n x)
  (λ e → trans (cong w (eqb-true n x e)) (trans hc (sym (upd-eq v x c n e))))
  (λ e → trans (hr n (λ z → hn (trans (upd-ne v x c n e) z))) (sym (upd-ne v x c n e)))

upd-off : (φ : Fm) (x : ℕ) (xs : List ℕ) (v w : ℕ → V) (c : V) → Off φ (x ∷ xs) v w → w x ≡ c → Off φ xs (upd v x c) w
upd-off φ x xs v w c hoff hc n ho hm = boolCase (eqb n x)
  (λ e → trans (cong w (eqb-true n x e)) (trans hc (sym (upd-eq v x c n e))))
  (λ e → trans (hoff n ho (memB-cons n x xs e hm)) (sym (upd-ne v x c n e)))

keep-off : (φ : Fm) (x : ℕ) (xs : List ℕ) (v w : ℕ → V) → refines v w → ¬ (v x ≡ Z) → Off φ (x ∷ xs) v w → Off φ xs v w
keep-off φ x xs v w hr hz hoff n ho hm = boolCase (eqb n x)
  (λ e → trans (cong w (eqb-true n x e)) (trans (hr x hz) (cong v (sym (eqb-true n x e)))))
  (λ e → hoff n ho (memB-cons n x xs e hm))

allR-sound : (t : V) (φ : Fm) (xs : List ℕ) (v w : ℕ → V) → refines v w → Off φ xs v w → allR t φ xs v ≡ true → evalF w φ ≡ t
allR-sound t φ [] v w hr hoff h = trans (evalF-congr-occ w v φ (λ n hn → hoff n hn refl)) (==V-sound _ _ h)
allR-sound t φ (x ∷ xs) v w hr hoff h = go (v x) refl h
  where
  key : (c : V) → w x ≡ c → allR t φ xs (upd v x c) ≡ true → evalF w φ ≡ t
  key c hc = allR-sound t φ xs (upd v x c) w (upd-refines v w x c hr hc) (upd-off φ x xs v w c hoff hc)
  go : (b : V) → v x ≡ b →
       sel3 b (allR t φ xs (upd v x T)) (allR t φ xs (upd v x F)) (allR t φ xs (upd v x Z)) (allR t φ xs v) ≡ true → evalF w φ ≡ t
  go Z hb h3 = split (w x) refl
    where
    a3 = and3 (allR t φ xs (upd v x T)) (allR t φ xs (upd v x F)) (allR t φ xs (upd v x Z)) h3
    split : (c : V) → w x ≡ c → evalF w φ ≡ t
    split T hc = key T hc (fst a3)
    split F hc = key F hc (fst (snd a3))
    split Z hc = key Z hc (snd (snd a3))
  go T hb h1 = allR-sound t φ xs v w hr (keep-off φ x xs v w hr (nz-of hb (λ ())) hoff) h1
  go F hb h1 = allR-sound t φ xs v w hr (keep-off φ x xs v w hr (nz-of hb (λ ())) hoff) h1

refines-upd-back : (v w : ℕ → V) (x : ℕ) (c : V) → v x ≡ Z → refines (upd v x c) w → refines v w
refines-upd-back v w x c hz hr n hn = boolCase (eqb n x)
  (λ e → ⊥-elim (hn (trans (cong v (eqb-true n x e)) hz)))
  (λ e → trans (hr n (λ z → hn (trans (sym (upd-ne v x c n e)) z))) (upd-ne v x c n e))

allR-complete : (t : V) (φ : Fm) (xs : List ℕ) (v : ℕ → V) → ((w : ℕ → V) → refines v w → evalF w φ ≡ t) → allR t φ xs v ≡ true
allR-complete t φ [] v h = from (eqV-iff _ _) (h v (refines-refl v))
allR-complete t φ (x ∷ xs) v h = go (v x) refl
  where
  br : v x ≡ Z → (c : V) → allR t φ xs (upd v x c) ≡ true
  br hz c = allR-complete t φ xs (upd v x c) (λ w hr → h w (refines-upd-back v w x c hz hr))
  go : (b : V) → v x ≡ b →
       sel3 b (allR t φ xs (upd v x T)) (allR t φ xs (upd v x F)) (allR t φ xs (upd v x Z)) (allR t φ xs v) ≡ true
  go Z hb = and3-intro _ _ _ (br hb T) (br hb F) (br hb Z)
  go T _ = allR-complete t φ xs v h
  go F _ = allR-complete t φ xs v h

-- The search over the atoms of φ decides "t at every refinement".
allR-iff : (t : V) (φ : Fm) (v : ℕ → V) → (allR t φ (atomsL φ) v ≡ true) ↔ ((w : ℕ → V) → refines v w → evalF w φ ≡ t)
allR-iff t φ v = mk↔ (λ h w hr → allR-sound t φ (atomsL φ) v w hr (λ n ho hm → no-off φ n ho hm) h) (allR-complete t φ (atomsL φ) v)

-- Splice: w' on the atoms of φ, base elsewhere.
splice : Fm → (ℕ → V) → (ℕ → V) → ℕ → V
splice φ w' base n = if occurs n φ then w' n else base n

splice-on : (φ : Fm) (w' base : ℕ → V) (n : ℕ) → occurs n φ ≡ true → splice φ w' base n ≡ w' n
splice-on φ w' base n e rewrite e = refl

splice-off : (φ : Fm) (w' base : ℕ → V) (n : ℕ) → occurs n φ ≡ false → splice φ w' base n ≡ base n
splice-off φ w' base n e rewrite e = refl

-- v refines into the splice of w' (refining w, which agrees with v on φ) over the base b (refining v).
splice-refines : (φ : Fm) (v w w' b : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → refines w w' → refines v b →
  refines v (splice φ w' b)
splice-refines φ v w w' b h hr hb n hn = boolCase (occurs n φ)
  (λ e → trans (splice-on φ w' b n e) (trans (hr n (λ z → hn (trans (h n e) z))) (sym (h n e))))
  (λ e → trans (splice-off φ w' b n e) (hb n hn))

every-refinement-congr : (t : V) (φ : Fm) (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) →
  ((w' : ℕ → V) → refines v w' → evalF w' φ ≡ t) → (w' : ℕ → V) → refines w w' → evalF w' φ ≡ t
every-refinement-congr t φ v w h hv w' hr =
  trans (evalF-congr-occ w' (splice φ w' v) φ (λ n ho → sym (splice-on φ w' v n ho)))
        (hv (splice φ w' v) (splice-refines φ v w w' v h hr (refines-refl v)))

allR-congr : (t : V) (φ : Fm) (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) →
  allR t φ (atomsL φ) v ≡ allR t φ (atomsL φ) w
allR-congr t φ v w h = bool-eq-of-iff _ _ (mk↔
  (λ hv → from (allR-iff t φ w) (every-refinement-congr t φ v w h (to (allR-iff t φ v) hv)))
  (λ hw → from (allR-iff t φ v) (every-refinement-congr t φ w v (λ n ho → sym (h n ho)) (to (allR-iff t φ w) hw))))

-- The dirty reading depends only on the atoms of φ.
rd-congr : (v w : ℕ → V) (φ : Fm) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → rd v φ ≡ rd w φ
rd-congr v w (atom n) h = cong atomR (h n (eqb-refl n))
rd-congr v w top h = refl
rd-congr v w bot h = refl
rd-congr v w (neg φ) h = cong (λ p → snd p , fst p) (rd-congr v w φ h)
rd-congr v w (conj φ ψ) h = cong₂ (comb _&&_) (rd-congr v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (rd-congr v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
rd-congr v w (disj φ ψ) h = cong₂ (comb _||_) (rd-congr v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (rd-congr v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
rd-congr v w (imp φ ψ) h = cong₂ (comb (λ a b → not a || b)) (rd-congr v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (rd-congr v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
rd-congr v w (xor φ ψ) h = cong₂ (comb _!=B_) (rd-congr v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (rd-congr v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))
rd-congr v w (xnor φ ψ) h = cong₂ (comb _==B_) (rd-congr v w φ (λ n hn → h n (or-l (occurs n ψ) hn))) (rd-congr v w ψ (λ n hn → h n (or-r (occurs n φ) hn)))

-- EARNED (forced T) is hereditary T.
earned-of-forced : (v : ℕ → V) (φ : Fm) → earnedR v φ → Earned v φ
earned-of-forced v φ h w hr = earnedR-verdict {w} {φ} (earnedR-open {v} {w} {φ} hr h)

------------------------------------------------------------------------
-- (1') The search over completions (IF STABLE)

fillV : V → V
fillV Z = T
fillV T = T
fillV F = F

-- v with its remaining dirty atoms filled with T.
fill : (ℕ → V) → ℕ → V
fill v n = fillV (v n)

fill-total : (v : ℕ → V) → total (fill v)
fill-total v n with v n
... | T = λ ()
... | F = λ ()
... | Z = λ ()

fillV-refines : (x : V) → ¬ (x ≡ Z) → fillV x ≡ x
fillV-refines T _ = refl
fillV-refines F _ = refl
fillV-refines Z h = ⊥-elim (h refl)

fill-refines : (v : ℕ → V) → refines v (fill v)
fill-refines v n hn = fillV-refines (v n) hn

fill-agree : (a b : V) → a ≡ b → nZ a → a ≡ fillV b
fill-agree a T e _ = e
fill-agree a F e _ = e
fill-agree a Z e h = ⊥-elim (h e)

sel2 : V → Bool → Bool → Bool → Bool
sel2 Z a b _ = a && b
sel2 T _ _ d = d
sel2 F _ _ d = d

-- φ takes the value t in every completion of v, completing the atoms xs.
allC : V → Fm → List ℕ → (ℕ → V) → Bool
allC t φ [] v = evalF (fill v) φ ==V t
allC t φ (x ∷ xs) v = sel2 (v x) (allC t φ xs (upd v x T)) (allC t φ xs (upd v x F)) (allC t φ xs v)

allC-sound : (t : V) (φ : Fm) (xs : List ℕ) (v w : ℕ → V) → refines v w → total w → Off φ xs v w → allC t φ xs v ≡ true → evalF w φ ≡ t
allC-sound t φ [] v w hr ht hoff h =
  trans (evalF-congr-occ w (fill v) φ (λ n hn → fill-agree (w n) (v n) (hoff n hn refl) (ht n))) (==V-sound _ _ h)
allC-sound t φ (x ∷ xs) v w hr ht hoff h = go (v x) refl h
  where
  key : (c : V) → w x ≡ c → allC t φ xs (upd v x c) ≡ true → evalF w φ ≡ t
  key c hc = allC-sound t φ xs (upd v x c) w (upd-refines v w x c hr hc) ht (upd-off φ x xs v w c hoff hc)
  go : (b : V) → v x ≡ b → sel2 b (allC t φ xs (upd v x T)) (allC t φ xs (upd v x F)) (allC t φ xs v) ≡ true → evalF w φ ≡ t
  go Z hb h2 = split (w x) refl
    where
    a2 = and2 (allC t φ xs (upd v x T)) (allC t φ xs (upd v x F)) h2
    split : (c : V) → w x ≡ c → evalF w φ ≡ t
    split T hc = key T hc (fst a2)
    split F hc = key F hc (snd a2)
    split Z hc = ⊥-elim (ht x hc)
  go T hb h1 = allC-sound t φ xs v w hr ht (keep-off φ x xs v w hr (nz-of hb (λ ())) hoff) h1
  go F hb h1 = allC-sound t φ xs v w hr ht (keep-off φ x xs v w hr (nz-of hb (λ ())) hoff) h1

allC-complete : (t : V) (φ : Fm) (xs : List ℕ) (v : ℕ → V) → ((w : ℕ → V) → refines v w → total w → evalF w φ ≡ t) → allC t φ xs v ≡ true
allC-complete t φ [] v h = from (eqV-iff _ _) (h (fill v) (fill-refines v) (fill-total v))
allC-complete t φ (x ∷ xs) v h = go (v x) refl
  where
  br : v x ≡ Z → (c : V) → allC t φ xs (upd v x c) ≡ true
  br hz c = allC-complete t φ xs (upd v x c) (λ w hr ht → h w (refines-upd-back v w x c hz hr) ht)
  go : (b : V) → v x ≡ b → sel2 b (allC t φ xs (upd v x T)) (allC t φ xs (upd v x F)) (allC t φ xs v) ≡ true
  go Z hb = and2-intro _ _ (br hb T) (br hb F)
  go T _ = allC-complete t φ xs v h
  go F _ = allC-complete t φ xs v h

-- The search over the atoms of φ decides "t in every completion".
allC-iff : (t : V) (φ : Fm) (v : ℕ → V) →
  (allC t φ (atomsL φ) v ≡ true) ↔ ((w : ℕ → V) → refines v w → total w → evalF w φ ≡ t)
allC-iff t φ v = mk↔ (λ h w hr ht → allC-sound t φ (atomsL φ) v w hr ht (λ n ho hm → no-off φ n ho hm) h) (allC-complete t φ (atomsL φ) v)

splice-total : (φ : Fm) (w' b : ℕ → V) → total w' → total b → total (splice φ w' b)
splice-total φ w' b ht hb n = boolCase (occurs n φ)
  (λ e z → ht n (trans (sym (splice-on φ w' b n e)) z))
  (λ e z → hb n (trans (sym (splice-off φ w' b n e)) z))

every-completion-congr : (t : V) (φ : Fm) (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) →
  ((w' : ℕ → V) → refines v w' → total w' → evalF w' φ ≡ t) → (w' : ℕ → V) → refines w w' → total w' → evalF w' φ ≡ t
every-completion-congr t φ v w h hv w' hr ht =
  trans (evalF-congr-occ w' (splice φ w' (fill v)) φ (λ n ho → sym (splice-on φ w' (fill v) n ho)))
        (hv (splice φ w' (fill v)) (splice-refines φ v w w' (fill v) h hr (fill-refines v)) (splice-total φ w' (fill v) ht (fill-total v)))

allC-congr : (t : V) (φ : Fm) (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) →
  allC t φ (atomsL φ) v ≡ allC t φ (atomsL φ) w
allC-congr t φ v w h = bool-eq-of-iff _ _ (mk↔
  (λ hv → from (allC-iff t φ w) (every-completion-congr t φ v w h (to (allC-iff t φ v) hv)))
  (λ hw → from (allC-iff t φ v) (every-completion-congr t φ w v (λ n ho → sym (h n ho)) (to (allC-iff t φ w) hw))))

------------------------------------------------------------------------
-- The six dispositions

StableF : (ℕ → V) → Fm → Set
StableF v φ = (w : ℕ → V) → refines v w → total w → evalF w φ ≡ F

EarnedIfStable RefutedIfStable OnCredit Open : (ℕ → V) → Fm → Set
EarnedIfStable v φ = ¬ earnedR v φ × Enum v φ
RefutedIfStable v φ = ¬ refutedR v φ × StableF v φ
OnCredit v φ = (evalF v φ ≡ T) × ¬ earnedR v φ × ¬ Enum v φ × ¬ StableF v φ
Open v φ = ¬ (evalF v φ ≡ T) × ¬ refutedR v φ × ¬ Enum v φ × ¬ StableF v φ

------------------------------------------------------------------------
-- (2) The glue: a decided disposition is a ZTL formula over the atoms of φ

Says : Fm → ((ℕ → V) → Set) → Set
Says φ P = Σ Fm (λ ψ → ((n : ℕ) → occurs n ψ ≡ true → occurs n φ ≡ true) × ((v : ℕ → V) → (evalF v ψ ≡ T) ↔ P v))

speak : (φ : Fm) (P : (ℕ → V) → Set) (g : (ℕ → V) → Bool) → ((v : ℕ → V) → (g v ≡ true) ↔ P v) →
  ((v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → g v ≡ g w) → Says φ P
speak φ P g hg hdep = dnf (atomsL φ) g , (λ n hn → atomsL-occurs n φ (dnf-atoms n (atomsL φ) g hn)) ,
  (λ v → iff-trans (mk↔ (λ e → trans (sym (sp v)) e) (λ e → trans (sp v) e)) (iff-trans (toV-iff (g v)) (hg v)))
  where
  hD : Dep (atomsL φ) g
  hD v w ha = hdep v w (λ n ho → agree-mem n (atomsL φ) v w ha (occurs-memB n φ ho))
  sp : (v : ℕ → V) → evalF v (dnf (atomsL φ) g) ≡ toV (g v)
  sp v = dnf-spec (atomsL φ) g hD v

-- THE JUDGE SPEAKS ZTL: each of the six dispositions of φ is the T-value of a ZTL formula over the atoms of φ.
module Judge (φ : Fm) where
  eB rB : (v : ℕ → V) → _
  eB v = allC-iff T φ v
  rB v = allC-iff F φ v
  AT AF : (ℕ → V) → Bool
  AT v = allC T φ (atomsL φ) v
  AF v = allC F φ (atomsL φ) v
  nE : (v : ℕ → V) → (not (AT v) ≡ true) ↔ ¬ Enum v φ
  nE v = iff-trans (nb-iff (AT v)) (neg-iff (eB v))
  nS : (v : ℕ → V) → (not (AF v) ≡ true) ↔ ¬ StableF v φ
  nS v = iff-trans (nb-iff (AF v)) (neg-iff (rB v))
  dR : (v w : ℕ → V) → ((n : ℕ) → occurs n φ ≡ true → v n ≡ w n) → rd v φ ≡ rd w φ
  dR v w h = rd-congr v w φ h

  says-earned : Says φ (λ v → earnedR v φ)
  says-earned = speak φ _ (λ v → not (snd (rd v φ))) (λ v → notb-iff _) (λ v w h → cong (λ p → not (snd p)) (dR v w h))

  says-ifstable : Says φ (λ v → EarnedIfStable v φ)
  says-ifstable = speak φ _ (λ v → snd (rd v φ) && AT v)
    (λ v → iff-trans (and-iff _ _) (×-iff (nf-iff _) (eB v)))
    (λ v w h → cong₂ _&&_ (cong snd (dR v w h)) (allC-congr T φ v w h))

  says-oncredit : Says φ (λ v → OnCredit v φ)
  says-oncredit = speak φ _ (λ v → (evalF v φ ==V T) && snd (rd v φ) && not (AT v) && not (AF v))
    (λ v → iff-trans (and-iff _ _) (×-iff (eqV-iff _ _) (iff-trans (and-iff _ _) (×-iff (nf-iff _) (iff-trans (and-iff _ _) (×-iff (nE v) (nS v)))))))
    (λ v w h → cong₂ _&&_ (cong (λ x → x ==V T) (evalF-congr-occ v w φ h))
               (cong₂ _&&_ (cong snd (dR v w h)) (cong₂ _&&_ (cong not (allC-congr T φ v w h)) (cong not (allC-congr F φ v w h)))))

  says-open : Says φ (λ v → Open v φ)
  says-open = speak φ _ (λ v → not (evalF v φ ==V T) && fst (rd v φ) && not (AT v) && not (AF v))
    (λ v → iff-trans (and-iff _ _) (×-iff (not-decide-iff _ _) (iff-trans (and-iff _ _) (×-iff (nf-iff _) (iff-trans (and-iff _ _) (×-iff (nE v) (nS v)))))))
    (λ v w h → cong₂ _&&_ (cong (λ x → not (x ==V T)) (evalF-congr-occ v w φ h))
               (cong₂ _&&_ (cong fst (dR v w h)) (cong₂ _&&_ (cong not (allC-congr T φ v w h)) (cong not (allC-congr F φ v w h)))))

  says-refifstable : Says φ (λ v → RefutedIfStable v φ)
  says-refifstable = speak φ _ (λ v → fst (rd v φ) && AF v)
    (λ v → iff-trans (and-iff _ _) (×-iff (nf-iff _) (rB v)))
    (λ v w h → cong₂ _&&_ (cong fst (dR v w h)) (allC-congr F φ v w h))

  says-refuted : Says φ (λ v → refutedR v φ)
  says-refuted = speak φ _ (λ v → not (fst (rd v φ))) (λ v → notb-iff _) (λ v w h → cong (λ p → not (fst p)) (dR v w h))

judge-speaks-ztl : (φ : Fm) →
  Says φ (λ v → earnedR v φ) × Says φ (λ v → EarnedIfStable v φ) × Says φ (λ v → OnCredit v φ) ×
  Says φ (λ v → Open v φ) × Says φ (λ v → RefutedIfStable v φ) × Says φ (λ v → refutedR v φ)
judge-speaks-ztl φ = says-earned , says-ifstable , says-oncredit , says-open , says-refifstable , says-refuted
  where open Judge φ

-- The six dispositions cover every case (coverage only: exclusivity is not claimed here).
Six : (ℕ → V) → Fm → Set
Six v φ = earnedR v φ ⊎ EarnedIfStable v φ ⊎ OnCredit v φ ⊎ Open v φ ⊎ RefutedIfStable v φ ⊎ refutedR v φ

dispositions-partition : (v : ℕ → V) (φ : Fm) → Six v φ
dispositions-partition v φ = p2 (snd (rd v φ)) refl
  where
  p2 : (b : Bool) → snd (rd v φ) ≡ b → Six v φ
  p2 false e2 = inl e2
  p2 true e2 = p1 (fst (rd v φ)) refl
    where
    kT : ¬ earnedR v φ
    kT e = true≢false (trans (sym e2) e)
    p1 : (b : Bool) → fst (rd v φ) ≡ b → Six v φ
    p1 false e1 = inr (inr (inr (inr (inr e1))))
    p1 true e1 = pe (allC T φ (atomsL φ) v) refl
      where
      kF : ¬ refutedR v φ
      kF e = true≢false (trans (sym e1) e)
      pe : (b : Bool) → allC T φ (atomsL φ) v ≡ b → Six v φ
      pe true eT = inr (inl (kT , to (allC-iff T φ v) eT))
      pe false eT = pr (allC F φ (atomsL φ) v) refl
        where
        ne : ¬ Enum v φ
        ne en = true≢false (trans (sym (from (allC-iff T φ v) en)) eT)
        pr : (b : Bool) → allC F φ (atomsL φ) v ≡ b → Six v φ
        pr true eF = inr (inr (inr (inr (inl (kF , to (allC-iff F φ v) eF)))))
        pr false eF = pv (evalF v φ) refl
          where
          nr : ¬ StableF v φ
          nr st = true≢false (trans (sym (from (allC-iff F φ v) st)) eF)
          pv : (x : V) → evalF v φ ≡ x → Six v φ
          pv T ev = inr (inr (inl (ev , kT , ne , nr)))
          pv F ev = inr (inr (inr (inl ((λ z → FT (trans (sym ev) z)) , kF , ne , nr))))
            where
            FT : ¬ (F ≡ T)
            FT ()
          pv Z ev = inr (inr (inr (inl ((λ z → ZT (trans (sym ev) z)) , kF , ne , nr))))
            where
            ZT : ¬ (Z ≡ T)
            ZT ()

------------------------------------------------------------------------
-- Statements the reviews asked for

allZ : ℕ → V
allZ _ = Z

lnc : Fm
lnc = neg (conj (atom 0) (neg (atom 0)))

-- ¬(p ∧ ¬p) on a dirty p is T under every refinement (the hereditary grade), though it is not forced.
lnc-earned : Earned allZ lnc
lnc-earned = to (allR-iff T lnc allZ) refl

-- On a dirty p the grant gives neither p nor ¬p, while every classical substitution grants one of them.
grant-strict : ¬ Enum allZ (atom 0) × ¬ Enum allZ (neg (atom 0))
grant-strict = (λ h → FT (h (λ _ → F) (hr F) (λ _ ()))) , (λ h → FT (h (λ _ → T) (hr T) (λ _ ())))
  where
  hr : (c : V) → refines allZ (λ _ → c)
  hr c n h = ⊥-elim (h refl)
  FT : ¬ (F ≡ T)
  FT ()

-- ¬(p ∧ ¬p) on a dirty p: not forced, EARNED IF STABLE, and every completion grants it.
lnc-if-stable : ¬ earnedR allZ lnc × EarnedIfStable allZ lnc
lnc-if-stable = kT , kT , to (allC-iff T lnc allZ) refl
  where
  kT : ¬ earnedR allZ lnc
  kT ()

-- DOMINANCE: wherever a completion answers right, the judge's grant is right too.
grant-right-where-substitution-right : (v w : ℕ → V) (φ : Fm) → refines v w → total w →
  (evalF w φ ≡ T) ↔ earnedR v φ → Enum v φ ↔ earnedR v φ
grant-right-where-substitution-right v w φ hr ht hw =
  mk↔ (λ h → to hw (h w hr ht)) (λ k → enum-of-earned v φ (earned-of-forced v φ k))

-- The judge's grant is EARNED or EARNED IF STABLE, and that is exactly "T in every completion".
grant-iff-enum : (v : ℕ → V) (φ : Fm) → (earnedR v φ ⊎ EarnedIfStable v φ) ↔ Enum v φ
grant-iff-enum v φ = mk↔ fwd (λ h → bwd (snd (rd v φ)) refl h)
  where
  fwd : earnedR v φ ⊎ EarnedIfStable v φ → Enum v φ
  fwd (inl e) = enum-of-earned v φ (earned-of-forced v φ e)
  fwd (inr e) = snd e
  bwd : (b : Bool) → snd (rd v φ) ≡ b → Enum v φ → earnedR v φ ⊎ EarnedIfStable v φ
  bwd false e _ = inl e
  bwd true e h = inr ((λ e' → true≢false (trans (sym e) e')) , h)
