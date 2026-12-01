-- ZTL.ZEvidence — ZTL is the classical logic of evidence. An evidence valuation says, for each atom, whether it is
-- established true, established false, or neither. Every ZTL formula translates into a classical formula over the
-- evidence atoms, and its ZTL value is T exactly when the translation is classically true (ztl-is-evidence-logic); every
-- argument reads exactly as the evidence allows (tr-exact). Twin of ../ZTL/lean/ZEvidence.lean (the five table lemmas
-- l-conj … l-xnor are Boolean checks; the binary step is one generic lemma).
module ZTL.ZEvidence where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula

data CF : Set where
  ev : ℕ → Bool → CF
  ctop cbot : CF
  cneg : CF → CF
  cconj cimp : CF → CF → CF

-- Classical evaluation, with the evidence read off a ZTL valuation.
cev : (ℕ → V) → CF → Bool
cev v (ev k b) = if b then v k ==V T else v k ==V F
cev v ctop = true
cev v cbot = false
cev v (cneg c) = not (cev v c)
cev v (cconj c d) = cev v c && cev v d
cev v (cimp c d) = not (cev v c) || cev v d

cconst : Bool → CF
cconst true = ctop
cconst false = cbot

evVerdict : CF → Bool → CF
evVerdict t true = t
evVerdict t false = cneg t

-- "The argument φ (with translation t) can read as b".
argPoss : Fm → CF → Bool → CF
argPoss (atom k) _ b = cneg (ev k (not b))
argPoss top _ b = cconst b
argPoss bot _ b = cconst (not b)
argPoss (neg _) t b = evVerdict t b
argPoss (conj _ _) t b = evVerdict t b
argPoss (disj _ _) t b = evVerdict t b
argPoss (imp _ _) t b = evVerdict t b
argPoss (xor _ _) t b = evVerdict t b
argPoss (xnor _ _) t b = evVerdict t b

-- A binary connective holds iff it is forced over every reading of its two arguments.
bin : (Bool → Bool → Bool) → (Bool → CF) → (Bool → CF) → CF
bin g P Q = cconj (cconj (cimp (cconj (P true) (Q true)) (cconst (g true true))) (cimp (cconj (P true) (Q false)) (cconst (g true false))))
                  (cconj (cimp (cconj (P false) (Q true)) (cconst (g false true))) (cimp (cconj (P false) (Q false)) (cconst (g false false))))

evTr : Fm → CF
evTr (atom k) = ev k true
evTr top = ctop
evTr bot = cbot
evTr (neg φ) = cconj (cimp (argPoss φ (evTr φ) true) cbot) (cimp (argPoss φ (evTr φ) false) ctop)
evTr (conj φ ψ) = bin _&&_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ))
evTr (disj φ ψ) = bin _||_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ))
evTr (imp φ ψ) = bin (λ a b → not a || b) (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ))
evTr (xor φ ψ) = bin _!=B_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ))
evTr (xnor φ ψ) = bin _==B_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ))

containsB : Bool → List Bool → Bool
containsB b [] = false
containsB b (x ∷ xs) = (x ==B b) || containsB b xs

-- The readings of a value, as a Bool test.
rd1 : V → Bool → Bool
rd1 x b = containsB b (subs x)

cconst-cev : (v : ℕ → V) (b : Bool) → cev v (cconst b) ≡ b
cconst-cev v true = refl
cconst-cev v false = refl

Bx : (Bool → Bool → Bool) → Bool → Bool → Bool → Bool → Bool
Bx g p1 p2 q1 q2 = ((not (p1 && q1) || g true true) && (not (p1 && q2) || g true false)) && ((not (p2 && q1) || g false true) && (not (p2 && q2) || g false false))

bin-cev : (v : ℕ → V) (g : Bool → Bool → Bool) (P Q : Bool → CF) →
  cev v (bin g P Q) ≡ Bx g (cev v (P true)) (cev v (P false)) (cev v (Q true)) (cev v (Q false))
bin-cev v g P Q rewrite cconst-cev v (g true true) | cconst-cev v (g true false) | cconst-cev v (g false true) | cconst-cev v (g false false) = refl

==B-sound : {p q : Bool} → (p ==B q) ≡ true → p ≡ q
==B-sound {true} {true} _ = refl
==B-sound {false} {false} _ = refl
==B-sound {true} {false} ()
==B-sound {false} {true} ()

-- The table lemmas, checked.
lnot : (x : V) → (znot x ==V T) ≡ ((not (rd1 x true) || false) && (not (rd1 x false) || true))
lnot T = refl
lnot F = refl
lnot Z = refl

module Table (G : V → V → V) (g : Bool → Bool → Bool)
  (ok : allV (λ x → allV (λ y → (G x y ==V T) ==B Bx g (rd1 x true) (rd1 x false) (rd1 y true) (rd1 y false))) ≡ true) where
  l : (x y : V) → (G x y ==V T) ≡ Bx g (rd1 x true) (rd1 x false) (rd1 y true) (rd1 y false)
  l x y = ==B-sound (allV-sound (λ y' → (G x y' ==V T) ==B Bx g (rd1 x true) (rd1 x false) (rd1 y' true) (rd1 y' false))
    (allV-sound (λ x' → allV (λ y' → (G x' y' ==V T) ==B Bx g (rd1 x' true) (rd1 x' false) (rd1 y' true) (rd1 y' false))) ok x) y)

module TConj = Table zand _&&_ refl
module TDisj = Table zor _||_ refl
module TImp = Table zimp (λ a b → not a || b) refl
module TXor = Table zxor _!=B_ refl
module TXnor = Table zxnor _==B_ refl

l-conj = TConj.l
l-disj = TDisj.l
l-imp = TImp.l
l-xor = TXor.l
l-xnor = TXnor.l

atom-rd : (x : V) (b : Bool) → not (if not b then x ==V T else x ==V F) ≡ rd1 x b
atom-rd T true = refl
atom-rd T false = refl
atom-rd F true = refl
atom-rd F false = refl
atom-rd Z true = refl
atom-rd Z false = refl

cls-true : (x : V) → (x ≡ T) ⊎ (x ≡ F) → (x ==V T) ≡ rd1 x true
cls-true .T (inl refl) = refl
cls-true .F (inr refl) = refl

cls-false : (x : V) → (x ≡ T) ⊎ (x ≡ F) → not (x ==V T) ≡ rd1 x false
cls-false .T (inl refl) = refl
cls-false .F (inr refl) = refl

cong4 : (F4 : Bool → Bool → Bool → Bool → Bool) {a a' b b' c c' d d' : Bool} → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → F4 a b c d ≡ F4 a' b' c' d'
cong4 F4 refl refl refl refl = refl

Exact : (ℕ → V) → Fm → Set
Exact v φ = (cev v (evTr φ) ≡ (evalF v φ ==V T)) × ((b : Bool) → cev v (argPoss φ (evTr φ) b) ≡ rd1 (evalF v φ) b)

-- A compound: its exactness from the value law and classicality.
compound : (v : ℕ → V) (φ : Fm) → cev v (evTr φ) ≡ (evalF v φ ==V T) → (evalF v φ ≡ T) ⊎ (evalF v φ ≡ F) →
  ((b : Bool) → argPoss φ (evTr φ) b ≡ evVerdict (evTr φ) b) → Exact v φ
compound v φ e hc ha = e , λ { true → trans (cong (cev v) (ha true)) (trans e (cls-true _ hc)) ;
                               false → trans (cong (cev v) (ha false)) (trans (cong not e) (cls-false _ hc)) }

-- The translation is exact, and every argument reads exactly as the evidence allows.
tr-exact : (v : ℕ → V) (φ : Fm) → Exact v φ
tr-exact v (atom k) = refl , atom-rd (v k)
tr-exact v top = refl , λ { true → refl ; false → refl }
tr-exact v bot = refl , λ { true → refl ; false → refl }
tr-exact v (neg φ) = compound v (neg φ) e (lift1-classical not (evalF v φ)) (λ _ → refl)
  where
  ih = tr-exact v φ
  e : cev v (evTr (neg φ)) ≡ (znot (evalF v φ) ==V T)
  e = trans (cong₂ (λ a b → (not a || false) && (not b || true)) (snd ih true) (snd ih false)) (sym (lnot (evalF v φ)))
tr-exact v (conj φ ψ) = compound v (conj φ ψ) e (lift2-classical _&&_ (evalF v φ) (evalF v ψ)) (λ _ → refl)
  where
  e : cev v (evTr (conj φ ψ)) ≡ (zand (evalF v φ) (evalF v ψ) ==V T)
  e = trans (bin-cev v _&&_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ)))
        (trans (cong4 (Bx _&&_) (snd (tr-exact v φ) true) (snd (tr-exact v φ) false) (snd (tr-exact v ψ) true) (snd (tr-exact v ψ) false))
          (sym (l-conj (evalF v φ) (evalF v ψ))))
tr-exact v (disj φ ψ) = compound v (disj φ ψ) e (lift2-classical _||_ (evalF v φ) (evalF v ψ)) (λ _ → refl)
  where
  e : cev v (evTr (disj φ ψ)) ≡ (zor (evalF v φ) (evalF v ψ) ==V T)
  e = trans (bin-cev v _||_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ)))
        (trans (cong4 (Bx _||_) (snd (tr-exact v φ) true) (snd (tr-exact v φ) false) (snd (tr-exact v ψ) true) (snd (tr-exact v ψ) false))
          (sym (l-disj (evalF v φ) (evalF v ψ))))
tr-exact v (imp φ ψ) = compound v (imp φ ψ) e (lift2-classical (λ a b → not a || b) (evalF v φ) (evalF v ψ)) (λ _ → refl)
  where
  e : cev v (evTr (imp φ ψ)) ≡ (zimp (evalF v φ) (evalF v ψ) ==V T)
  e = trans (bin-cev v (λ a b → not a || b) (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ)))
        (trans (cong4 (Bx (λ a b → not a || b)) (snd (tr-exact v φ) true) (snd (tr-exact v φ) false) (snd (tr-exact v ψ) true) (snd (tr-exact v ψ) false))
          (sym (l-imp (evalF v φ) (evalF v ψ))))
tr-exact v (xor φ ψ) = compound v (xor φ ψ) e (lift2-classical _!=B_ (evalF v φ) (evalF v ψ)) (λ _ → refl)
  where
  e : cev v (evTr (xor φ ψ)) ≡ (zxor (evalF v φ) (evalF v ψ) ==V T)
  e = trans (bin-cev v _!=B_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ)))
        (trans (cong4 (Bx _!=B_) (snd (tr-exact v φ) true) (snd (tr-exact v φ) false) (snd (tr-exact v ψ) true) (snd (tr-exact v ψ) false))
          (sym (l-xor (evalF v φ) (evalF v ψ))))
tr-exact v (xnor φ ψ) = compound v (xnor φ ψ) e (lift2-classical _==B_ (evalF v φ) (evalF v ψ)) (λ _ → refl)
  where
  e : cev v (evTr (xnor φ ψ)) ≡ (zxnor (evalF v φ) (evalF v ψ) ==V T)
  e = trans (bin-cev v _==B_ (argPoss φ (evTr φ)) (argPoss ψ (evTr ψ)))
        (trans (cong4 (Bx _==B_) (snd (tr-exact v φ) true) (snd (tr-exact v φ) false) (snd (tr-exact v ψ) true) (snd (tr-exact v ψ) false))
          (sym (l-xnor (evalF v φ) (evalF v ψ))))

-- ZTL IS THE CLASSICAL LOGIC OF EVIDENCE: a formula is T iff its translation is classically true.
ztl-is-evidence-logic : (v : ℕ → V) (φ : Fm) → (evalF v φ ≡ T) ↔ (cev v (evTr φ) ≡ true)
ztl-is-evidence-logic v φ = mk↔ (λ h → trans (fst (tr-exact v φ)) (eqT h)) (λ h → ==V-sound _ _ (trans (sym (fst (tr-exact v φ))) h))
  where
  eqT : {x : V} → x ≡ T → (x ==V T) ≡ true
  eqT refl = refl
