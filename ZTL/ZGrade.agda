-- ZTL.ZGrade — the judge's GRADE as a kernel decision, with its meaning proved. For a claim φ under a marking m: HEREDITARY
-- (the value is the same under EVERY refinement of the marks), STABLE (the same under every COMPLETION); grade =
-- hereditary / sound (stable, not hereditary) / until-verification (not stable). Both bits quantify over infinitely many
-- valuations; here they are decided by walking only the marked atoms OF THE FORMULA (heredB, stableB), and the walk is
-- proved to mean the definition IN BOTH DIRECTIONS — so a grade computed by evaluation IS a theorem about the claim.
-- A negative bit needs no walk: one changing completion is a proof (notStable-witness).
-- Twin of ../ZTL/lean/ZGrade.lean (own claim language with constants, as there; veq = _==V_).
module ZTL.ZGrade where

open import Prelude.Base
open import Prelude.List using (_++_)
open import ZTL.Values hiding (isZ)
open import ZTL.ContextClosure using (eqb; eqb-true; eqb-refl)

-- Claims: atoms, constants, and the kernel's six connectives.
data Fm : Set where
  atom : ℕ → Fm
  cst : V → Fm
  neg : Fm → Fm
  conj disj imp xor xnor : Fm → Fm → Fm

evalF : (ℕ → V) → Fm → V
evalF m (atom n) = m n
evalF m (cst v) = v
evalF m (neg φ) = znot (evalF m φ)
evalF m (conj φ ψ) = zand (evalF m φ) (evalF m ψ)
evalF m (disj φ ψ) = zor (evalF m φ) (evalF m ψ)
evalF m (imp φ ψ) = zimp (evalF m φ) (evalF m ψ)
evalF m (xor φ ψ) = zxor (evalF m φ) (evalF m ψ)
evalF m (xnor φ ψ) = zxnor (evalF m φ) (evalF m ψ)

-- w refines m: every verified atom of m keeps its value.
refines : (ℕ → V) → (ℕ → V) → Set
refines m w = (n : ℕ) → ¬ (m n ≡ Z) → w n ≡ m n

Hered Stable : (ℕ → V) → Fm → Set
Hered m φ = (w : ℕ → V) → refines m w → evalF w φ ≡ evalF m φ
Stable m φ = (w : ℕ → V) → refines m w → ((n : ℕ) → ¬ (w n ≡ Z)) → evalF w φ ≡ evalF m φ

------------------------------------------------------------------------
-- Decidable pieces

veq : V → V → Bool
veq = _==V_

veq-eq : {a b : V} → veq a b ≡ true → a ≡ b
veq-eq {a} {b} = ==V-sound a b

veq-refl : (a : V) → veq a a ≡ true
veq-refl = ==V-refl

veq-ne : {a b : V} → veq a b ≡ false → ¬ (a ≡ b)
veq-ne {a} h refl = true≢false (trans (sym (veq-refl a)) h)

isZ : V → Bool
isZ Z = true
isZ T = false
isZ F = false

isZ-true : {a : V} → isZ a ≡ true → a ≡ Z
isZ-true {Z} _ = refl
isZ-true {T} ()
isZ-true {F} ()

isZ-false : {a : V} → isZ a ≡ false → ¬ (a ≡ Z)
isZ-false {Z} ()
isZ-false {T} _ ()
isZ-false {F} _ ()

atomsL : Fm → List ℕ
atomsL (atom n) = n ∷ []
atomsL (cst _) = []
atomsL (neg φ) = atomsL φ
atomsL (conj φ ψ) = atomsL φ ++ atomsL ψ
atomsL (disj φ ψ) = atomsL φ ++ atomsL ψ
atomsL (imp φ ψ) = atomsL φ ++ atomsL ψ
atomsL (xor φ ψ) = atomsL φ ++ atomsL ψ
atomsL (xnor φ ψ) = atomsL φ ++ atomsL ψ

beq-self : (n : ℕ) → eqb n n ≡ true
beq-self = eqb-refl

memB : ℕ → List ℕ → Bool
memB n [] = false
memB n (a ∷ l) = eqb n a || memB n l

or-r : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
or-r true _ = refl
or-r false h = h

memB-app-l : (n : ℕ) (l r : List ℕ) → memB n l ≡ true → memB n (l ++ r) ≡ true
memB-app-l n [] r ()
memB-app-l n (a ∷ l) r h with eqb n a
... | true = refl
... | false = memB-app-l n l r h

memB-app-r : (n : ℕ) (l r : List ℕ) → memB n r ≡ true → memB n (l ++ r) ≡ true
memB-app-r n [] r h = h
memB-app-r n (a ∷ l) r h = or-r (eqb n a) (memB-app-r n l r h)

memB-self : (n : ℕ) (l : List ℕ) → memB n (n ∷ l) ≡ true
memB-self n l rewrite eqb-refl n = refl

-- The value depends only on the atoms of the claim.
evalF-congr : {m w : ℕ → V} (φ : Fm) → ((n : ℕ) → memB n (atomsL φ) ≡ true → w n ≡ m n) → evalF w φ ≡ evalF m φ
evalF-congr (atom n) h = h n (memB-self n [])
evalF-congr (cst _) h = refl
evalF-congr (neg φ) h = cong znot (evalF-congr φ h)
evalF-congr (conj φ ψ) h = cong₂ zand (evalF-congr φ (λ n hn → h n (memB-app-l n (atomsL φ) (atomsL ψ) hn))) (evalF-congr ψ (λ n hn → h n (memB-app-r n (atomsL φ) (atomsL ψ) hn)))
evalF-congr (disj φ ψ) h = cong₂ zor (evalF-congr φ (λ n hn → h n (memB-app-l n (atomsL φ) (atomsL ψ) hn))) (evalF-congr ψ (λ n hn → h n (memB-app-r n (atomsL φ) (atomsL ψ) hn)))
evalF-congr (imp φ ψ) h = cong₂ zimp (evalF-congr φ (λ n hn → h n (memB-app-l n (atomsL φ) (atomsL ψ) hn))) (evalF-congr ψ (λ n hn → h n (memB-app-r n (atomsL φ) (atomsL ψ) hn)))
evalF-congr (xor φ ψ) h = cong₂ zxor (evalF-congr φ (λ n hn → h n (memB-app-l n (atomsL φ) (atomsL ψ) hn))) (evalF-congr ψ (λ n hn → h n (memB-app-r n (atomsL φ) (atomsL ψ) hn)))
evalF-congr (xnor φ ψ) h = cong₂ zxnor (evalF-congr φ (λ n hn → h n (memB-app-l n (atomsL φ) (atomsL ψ) hn))) (evalF-congr ψ (λ n hn → h n (memB-app-r n (atomsL φ) (atomsL ψ) hn)))

------------------------------------------------------------------------
-- The walks

upd : (ℕ → V) → ℕ → V → ℕ → V
upd m a x n = if eqb n a then x else m n

-- Every refinement of m on the atoms L (each mark → T, F or kept); every completion (each mark → T or F).
allRef allCom : ((ℕ → V) → Bool) → (ℕ → V) → List ℕ → Bool
allRef P m [] = P m
allRef P m (a ∷ L) = if isZ (m a) then (allRef P (upd m a T) L && allRef P (upd m a F) L && allRef P m L) else allRef P m L
allCom P m [] = P m
allCom P m (a ∷ L) = if isZ (m a) then (allCom P (upd m a T) L && allCom P (upd m a F) L) else allCom P m L

heredB stableB : (ℕ → V) → Fm → Bool
heredB m φ = allRef (λ w → veq (evalF w φ) (evalF m φ)) m (atomsL φ)
stableB m φ = allCom (λ w → veq (evalF w φ) (evalF m φ)) m (atomsL φ)

------------------------------------------------------------------------
-- The walks mean the definitions

boolCase : {A : Set} (b : Bool) → (b ≡ true → A) → (b ≡ false → A) → A
boolCase true t f = t refl
boolCase false t f = f refl

if-true : {A : Set} {x y : A} (c : Bool) → c ≡ true → (if c then x else y) ≡ x
if-true .true refl = refl

if-false : {A : Set} {x y : A} (c : Bool) → c ≡ false → (if c then x else y) ≡ y
if-false .false refl = refl

and-true-split : {a b : Bool} → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
and-true-split {true} h = refl , h
and-true-split {false} ()

upd-same : (m : ℕ → V) (a : ℕ) (x : V) → upd m a x a ≡ x
upd-same m a x rewrite eqb-refl a = refl

upd-other : (m : ℕ → V) {a n : ℕ} (x : V) → eqb n a ≡ false → upd m a x n ≡ m n
upd-other m x h rewrite h = refl

refines-refl : (m : ℕ → V) → refines m m
refines-refl m _ _ = refl

refines-trans : {m u w : ℕ → V} → refines m u → refines u w → refines m w
refines-trans {m} {u} {w} h1 h2 n hn = trans (h2 n (λ z → hn (trans (sym (h1 n hn)) z))) (h1 n hn)

refines-upd : {m : ℕ → V} {a : ℕ} → m a ≡ Z → (x : V) → refines m (upd m a x)
refines-upd {m} {a} ha x n hn = boolCase (eqb n a)
  (λ e → ⊥-elim (hn (trans (cong m (eqb-true n a e)) ha)))
  (λ e → upd-other m x e)

at-a : {m w : ℕ → V} {a n : ℕ} {x : V} → eqb n a ≡ true → w a ≡ x → w n ≡ upd m a x n
at-a {m} {w} {a} {n} {x} e hwa = trans (cong w (eqb-true n a e)) (trans hwa (sym (trans (cong (upd m a x) (eqb-true n a e)) (upd-same m a x))))

step-ref : {m w : ℕ → V} {a : ℕ} {x : V} → refines m w → w a ≡ x → refines (upd m a x) w
step-ref {m} {w} {a} {x} hw hwa n hn = boolCase (eqb n a)
  (λ e → at-a {m} {w} e hwa)
  (λ e → trans (hw n (λ z → hn (trans (upd-other m x e) z))) (sym (upd-other m x e)))

memB-cons-false : {n a : ℕ} {L : List ℕ} → eqb n a ≡ false → memB n L ≡ false → memB n (a ∷ L) ≡ false
memB-cons-false e h rewrite e = h

step-out : {m w : ℕ → V} {a : ℕ} {L : List ℕ} {x : V} → w a ≡ x → ((n : ℕ) → memB n (a ∷ L) ≡ false → w n ≡ m n) →
  (n : ℕ) → memB n L ≡ false → w n ≡ upd m a x n
step-out {m} {w} {a} {L} {x} hwa ho n hn = boolCase (eqb n a)
  (λ e → at-a {m} {w} e hwa)
  (λ e → trans (ho n (memB-cons-false {n} {a} {L} e hn)) (sym (upd-other m x e)))

step-out-same : {m w : ℕ → V} {a : ℕ} {L : List ℕ} → w a ≡ m a → ((n : ℕ) → memB n (a ∷ L) ≡ false → w n ≡ m n) →
  (n : ℕ) → memB n L ≡ false → w n ≡ m n
step-out-same {m} {w} {a} {L} hwa ho n hn = boolCase (eqb n a)
  (λ e → trans (cong w (eqb-true n a e)) (trans hwa (cong m (sym (eqb-true n a e)))))
  (λ e → ho n (memB-cons-false {n} {a} {L} e hn))

module Walks (P : (ℕ → V) → Bool) (Pext : (u u' : ℕ → V) → ((n : ℕ) → u n ≡ u' n) → P u ≡ P u') where

  allRef-sound : (L : List ℕ) (m : ℕ → V) → allRef P m L ≡ true → (w : ℕ → V) → refines m w →
    ((n : ℕ) → memB n L ≡ false → w n ≡ m n) → P w ≡ true
  allRef-sound [] m h w _ ho = trans (Pext w m (λ n → ho n refl)) h
  allRef-sound (a ∷ L) m h w hw ho = boolCase (isZ (m a)) yes' no'
    where
    yes' : isZ (m a) ≡ true → P w ≡ true
    yes' hz = go (w a) refl
      where
      h' = and-true-split (trans (sym (if-true {x = allRef P (upd m a T) L && allRef P (upd m a F) L && allRef P m L} {y = allRef P m L} _ hz)) h)
      go : (x : V) → w a ≡ x → P w ≡ true
      go T hwa = allRef-sound L _ (fst h') w (step-ref hw hwa) (step-out {m} {w} {a} {L} hwa ho)
      go F hwa = allRef-sound L _ (fst (and-true-split (snd h'))) w (step-ref hw hwa) (step-out {m} {w} {a} {L} hwa ho)
      go Z hwa = allRef-sound L m (snd (and-true-split (snd h'))) w hw (step-out-same {m} {w} {a} {L} (trans hwa (sym (isZ-true hz))) ho)
    no' : isZ (m a) ≡ false → P w ≡ true
    no' hz = allRef-sound L m (trans (sym (if-false {x = allRef P (upd m a T) L && allRef P (upd m a F) L && allRef P m L} {y = allRef P m L} _ hz)) h) w hw
      (step-out-same {m} {w} {a} {L} (hw a (isZ-false hz)) ho)

  allCom-sound : (L : List ℕ) (m : ℕ → V) → allCom P m L ≡ true → (w : ℕ → V) → refines m w →
    ((n : ℕ) → memB n L ≡ true → ¬ (w n ≡ Z)) → ((n : ℕ) → memB n L ≡ false → w n ≡ m n) → P w ≡ true
  allCom-sound [] m h w _ _ ho = trans (Pext w m (λ n → ho n refl)) h
  allCom-sound (a ∷ L) m h w hw ht ho = boolCase (isZ (m a)) yes' no'
    where
    hta : ¬ (w a ≡ Z)
    hta = ht a (memB-self a L)
    htL : (n : ℕ) → memB n L ≡ true → ¬ (w n ≡ Z)
    htL n hn = ht n (or-r (eqb n a) hn)
    yes' : isZ (m a) ≡ true → P w ≡ true
    yes' hz = go (w a) refl
      where
      h' = and-true-split (trans (sym (if-true {x = allCom P (upd m a T) L && allCom P (upd m a F) L} {y = allCom P m L} _ hz)) h)
      go : (x : V) → w a ≡ x → P w ≡ true
      go T hwa = allCom-sound L _ (fst h') w (step-ref hw hwa) htL (step-out {m} {w} {a} {L} hwa ho)
      go F hwa = allCom-sound L _ (snd h') w (step-ref hw hwa) htL (step-out {m} {w} {a} {L} hwa ho)
      go Z hwa = ⊥-elim (hta hwa)
    no' : isZ (m a) ≡ false → P w ≡ true
    no' hz = allCom-sound L m (trans (sym (if-false {x = allCom P (upd m a T) L && allCom P (upd m a F) L} {y = allCom P m L} _ hz)) h) w hw htL
      (step-out-same {m} {w} {a} {L} (hw a (isZ-false hz)) ho)

open Walks public

and-false3 : (a b c : Bool) → (a && b && c) ≡ false → (a ≡ false) ⊎ ((b ≡ false) ⊎ (c ≡ false))
and-false3 false b c _ = inl refl
and-false3 true false c _ = inr (inl refl)
and-false3 true true false _ = inr (inr refl)
and-false3 true true true ()

and-false2 : (a b : Bool) → (a && b) ≡ false → (a ≡ false) ⊎ (b ≡ false)
and-false2 false b _ = inl refl
and-false2 true false _ = inr refl
and-false2 true true ()

Witness : ((ℕ → V) → Bool) → (ℕ → V) → Set
Witness P m = Σ (ℕ → V) (λ w → refines m w × (P w ≡ false))

allRef-complete : (P : (ℕ → V) → Bool) (L : List ℕ) (m : ℕ → V) → allRef P m L ≡ false → Witness P m
allRef-complete P [] m h = m , refines-refl m , h
allRef-complete P (a ∷ L) m h = boolCase (isZ (m a)) yes' no'
  where
  yes' : isZ (m a) ≡ true → Witness P m
  yes' hz with and-false3 (allRef P (upd m a T) L) (allRef P (upd m a F) L) (allRef P m L)
                 (trans (sym (if-true {x = allRef P (upd m a T) L && allRef P (upd m a F) L && allRef P m L} {y = allRef P m L} _ hz)) h)
  ... | inl h1 with allRef-complete P L _ h1
  ...   | w , hw , hp = w , refines-trans (refines-upd (isZ-true hz) T) hw , hp
  yes' hz | inr (inl h2) with allRef-complete P L _ h2
  ...   | w , hw , hp = w , refines-trans (refines-upd (isZ-true hz) F) hw , hp
  yes' hz | inr (inr h3) = allRef-complete P L m h3
  no' : isZ (m a) ≡ false → Witness P m
  no' hz = allRef-complete P L m (trans (sym (if-false {x = allRef P (upd m a T) L && allRef P (upd m a F) L && allRef P m L} {y = allRef P m L} _ hz)) h)

WitnessC : ((ℕ → V) → Bool) → (ℕ → V) → List ℕ → Set
WitnessC P m L = Σ (ℕ → V) (λ w → refines m w × ((n : ℕ) → memB n L ≡ true → ¬ (w n ≡ Z)) × (P w ≡ false))

allCom-complete : (P : (ℕ → V) → Bool) (L : List ℕ) (m : ℕ → V) → allCom P m L ≡ false → WitnessC P m L
allCom-complete P [] m h = m , refines-refl m , (λ n ()) , h
allCom-complete P (a ∷ L) m h = boolCase (isZ (m a)) yes' no'
  where
  ext : {u w : ℕ → V} → refines u w → ¬ (u a ≡ Z) → ((n : ℕ) → memB n L ≡ true → ¬ (w n ≡ Z)) → (n : ℕ) → memB n (a ∷ L) ≡ true → ¬ (w n ≡ Z)
  ext {u} {w} hw hua hL n hn = boolCase (eqb n a)
    (λ e z → hua (trans (sym (hw a hua)) (trans (cong w (sym (eqb-true n a e))) z)))
    (λ e → hL n (trans (sym (cong (λ t → t || memB n L) e)) hn))
  upd-nz : (x : V) → ¬ (x ≡ Z) → ¬ (upd m a x a ≡ Z)
  upd-nz x hx z = hx (trans (sym (upd-same m a x)) z)
  TZ : ¬ (T ≡ Z)
  TZ ()
  FZ : ¬ (F ≡ Z)
  FZ ()
  yes' : isZ (m a) ≡ true → WitnessC P m (a ∷ L)
  yes' hz with and-false2 (allCom P (upd m a T) L) (allCom P (upd m a F) L)
                 (trans (sym (if-true {x = allCom P (upd m a T) L && allCom P (upd m a F) L} {y = allCom P m L} _ hz)) h)
  ... | inl h1 with allCom-complete P L _ h1
  ...   | w , hw , hL , hp = w , refines-trans (refines-upd (isZ-true hz) T) hw , ext hw (upd-nz T TZ) hL , hp
  yes' hz | inr h2 with allCom-complete P L _ h2
  ...   | w , hw , hL , hp = w , refines-trans (refines-upd (isZ-true hz) F) hw , ext hw (upd-nz F FZ) hL , hp
  no' : isZ (m a) ≡ false → WitnessC P m (a ∷ L)
  no' hz with allCom-complete P L m (trans (sym (if-false {x = allCom P (upd m a T) L && allCom P (upd m a F) L} {y = allCom P m L} _ hz)) h)
  ... | w , hw , hL , hp = w , hw , ext hw (isZ-false hz) hL , hp

------------------------------------------------------------------------
-- The two bits are the definitions

pext : (φ : Fm) (v : V) (u u' : ℕ → V) → ((n : ℕ) → u n ≡ u' n) → veq (evalF u φ) v ≡ veq (evalF u' φ) v
pext φ v u u' h = cong (λ x → veq x v) (evalF-congr φ (λ n _ → h n))

-- The restriction of w to the atoms L, m elsewhere.
restr : (ℕ → V) → (ℕ → V) → List ℕ → ℕ → V
restr m w L n = if memB n L then w n else m n

restr-refines : {m w : ℕ → V} → refines m w → (L : List ℕ) → refines m (restr m w L)
restr-refines {m} {w} hw L n hn = boolCase (memB n L)
  (λ e → trans (if-true {x = w n} {y = m n} _ e) (hw n hn))
  (λ e → if-false {x = w n} {y = m n} _ e)

restr-out : (m w : ℕ → V) (L : List ℕ) (n : ℕ) → memB n L ≡ false → restr m w L n ≡ m n
restr-out m w L n e = if-false {x = w n} {y = m n} _ e

restr-on : (m w : ℕ → V) (L : List ℕ) (n : ℕ) → memB n L ≡ true → restr m w L n ≡ w n
restr-on m w L n e = if-true {x = w n} {y = m n} _ e

heredB-sound : {m : ℕ → V} {φ : Fm} → heredB m φ ≡ true → Hered m φ
heredB-sound {m} {φ} h w hw =
  trans (sym (evalF-congr {w} {restr m w (atomsL φ)} φ (restr-on m w (atomsL φ))))
    (veq-eq (allRef-sound _ (pext φ (evalF m φ)) (atomsL φ) m h (restr m w (atomsL φ)) (restr-refines hw (atomsL φ)) (restr-out m w (atomsL φ))))

heredB-complete : {m : ℕ → V} {φ : Fm} → heredB m φ ≡ false → ¬ Hered m φ
heredB-complete {m} {φ} h H with allRef-complete _ (atomsL φ) m h
... | w , hw , hp = true≢false (trans (sym (trans (cong (λ x → veq x (evalF m φ)) (H w hw)) (veq-refl (evalF m φ)))) hp)

stableB-sound : {m : ℕ → V} {φ : Fm} → stableB m φ ≡ true → Stable m φ
stableB-sound {m} {φ} h w hw ht =
  trans (sym (evalF-congr {w} {restr m w (atomsL φ)} φ (restr-on m w (atomsL φ))))
    (veq-eq (allCom-sound _ (pext φ (evalF m φ)) (atomsL φ) m h (restr m w (atomsL φ)) (restr-refines hw (atomsL φ))
      (λ n hn z → ht n (trans (sym (restr-on m w (atomsL φ) n hn)) z)) (restr-out m w (atomsL φ))))

-- Total from non-Z on the atoms: the other marks to T.
totalM : (ℕ → V) → ℕ → V
totalM w n = if isZ (w n) then T else w n

stableB-complete : {m : ℕ → V} {φ : Fm} → stableB m φ ≡ false → ¬ Stable m φ
stableB-complete {m} {φ} h H with allCom-complete _ (atomsL φ) m h
... | w , hw , hL , hp = true≢false (trans (sym (trans (cong (λ x → veq x (evalF m φ)) (trans (sym ee) (H (totalM w) tw tt'))) (veq-refl (evalF m φ)))) hp)
  where
  tw : refines m (totalM w)
  tw n hn = boolCase (isZ (w n))
    (λ hz → ⊥-elim (hn (trans (sym (hw n hn)) (isZ-true hz))))
    (λ hz → trans (if-false {x = T} {y = w n} _ hz) (hw n hn))
  tt' : (n : ℕ) → ¬ (totalM w n ≡ Z)
  tt' n = boolCase (isZ (w n))
    (λ hz z → TZ (trans (sym (if-true {x = T} {y = w n} _ hz)) z))
    (λ hz z → isZ-false hz (trans (sym (if-false {x = T} {y = w n} _ hz)) z))
    where
    TZ : ¬ (T ≡ Z)
    TZ ()
  ee : evalF (totalM w) φ ≡ evalF w φ
  ee = evalF-congr φ (λ n hn → boolCase (isZ (w n))
    (λ hz → ⊥-elim (hL n hn (isZ-true hz)))
    (λ hz → if-false {x = T} {y = w n} _ hz))

------------------------------------------------------------------------
-- A witness instead of the walk (for claims with many marks)

wS : (ℕ → V) → List ℕ → ℕ → V
wS m S n = if isZ (m n) then (if memB n S then F else T) else m n

wS-refines : (m : ℕ → V) (S : List ℕ) → refines m (wS m S)
wS-refines m S n hn = boolCase (isZ (m n))
  (λ hz → ⊥-elim (hn (isZ-true hz)))
  (λ hz → if-false {x = if memB n S then F else T} {y = m n} _ hz)

wS-total : (m : ℕ → V) (S : List ℕ) (n : ℕ) → ¬ (wS m S n ≡ Z)
wS-total m S n = boolCase (isZ (m n))
  (λ hz z → inner (trans (sym (if-true {x = if memB n S then F else T} {y = m n} _ hz)) z))
  (λ hz z → isZ-false hz (trans (sym (if-false {x = if memB n S then F else T} {y = m n} _ hz)) z))
  where
  inner : ¬ ((if memB n S then F else T) ≡ Z)
  inner with memB n S
  ... | true = λ ()
  ... | false = λ ()

-- ONE COMPLETION THAT CHANGES THE VALUE: the claim is not stable (so not hereditary either).
notStable-witness : {m : ℕ → V} {φ : Fm} (S : List ℕ) → veq (evalF (wS m S) φ) (evalF m φ) ≡ false → ¬ Stable m φ × ¬ Hered m φ
notStable-witness {m} S h = (λ H → veq-ne h (H _ (wS-refines m S) (wS-total m S))) , (λ H → veq-ne h (H _ (wS-refines m S)))

------------------------------------------------------------------------
-- The grade

data Grade : Set where
  hereditary sound untilVerification : Grade

grade : (ℕ → V) → Fm → Grade
grade m φ = if heredB m φ then hereditary else (if stableB m φ then sound else untilVerification)

-- WHAT A COMPUTED GRADE MEANS.
grade-hereditary : {m : ℕ → V} {φ : Fm} → grade m φ ≡ hereditary → Hered m φ
grade-hereditary {m} {φ} h with heredB m φ in hh
... | true = heredB-sound {m} {φ} hh
... | false with stableB m φ
...   | true = ⊥-elim (sh h)
  where
  sh : ¬ (sound ≡ hereditary)
  sh ()
...   | false = ⊥-elim (uh h)
  where
  uh : ¬ (untilVerification ≡ hereditary)
  uh ()

grade-sound : {m : ℕ → V} {φ : Fm} → grade m φ ≡ sound → Stable m φ × ¬ Hered m φ
grade-sound {m} {φ} h with heredB m φ in hh
... | true = ⊥-elim (hs h)
  where
  hs : ¬ (hereditary ≡ sound)
  hs ()
... | false with stableB m φ in hs
...   | true = stableB-sound {m} {φ} hs , heredB-complete {m} {φ} hh
...   | false = ⊥-elim (us h)
  where
  us : ¬ (untilVerification ≡ sound)
  us ()

grade-until : {m : ℕ → V} {φ : Fm} → grade m φ ≡ untilVerification → ¬ Stable m φ
grade-until {m} {φ} h with stableB m φ in hs
... | false = stableB-complete {m} {φ} hs
... | true with heredB m φ
...   | true = ⊥-elim (hu h)
  where
  hu : ¬ (hereditary ≡ untilVerification)
  hu ()
...   | false = ⊥-elim (su h)
  where
  su : ¬ (sound ≡ untilVerification)
  su ()
