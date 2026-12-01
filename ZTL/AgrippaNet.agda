-- ZTL.AgrippaNet — the count with "and", "or", "not": knowledge is a value FORCED by acts. A statement rests on an act
-- (the claim m = n, its value computed), a posit (the base sets it), or an EXPRESSION over other statements.
-- SUFFICIENCY (`knows-of-good`): a statement whose reasons bottom out, through and/or/not, in acts alone has a reading,
-- and every reading under EVERY base gives it the same value. THE HONEST COUNTEREXAMPLE (`act-or-dogma`): x := (a true
-- act) ∨ (a dogma) has one value everywhere — an act can override a dogma; with a FALSE act the dogma decides and x
-- reads twice. Controls: the dogma reads twice, the liar never. NECESSITY, constructively
-- (`knows-unless-loop-or-posit`): on a closed finite base, no posit and no loop among the reasons ⇒ knowledge; so
-- whatever is not knowledge rests on a loop (a horn) or a posit (a Thing). Decided by a bounded check and the
-- pigeonhole of ZTL.Agrippa — no excluded middle. The connectives are given — the medium, not derived from the act.
-- Twin of ../ZTL/lean/AgrippaNet.lean.
module ZTL.AgrippaNet where

open import Prelude.Base
open import Prelude.Nat using (_+_; _≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc; ≤-pred; +-zero; +-suc; subst)
open import ZTL.Agrippa using (pigeon; le-split; eqN; unsuc)

-- An expression over statements: a reference to statement n, or not / and / or of expressions.
data Ex : Set where
  eref : ℕ → Ex
  eneg : Ex → Ex
  eand eor : Ex → Ex → Ex

-- What a statement rests on.
data Sup : Set where
  act : ℕ → ℕ → Sup
  posit : ℕ → Sup
  expr : Ex → Sup

Net : Set
Net = ℕ → Sup

evalEx : (ℕ → Bool) → Ex → Bool
evalEx v (eref n) = v n
evalEx v (eneg e) = not (evalEx v e)
evalEx v (eand e f) = evalEx v e && evalEx v f
evalEx v (eor e f) = evalEx v e || evalEx v f

-- n occurs in the expression.
data Refs : Ex → ℕ → Set where
  rref : {n : ℕ} → Refs (eref n) n
  rneg : {e : Ex} {n : ℕ} → Refs e n → Refs (eneg e) n
  randL : {e f : Ex} {n : ℕ} → Refs e n → Refs (eand e f) n
  randR : {e f : Ex} {n : ℕ} → Refs f n → Refs (eand e f) n
  rorL : {e f : Ex} {n : ℕ} → Refs e n → Refs (eor e f) n
  rorR : {e f : Ex} {n : ℕ} → Refs f n → Refs (eor e f) n

-- Two valuations agreeing on every statement an expression mentions give it the same value.
evalEx-congr : (v w : ℕ → Bool) (e : Ex) → ((n : ℕ) → Refs e n → v n ≡ w n) → evalEx v e ≡ evalEx w e
evalEx-congr v w (eref n) h = h n rref
evalEx-congr v w (eneg e) h = cong not (evalEx-congr v w e (λ n hn → h n (rneg hn)))
evalEx-congr v w (eand e f) h = cong₂ _&&_ (evalEx-congr v w e (λ n hn → h n (randL hn))) (evalEx-congr v w f (λ n hn → h n (randR hn)))
evalEx-congr v w (eor e f) h = cong₂ _||_ (evalEx-congr v w e (λ n hn → h n (rorL hn))) (evalEx-congr v w f (λ n hn → h n (rorR hn)))

valS : (ℕ → Bool) → (ℕ → Bool) → Sup → Bool
valS β v (act m n) = eqN m n
valS β v (posit i) = β i
valS β v (expr e) = evalEx v e

-- What a statement's support demands under base β and valuation v.
val : Net → (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool
val N β v y = valS β v (N y)

-- The statements x's value rests on: x, and whatever a member's expression mentions.
data Cone (N : Net) (x : ℕ) : ℕ → Set where
  cself : Cone N x x
  cstep : {y : ℕ} {e : Ex} {z : ℕ} → Cone N x y → N y ≡ expr e → Refs e z → Cone N x z

-- v reads x under base β: every support in x's cone holds.
Reading : Net → (ℕ → Bool) → ℕ → (ℕ → Bool) → Set
Reading N β x v = (y : ℕ) → Cone N x y → v y ≡ val N β v y

-- Resting on acts alone, through at most h steps of and/or/not.
data GoodH (N : Net) : ℕ → ℕ → Set where
  gact : {h y m n : ℕ} → N y ≡ act m n → GoodH N h y
  gexpr : {h y : ℕ} {e : Ex} → N y ≡ expr e → ((z : ℕ) → Refs e z → GoodH N h z) → GoodH N (suc h) y

goodH-mono : {N : Net} {h y : ℕ} → GoodH N h y → GoodH N (suc h) y
goodH-mono (gact ha) = gact ha
goodH-mono (gexpr he hall) = gexpr he (λ z hz → goodH-mono (hall z hz))

-- (Lean: GoodH N (h + d); here d + h, which Agda's addition computes.)
goodH-le : {N : Net} {h y : ℕ} → GoodH N h y → (d : ℕ) → GoodH N (d + h) y
goodH-le g zero = g
goodH-le g (suc d) = goodH-mono (goodH-le g d)

act≢expr : {m n : ℕ} {e : Ex} → ¬ (act m n ≡ expr e)
act≢expr ()

expr-inj : {e e' : Ex} → expr e ≡ expr e' → e ≡ e'
expr-inj refl = refl

cone-good-step : {N : Net} {h y z : ℕ} {e : Ex} → GoodH N h y → N y ≡ expr e → Refs e z → GoodH N h z
cone-good-step (gact ha) hy hz = ⊥-elim (act≢expr (trans (sym ha) hy))
cone-good-step {z = z} (gexpr he hall) hy hz = goodH-mono (hall z (subst (λ t → Refs t z) (sym (expr-inj (trans (sym he) hy))) hz))

-- Every statement in a good statement's cone is good, at the same bound.
cone-good : {N : Net} {h x y : ℕ} → GoodH N h x → Cone N x y → GoodH N h y
cone-good gx cself = gx
cone-good gx (cstep c hy hz) = cone-good-step (cone-good gx c) hy hz

-- Uniqueness, and the base does not matter: two readings, under ANY two bases, agree on a good statement.
good-unique : (N : Net) {β β' v w : ℕ → Bool} {x : ℕ} → Reading N β x v → Reading N β' x w →
  {h y : ℕ} → GoodH N h y → Cone N x y → v y ≡ w y
good-unique N {β} {β'} {v} {w} hv hw {y = y} (gact ha) c =
  trans (trans (hv y c) (cong (valS β v) ha)) (sym (trans (hw y c) (cong (valS β' w) ha)))
good-unique N {β} {β'} {v} {w} hv hw {y = y} (gexpr {e = e} he hall) c =
  trans (trans (hv y c) (cong (valS β v) he))
    (trans (evalEx-congr v w e (λ z hz → good-unique N hv hw (hall z hz) (cstep c he hz))) (sym (trans (hw y c) (cong (valS β' w) he))))

ev0 : (ℕ → Bool) → Sup → Bool
ev0 β (act m n) = eqN m n
ev0 β (posit i) = β i
ev0 β (expr _) = false

-- The evaluator with fuel: acts and posits at once, an expression from the previous fuel.
ev : Net → (ℕ → Bool) → ℕ → ℕ → Bool
ev N β zero y = ev0 β (N y)
ev N β (suc k) y = valS β (ev N β k) (N y)

ev-act : (N : Net) (β : ℕ → Bool) {y m n : ℕ} → N y ≡ act m n → (k : ℕ) → ev N β k y ≡ eqN m n
ev-act N β ha zero = cong (ev0 β) ha
ev-act N β ha (suc k) = cong (valS β (ev N β k)) ha

ev-expr : (N : Net) (β : ℕ → Bool) {y : ℕ} {e : Ex} → N y ≡ expr e → (k : ℕ) → ev N β (suc k) y ≡ evalEx (ev N β k) e
ev-expr N β he k = cong (valS β (ev N β k)) he

-- One more fuel changes nothing on a good statement.
ev-step : (N : Net) (β : ℕ → Bool) {h y : ℕ} → GoodH N h y → ev N β (suc h) y ≡ ev N β h y
ev-step N β {h} (gact ha) = trans (ev-act N β ha (suc h)) (sym (ev-act N β ha h))
ev-step N β (gexpr {h} {e = e} he hall) =
  trans (ev-expr N β he (suc h)) (trans (evalEx-congr _ _ e (λ z hz → ev-step N β (hall z hz))) (sym (ev-expr N β he h)))

-- Past its bound, a good statement's evaluation is stable.
ev-stable : (N : Net) (β : ℕ → Bool) {h y : ℕ} → GoodH N h y → (d : ℕ) → ev N β (d + h) y ≡ ev N β h y
ev-stable N β g zero = refl
ev-stable N β g (suc d) = trans (ev-step N β (goodH-le g d)) (ev-stable N β g d)

reads-at : (N : Net) (β : ℕ → Bool) {h y : ℕ} → GoodH N h y → ev N β (suc h) y ≡ val N β (ev N β (suc h)) y
reads-at N β {h} (gact ha) = trans (ev-act N β ha (suc h)) (sym (cong (valS β (ev N β (suc h))) ha))
reads-at N β (gexpr {h} {e = e} he hall) =
  trans (cong (valS β (ev N β (suc h))) he)
    (trans (evalEx-congr _ _ e (λ z hz → sym (ev-step N β (goodH-mono (hall z hz))))) (sym (cong (valS β (ev N β (suc (suc h)))) he)))

-- SUFFICIENCY: a statement resting on acts alone has a reading, and every reading under every base gives it the
-- same value — knowledge, independent of the base.
knows-of-good : (N : Net) {h x : ℕ} → GoodH N h x →
  ((β : ℕ → Bool) → Σ (ℕ → Bool) (λ v → Reading N β x v)) ×
  ((β β' v w : ℕ → Bool) → Reading N β x v → Reading N β' x w → v x ≡ w x)
knows-of-good N {h} gx = (λ β → ev N β (suc h) , λ y c → reads-at N β (cone-good gx c)) ,
  (λ β β' v w hv hw → good-unique N hv hw gx cself)

------------------------------------------------------------------------
-- Necessity: no loop and no posit among the reasons ⇒ knowledge

-- y rests directly on z.
Dep : Net → ℕ → ℕ → Set
Dep N y z = Σ Ex (λ e → (N y ≡ expr e) × Refs e z)

-- A loop among x's reasons: some y in x's cone returns to itself in L + 1 ≥ 1 steps.
Loop : Net → ℕ → Set
Loop N x = Σ ℕ (λ y → Cone N x y × Σ (ℕ → ℕ) (λ q → Σ ℕ (λ L →
  (q 0 ≡ y) × (q (suc L) ≡ y) × ((i : ℕ) → i ≤ L → Dep N (q i) (q (suc i))))))

-- A closed base of n statements: what the first n mention is among them.
ClosedN : Net → ℕ → Set
ClosedN N n = (y : ℕ) (e : Ex) (z : ℕ) → suc y ≤ n → N y ≡ expr e → Refs e z → suc z ≤ n

-- Every statement an expression's check needs is true.
allB : (ℕ → Bool) → Ex → Bool
allB f (eref n) = f n
allB f (eneg e) = allB f e
allB f (eand e g) = allB f e && allB f g
allB f (eor e g) = allB f e && allB f g

and-l : {x y : Bool} → (x && y) ≡ true → x ≡ true
and-l {true} _ = refl
and-l {false} ()
and-r : {x y : Bool} → (x && y) ≡ true → y ≡ true
and-r {true} h = h
and-r {false} ()

allB-true : (f : ℕ → Bool) (e : Ex) → allB f e ≡ true → (z : ℕ) → Refs e z → f z ≡ true
allB-true f (eref n) h .n rref = h
allB-true f (eneg e) h z (rneg r) = allB-true f e h z r
allB-true f (eand e g) h z (randL r) = allB-true f e (and-l {allB f e} h) z r
allB-true f (eand e g) h z (randR r) = allB-true f g (and-r {allB f e} h) z r
allB-true f (eor e g) h z (rorL r) = allB-true f e (and-l {allB f e} h) z r
allB-true f (eor e g) h z (rorR r) = allB-true f g (and-r {allB f e} h) z r

allB-false : (f : ℕ → Bool) (e : Ex) → allB f e ≡ false → Σ ℕ (λ z → Refs e z × (f z ≡ false))
allB-false f (eref n) h = n , rref , h
allB-false f (eneg e) h with allB-false f e h
... | z , r , hf = z , rneg r , hf
allB-false f (eand e g) h with allB f e in he
... | false with allB-false f e he
...   | z , r , hf = z , randL r , hf
allB-false f (eand e g) h | true with allB-false f g h
...   | z , r , hf = z , randR r , hf
allB-false f (eor e g) h with allB f e in he
... | false with allB-false f e he
...   | z , r , hf = z , rorL r , hf
allB-false f (eor e g) h | true with allB-false f g h
...   | z , r , hf = z , rorR r , hf

refs-nonempty : (e : Ex) → Σ ℕ (λ z → Refs e z)
refs-nonempty (eref n) = n , rref
refs-nonempty (eneg e) with refs-nonempty e
... | z , r = z , rneg r
refs-nonempty (eand e _) with refs-nonempty e
... | z , r = z , randL r
refs-nonempty (eor e _) with refs-nonempty e
... | z , r = z , rorL r

gb0 : Sup → Bool
gb0 (act _ _) = true
gb0 (posit _) = false
gb0 (expr _) = false

gbS : (ℕ → Bool) → Sup → Bool
gbS f (act _ _) = true
gbS f (posit _) = false
gbS f (expr e) = allB f e

-- The bounded check: does y rest on acts alone within k steps? Decided, not assumed.
goodB : Net → ℕ → ℕ → Bool
goodB N zero y = gb0 (N y)
goodB N (suc k) y = gbS (goodB N k) (N y)

goodB-sound : (N : Net) (k y : ℕ) → goodB N k y ≡ true → GoodH N k y
goodB-sound N zero y h with N y in hy
... | act m n = gact hy
... | posit i = ⊥-elim (false≢true h)
  where
  false≢true : ¬ (false ≡ true)
  false≢true ()
... | expr e = ⊥-elim (false≢true h)
  where
  false≢true : ¬ (false ≡ true)
  false≢true ()
goodB-sound N (suc k) y h with N y in hy
... | act m n = gact hy
... | posit i = ⊥-elim (false≢true h)
  where
  false≢true : ¬ (false ≡ true)
  false≢true ()
... | expr e = gexpr hy (λ z hz → goodB-sound N k z (allB-true _ e h z hz))

NoPosit : Net → ℕ → Set
NoPosit N x = (y : ℕ) → Cone N x y → (i : ℕ) → ¬ (N y ≡ posit i)

FailPath : Net → ℕ → ℕ → ℕ → Set
FailPath N x k y = Σ (ℕ → ℕ) (λ p → (p 0 ≡ y) × ((i : ℕ) → i ≤ k → Dep N (p i) (p (suc i))) × ((i : ℕ) → i ≤ suc k → Cone N x (p i)))

-- A failed check walks: from a statement that fails within k steps, with no posit below it, a path of k + 1
-- dependency steps, every node in x's cone.
fail-path : (N : Net) (x : ℕ) → NoPosit N x → (k y : ℕ) → goodB N k y ≡ false → Cone N x y → FailPath N x k y
fail-path N x np zero y h c with N y in hy
... | act m n = ⊥-elim (true≢false h)
... | posit i = ⊥-elim (np y c i hy)
... | expr e with refs-nonempty e
...   | z , hz = p , refl , dep , cone
  where
  p : ℕ → ℕ
  p zero = y
  p (suc _) = z
  dep : (i : ℕ) → i ≤ 0 → Dep N (p i) (p (suc i))
  dep zero _ = e , hy , hz
  dep (suc i) ()
  cone : (i : ℕ) → i ≤ 1 → Cone N x (p i)
  cone zero _ = c
  cone (suc i) _ = cstep c hy hz
fail-path N x np (suc k) y h c with N y in hy
... | act m n = ⊥-elim (true≢false h)
... | posit i = ⊥-elim (np y c i hy)
... | expr e with allB-false _ e h
...   | z , hz , hf with fail-path N x np k z hf (cstep c hy hz)
...     | q , q0 , qdep , qcone = p , refl , dep , cone
  where
  p : ℕ → ℕ
  p zero = y
  p (suc j) = q j
  dep : (i : ℕ) → i ≤ suc k → Dep N (p i) (p (suc i))
  dep zero _ = e , hy , subst (Refs e) (sym q0) hz
  dep (suc j) hi = qdep j (unsuc hi)
  cone : (i : ℕ) → i ≤ suc (suc k) → Cone N x (p i)
  cone zero _ = c
  cone (suc j) hi = qcone j (unsuc hi)

cone-lt : (N : Net) {n x y : ℕ} → ClosedN N n → suc x ≤ n → Cone N x y → suc y ≤ n
cone-lt N hc hx cself = hx
cone-lt N hc hx (cstep c hy hz) = hc _ _ _ (cone-lt N hc hx c) hy hz

+-mono-l : (a : ℕ) {i d : ℕ} → i ≤ d → a + i ≤ a + d
+-mono-l zero h = h
+-mono-l (suc a) h = s≤s (+-mono-l a h)

-- NECESSITY: on a closed base of n statements, no posit and no loop among x's reasons ⇒ x is knowledge (rests on
-- acts alone, within n steps).
good-unless-loop-or-posit : (N : Net) (n x : ℕ) → ClosedN N n → suc x ≤ n → NoPosit N x → ¬ Loop N x → GoodH N n x
good-unless-loop-or-posit N n x hc hx np nl with goodB N n x in hg
... | true = goodB-sound N n x hg
... | false with fail-path N x np n x hg cself
...   | p , p0 , pdep , pcone with pigeon n p (λ k hk → cone-lt N hc hx (pcone k (≤-trans hk ≤-suc)))
...     | a , b , hab , hbn , heq with le-split hab
...       | d , hd = ⊥-elim (nl (p a , pcone a (≤-trans (≤-trans (≤-pred hab) hbn) ≤-suc) , q , d , cong p (+-zero a) , qret , qdep))
  where
  q : ℕ → ℕ
  q i = p (a + i)
  qret : q (suc d) ≡ p a
  qret = trans (cong p (trans (+-suc a d) hd)) (sym heq)
  qdep : (i : ℕ) → i ≤ d → Dep N (q i) (q (suc i))
  qdep i hi = subst (λ t → Dep N (p (a + i)) (p t)) (sym (+-suc a i))
    (pdep (a + i) (≤-trans (+-mono-l a hi) (≤-trans ≤-suc (subst (λ t → t ≤ n) (sym hd) hbn))))

-- The thesis in one line: on a closed finite base, a statement with no posit and no loop among its reasons has a
-- reading under every base, and one value under every reading and every base.
knows-unless-loop-or-posit : (N : Net) (n x : ℕ) → ClosedN N n → suc x ≤ n → NoPosit N x → ¬ Loop N x →
  ((β : ℕ → Bool) → Σ (ℕ → Bool) (λ v → Reading N β x v)) ×
  ((β β' v w : ℕ → Bool) → Reading N β x v → Reading N β' x w → v x ≡ w x)
knows-unless-loop-or-posit N n x hc hx np nl = knows-of-good N (good-unless-loop-or-posit N n x hc hx np nl)

------------------------------------------------------------------------
-- The counterexample and the controls

Three : ℕ → Set
Three y = (y ≡ 0) ⊎ (y ≡ 1) ⊎ (y ≡ 2)

-- x := a ∨ d, a the act "0 = 0", d the dogma "d because d".
actOrDogma : Net
actOrDogma zero = expr (eor (eref 1) (eref 2))
actOrDogma (suc zero) = act 0 0
actOrDogma (suc (suc _)) = expr (eref 2)

aod-step : {y : ℕ} {e : Ex} {z : ℕ} → Three y → actOrDogma y ≡ expr e → Refs e z → Three z
aod-step (inl refl) refl (rorL rref) = inr (inl refl)
aod-step (inl refl) refl (rorR rref) = inr (inr refl)
aod-step (inr (inl refl)) () _
aod-step (inr (inr refl)) refl rref = inr (inr refl)

cone-aod : {y : ℕ} → Cone actOrDogma 0 y → Three y
cone-aod cself = inl refl
cone-aod (cstep c hy hz) = aod-step (cone-aod c) hy hz

-- THE ACT OVERRIDES THE DOGMA: a dogma sits among x's reasons, and x still has a reading under every base and one
-- value under every reading and every base.
act-or-dogma : ((β : ℕ → Bool) → Σ (ℕ → Bool) (λ v → Reading actOrDogma β 0 v)) ×
  ((β β' v w : ℕ → Bool) → Reading actOrDogma β 0 v → Reading actOrDogma β' 0 w → v 0 ≡ w 0)
act-or-dogma = (λ β → (λ _ → true) , rd β) , λ β β' v w hv hw → trans (v0 β v hv) (sym (v0 β' w hw))
  where
  v1 : (β v : ℕ → Bool) → Reading actOrDogma β 0 v → v 1 ≡ true
  v1 β v hv = hv 1 (cstep cself refl (rorL rref))
  v0 : (β v : ℕ → Bool) → Reading actOrDogma β 0 v → v 0 ≡ true
  v0 β v hv = trans (hv 0 cself) (cong (_|| v 2) (v1 β v hv))
  rd : (β : ℕ → Bool) → Reading actOrDogma β 0 (λ _ → true)
  rd β y c with cone-aod c
  ... | inl refl = refl
  ... | inr (inl refl) = refl
  ... | inr (inr refl) = refl

-- x := b ∨ d with b the FALSE act "0 = 1": the dogma decides, and x reads twice. Only a true act overrides.
falseActOrDogma : Net
falseActOrDogma zero = expr (eor (eref 1) (eref 2))
falseActOrDogma (suc zero) = act 0 1
falseActOrDogma (suc (suc _)) = expr (eref 2)

faod-step : {y : ℕ} {e : Ex} {z : ℕ} → Three y → falseActOrDogma y ≡ expr e → Refs e z → Three z
faod-step (inl refl) refl (rorL rref) = inr (inl refl)
faod-step (inl refl) refl (rorR rref) = inr (inr refl)
faod-step (inr (inl refl)) () _
faod-step (inr (inr refl)) refl rref = inr (inr refl)

cone-faod : {y : ℕ} → Cone falseActOrDogma 0 y → Three y
cone-faod cself = inl refl
cone-faod (cstep c hy hz) = faod-step (cone-faod c) hy hz

base0 : ℕ → Bool
base0 _ = false

false-act-or-dogma-two : Σ (ℕ → Bool) (λ v → Σ (ℕ → Bool) (λ w →
  Reading falseActOrDogma base0 0 v × Reading falseActOrDogma base0 0 w × ¬ (v 0 ≡ w 0)))
false-act-or-dogma-two = v , (λ _ → false) , rv , rw , (λ ())
  where
  v : ℕ → Bool
  v n = not (eqN n 1)
  rv : Reading falseActOrDogma base0 0 v
  rv y c with cone-faod c
  ... | inl refl = refl
  ... | inr (inl refl) = refl
  ... | inr (inr refl) = refl
  rw : Reading falseActOrDogma base0 0 (λ _ → false)
  rw y c with cone-faod c
  ... | inl refl = refl
  ... | inr (inl refl) = refl
  ... | inr (inr refl) = refl

-- The dogma alone: d := d, two readings that disagree.
dogmaNet : Net
dogmaNet _ = expr (eref 0)

dg-step : {y : ℕ} {e : Ex} {z : ℕ} → dogmaNet y ≡ expr e → Refs e z → z ≡ 0
dg-step refl rref = refl

cone-dogma : {y : ℕ} → Cone dogmaNet 0 y → y ≡ 0
cone-dogma cself = refl
cone-dogma (cstep {y} c hy hz) = dg-step {y} hy hz

dogma-net-two : Σ (ℕ → Bool) (λ v → Σ (ℕ → Bool) (λ w →
  Reading dogmaNet base0 0 v × Reading dogmaNet base0 0 w × ¬ (v 0 ≡ w 0)))
dogma-net-two = (λ _ → true) , (λ _ → false) , (λ _ _ → refl) , (λ _ _ → refl) , (λ ())

-- The liar: l := ¬l, no reading under any base.
liarNet : Net
liarNet _ = expr (eneg (eref 0))

no-fix-not : (b : Bool) → ¬ (b ≡ not b)
no-fix-not true ()
no-fix-not false ()

liar-net-zero : (β : ℕ → Bool) → ¬ Σ (ℕ → Bool) (λ v → Reading liarNet β 0 v)
liar-net-zero β (v , hv) = no-fix-not (v 0) (hv 0 cself)
