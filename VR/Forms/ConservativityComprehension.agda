-- VR.Forms.ConservativityComprehension — Theorem III.1, comprehension storey: a language with set abstracts {x : φ},
-- π sends a ∈ {y : ψ} to ψ(a); the full de Bruijn calculus (subst∘lift, lift∘lift, lift∘subst, subst∘subst);
-- conservativity over the operational (abstract-free) fragment; the concrete comprehension axiom.
-- Twin of ../VR/VRCycle/VR/Forms/ConservativityComprehension.lean.
-- AGDA: lift and subst on a variable are defined by RECURSION ON THE INDICES (liftVar, substIdx), proved equal in
-- behaviour to Lean's if-forms by the characterisation lemmas (liftVar-lt/-ge, substIdx-eq/-lt/-gt); the calculus
-- lemmas then follow Lean's case split n < k / n = k / n > k.
module VR.Forms.ConservativityComprehension where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (_≤_; z≤n; s≤s; ≤-refl; ≤-trans; ≤-suc)

_<_ : ℕ → ℕ → Set
m < n = suc m ≤ n

-- trichotomy
data Tri (m n : ℕ) : Set where
  lt : m < n → Tri m n
  eq : m ≡ n → Tri m n
  gt : n < m → Tri m n

tri : (m n : ℕ) → Tri m n
tri zero zero = eq refl
tri zero (suc n) = lt (s≤s z≤n)
tri (suc m) zero = gt (s≤s z≤n)
tri (suc m) (suc n) with tri m n
... | lt h = lt (s≤s h)
... | eq e = eq (cong suc e)
... | gt h = gt (s≤s h)

<-irrefl : {n : ℕ} → ¬ (n < n)
<-irrefl {suc n} (s≤s h) = <-irrefl h

<-≤-trans : {a b c : ℕ} → a < b → b ≤ c → a < c
<-≤-trans h h' = ≤-trans h h'

≤-<-trans : {a b c : ℕ} → a ≤ b → b < c → a < c
≤-<-trans h (s≤s h') = s≤s (≤-trans h h')

unsuc : {x y : ℕ} → suc x ≤ suc y → x ≤ y
unsuc (s≤s p) = p

<→≤ : {a b : ℕ} → a < b → a ≤ b
<→≤ (s≤s h) = ≤-trans h ≤-suc

------------------------------------------------------------------------
-- Index operations

liftVar : ℕ → ℕ → ℕ
liftVar zero n = suc n
liftVar (suc c) zero = zero
liftVar (suc c) (suc n) = suc (liftVar c n)

data Res : Set where
  hit : Res
  miss : ℕ → Res

mapRes : (ℕ → ℕ) → Res → Res
mapRes f hit = hit
mapRes f (miss m) = miss (f m)

substIdx : ℕ → ℕ → Res
substIdx zero zero = hit
substIdx zero (suc n) = miss n
substIdx (suc j) zero = miss zero
substIdx (suc j) (suc n) = mapRes suc (substIdx j n)

liftVar-lt : {c n : ℕ} → n < c → liftVar c n ≡ n
liftVar-lt {suc c} {zero} _ = refl
liftVar-lt {suc c} {suc n} (s≤s h) = cong suc (liftVar-lt h)

liftVar-ge : {c n : ℕ} → c ≤ n → liftVar c n ≡ suc n
liftVar-ge {zero} _ = refl
liftVar-ge {suc c} {suc n} (s≤s h) = cong suc (liftVar-ge h)

substIdx-eq : (j : ℕ) → substIdx j j ≡ hit
substIdx-eq zero = refl
substIdx-eq (suc j) rewrite substIdx-eq j = refl

substIdx-lt : {j n : ℕ} → n < j → substIdx j n ≡ miss n
substIdx-lt {suc j} {zero} _ = refl
substIdx-lt {suc j} {suc n} (s≤s h) rewrite substIdx-lt h = refl

-- j < suc m, i.e. j ≤ m: the index suc m drops to m.
substIdx-gt : {j m : ℕ} → j ≤ m → substIdx j (suc m) ≡ miss m
substIdx-gt {zero} _ = refl
substIdx-gt {suc j} {suc m} (s≤s h) rewrite substIdx-gt h = refl

------------------------------------------------------------------------
-- The language

data Tm : Set
data Fml : Set
data Tm where
  var : ℕ → Tm
  setOf : Fml → Tm        -- {x : φ}, binds index 0
data Fml where
  mem : Tm → Tm → Fml
  bot : Fml
  imp : Fml → Fml → Fml
  all : Fml → Fml

tlift : ℕ → Tm → Tm
flift : ℕ → Fml → Fml
tlift c (var n) = var (liftVar c n)
tlift c (setOf φ) = setOf (flift (suc c) φ)
flift c (mem a b) = mem (tlift c a) (tlift c b)
flift c bot = bot
flift c (imp p q) = imp (flift c p) (flift c q)
flift c (all p) = all (flift (suc c) p)

substRes : Tm → Res → Tm
substRes t hit = t
substRes t (miss m) = var m

tsubst : ℕ → Tm → Tm → Tm
fsubst : ℕ → Tm → Fml → Fml
tsubst j t (var n) = substRes t (substIdx j n)
tsubst j t (setOf φ) = setOf (fsubst (suc j) (tlift 0 t) φ)
fsubst j t (mem a b) = mem (tsubst j t a) (tsubst j t b)
fsubst j t bot = bot
fsubst j t (imp p q) = imp (fsubst j t p) (fsubst j t q)
fsubst j t (all p) = all (fsubst (suc j) (tlift 0 t) p)

------------------------------------------------------------------------
-- The de Bruijn calculus

substIdx-liftVar : (k n : ℕ) → substIdx k (liftVar k n) ≡ miss n
substIdx-liftVar zero n = refl
substIdx-liftVar (suc k) zero = refl
substIdx-liftVar (suc k) (suc n) rewrite substIdx-liftVar k n = refl

tsubst-lift : (k : ℕ) (w u : Tm) → tsubst k w (tlift k u) ≡ u
fsubst-lift : (k : ℕ) (w : Tm) (φ : Fml) → fsubst k w (flift k φ) ≡ φ
tsubst-lift k w (var n) rewrite substIdx-liftVar k n = refl
tsubst-lift k w (setOf φ) = cong setOf (fsubst-lift (suc k) (tlift 0 w) φ)
fsubst-lift k w (mem a b) = cong₂ mem (tsubst-lift k w a) (tsubst-lift k w b)
fsubst-lift k w bot = refl
fsubst-lift k w (imp p q) = cong₂ imp (fsubst-lift k w p) (fsubst-lift k w q)
fsubst-lift k w (all p) = cong all (fsubst-lift (suc k) (tlift 0 w) p)

liftVar-liftVar : (c d n : ℕ) → d ≤ c → liftVar (suc c) (liftVar d n) ≡ liftVar d (liftVar c n)
liftVar-liftVar c zero n _ = refl
liftVar-liftVar (suc c) (suc d) zero _ = refl
liftVar-liftVar (suc c) (suc d) (suc n) (s≤s h) = cong suc (liftVar-liftVar c d n h)

tlift-lift : (c d : ℕ) → d ≤ c → (u : Tm) → tlift (suc c) (tlift d u) ≡ tlift d (tlift c u)
flift-lift : (c d : ℕ) → d ≤ c → (φ : Fml) → flift (suc c) (flift d φ) ≡ flift d (flift c φ)
tlift-lift c d h (var n) = cong var (liftVar-liftVar c d n h)
tlift-lift c d h (setOf φ) = cong setOf (flift-lift (suc c) (suc d) (s≤s h) φ)
flift-lift c d h (mem a b) = cong₂ mem (tlift-lift c d h a) (tlift-lift c d h b)
flift-lift c d h bot = refl
flift-lift c d h (imp p q) = cong₂ imp (flift-lift c d h p) (flift-lift c d h q)
flift-lift c d h (all p) = cong all (flift-lift (suc c) (suc d) (s≤s h) p)

-- lift after subst, c ≤ j: on indices, substIdx (suc j) (liftVar c n) is substIdx j n with misses lifted.
substIdx-liftVar' : (c j n : ℕ) → c ≤ j → substIdx (suc j) (liftVar c n) ≡ mapRes (liftVar c) (substIdx j n)
substIdx-liftVar' zero j n _ with substIdx j n
... | hit = refl
... | miss m = refl
substIdx-liftVar' (suc c) (suc j) zero _ = refl
substIdx-liftVar' (suc c) (suc j) (suc n) (s≤s h) rewrite substIdx-liftVar' c j n h with substIdx j n
... | hit = refl
... | miss m = refl

tlift-subst : (c j : ℕ) → c ≤ j → (t s : Tm) → tlift c (tsubst j t s) ≡ tsubst (suc j) (tlift c t) (tlift c s)
flift-subst : (c j : ℕ) → c ≤ j → (t : Tm) (φ : Fml) → flift c (fsubst j t φ) ≡ fsubst (suc j) (tlift c t) (flift c φ)
tlift-subst c j h t (var n) rewrite substIdx-liftVar' c j n h with substIdx j n
... | hit = refl
... | miss m = refl
tlift-subst c j h t (setOf φ) =
  cong setOf (trans (flift-subst (suc c) (suc j) (s≤s h) (tlift 0 t) φ) (cong (λ x → fsubst (suc (suc j)) x (flift (suc c) φ)) (tlift-lift c 0 z≤n t)))
flift-subst c j h t (mem a b) = cong₂ mem (tlift-subst c j h t a) (tlift-subst c j h t b)
flift-subst c j h t bot = refl
flift-subst c j h t (imp p q) = cong₂ imp (flift-subst c j h t p) (flift-subst c j h t q)
flift-subst c j h t (all p) =
  cong all (trans (flift-subst (suc c) (suc j) (s≤s h) (tlift 0 t) p) (cong (λ x → fsubst (suc (suc j)) x (flift (suc c) p)) (tlift-lift c 0 z≤n t)))

-- subst after subst, k ≤ a. The variable case by Lean's case split.
var-subst-subst : (a k : ℕ) → k ≤ a → (u v : Tm) (n : ℕ) →
  tsubst a u (tsubst k v (var n)) ≡ tsubst k (tsubst a u v) (tsubst (suc a) (tlift k u) (var n))
var-subst-subst a k h u v n with tri n k
... | eq refl = trans (cong (λ r → tsubst a u (substRes v r)) (substIdx-eq n))
                  (sym (trans (cong (λ r → tsubst n (tsubst a u v) (substRes (tlift n u) r)) (substIdx-lt {suc a} {n} (s≤s h)))
                              (cong (substRes (tsubst a u v)) (substIdx-eq n))))
... | lt hnk = trans (trans (cong (λ r → tsubst a u (substRes v r)) (substIdx-lt hnk)) (cong (substRes u) (substIdx-lt (<-≤-trans hnk h))))
                 (sym (trans (cong (λ r → tsubst k (tsubst a u v) (substRes (tlift k u) r)) (substIdx-lt {suc a} {n} (<→≤ (s≤s (<-≤-trans hnk h)))))
                             (cong (substRes (tsubst a u v)) (substIdx-lt hnk))))
var-subst-subst a k h u v (suc m) | gt hkn with tri m a
... | eq refl = trans (trans (cong (λ r → tsubst m u (substRes v r)) (substIdx-gt {k} {m} (unsuc hkn))) (cong (substRes u) (substIdx-eq m)))
                  (sym (trans (cong (λ r → tsubst k (tsubst m u v) (substRes (tlift k u) r)) (substIdx-eq (suc m))) (tsubst-lift k (tsubst m u v) u)))
... | lt hma = trans (trans (cong (λ r → tsubst a u (substRes v r)) (substIdx-gt {k} {m} (unsuc hkn))) (cong (substRes u) (substIdx-lt hma)))
                 (sym (trans (cong (λ r → tsubst k (tsubst a u v) (substRes (tlift k u) r)) (substIdx-lt {suc a} {suc m} (s≤s hma)))
                             (cong (substRes (tsubst a u v)) (substIdx-gt {k} {m} (unsuc hkn)))))
var-subst-subst a k h u v (suc (suc p)) | gt hkn | gt ham =
  trans (trans (cong (λ r → tsubst a u (substRes v r)) (substIdx-gt {k} {suc p} (unsuc hkn))) (cong (substRes u) (substIdx-gt {a} {p} (unsuc ham))))
    (sym (trans (cong (λ r → tsubst k (tsubst a u v) (substRes (tlift k u) r)) (substIdx-gt {suc a} {suc p} (s≤s (unsuc ham))))
                (cong (substRes (tsubst a u v)) (substIdx-gt {k} {p} (≤-trans h (unsuc ham))))))

tsubst-subst : (a k : ℕ) → k ≤ a → (u v w : Tm) → tsubst a u (tsubst k v w) ≡ tsubst k (tsubst a u v) (tsubst (suc a) (tlift k u) w)
fsubst-subst : (a k : ℕ) → k ≤ a → (u v : Tm) (φ : Fml) → fsubst a u (fsubst k v φ) ≡ fsubst k (tsubst a u v) (fsubst (suc a) (tlift k u) φ)
tsubst-subst a k h u v (var n) = var-subst-subst a k h u v n
tsubst-subst a k h u v (setOf φ) = cong setOf (binder a k h u v φ)
  where
  binder : (a k : ℕ) → k ≤ a → (u v : Tm) (φ : Fml) →
    fsubst (suc a) (tlift 0 u) (fsubst (suc k) (tlift 0 v) φ) ≡ fsubst (suc k) (tlift 0 (tsubst a u v)) (fsubst (suc (suc a)) (tlift 0 (tlift k u)) φ)
  binder a k h u v φ =
    trans (fsubst-subst (suc a) (suc k) (s≤s h) (tlift 0 u) (tlift 0 v) φ)
      (cong₂ (λ x y → fsubst (suc k) x (fsubst (suc (suc a)) y φ))
        (sym (tlift-subst 0 a z≤n u v)) (tlift-lift k 0 z≤n u))
fsubst-subst a k h u v (mem x y) = cong₂ mem (tsubst-subst a k h u v x) (tsubst-subst a k h u v y)
fsubst-subst a k h u v bot = refl
fsubst-subst a k h u v (imp p q) = cong₂ imp (fsubst-subst a k h u v p) (fsubst-subst a k h u v q)
fsubst-subst a k h u v (all p) =
  cong all (trans (fsubst-subst (suc a) (suc k) (s≤s h) (tlift 0 u) (tlift 0 v) p)
    (cong₂ (λ x y → fsubst (suc k) x (fsubst (suc (suc a)) y p)) (sym (tlift-subst 0 a z≤n u v)) (tlift-lift k 0 z≤n u)))

-- lift after subst, j ≤ c (the other side).
var-lift-subst' : (j c : ℕ) → j ≤ c → (t : Tm) (n : ℕ) → tlift c (tsubst j t (var n)) ≡ tsubst j (tlift c t) (tlift (suc c) (var n))
var-lift-subst' j c h t n with tri n j
... | eq refl = trans (cong (λ r → tlift c (substRes t r)) (substIdx-eq n))
                  (sym (trans (cong (λ x → substRes (tlift c t) (substIdx n x)) (liftVar-lt {suc c} {n} (s≤s h))) (cong (substRes (tlift c t)) (substIdx-eq n))))
... | lt hnj = trans (trans (cong (λ r → tlift c (substRes t r)) (substIdx-lt hnj)) (cong var (liftVar-lt {c} {n} (<-≤-trans hnj h))))
                 (sym (trans (cong (λ x → substRes (tlift c t) (substIdx j x)) (liftVar-lt {suc c} {n} (<→≤ (s≤s (<-≤-trans hnj h)))))
                             (cong (substRes (tlift c t)) (substIdx-lt hnj))))
var-lift-subst' j c h t (suc m) | gt hjn with tri m c
... | lt hmc = trans (trans (cong (λ r → tlift c (substRes t r)) (substIdx-gt {j} {m} (unsuc hjn))) (cong var (liftVar-lt hmc)))
                 (sym (trans (cong (λ x → substRes (tlift c t) (substIdx j (suc x))) (liftVar-lt hmc)) (cong (substRes (tlift c t)) (substIdx-gt {j} {m} (unsuc hjn)))))
... | eq refl = trans (trans (cong (λ r → tlift m (substRes t r)) (substIdx-gt {j} {m} (unsuc hjn))) (cong var (liftVar-ge {m} {m} ≤-refl)))
                  (sym (trans (cong (λ x → substRes (tlift m t) (substIdx j (suc x))) (liftVar-ge {m} {m} ≤-refl))
                              (cong (substRes (tlift m t)) (substIdx-gt {j} {suc m} (≤-trans (unsuc hjn) ≤-suc)))))
... | gt hcm = trans (trans (cong (λ r → tlift c (substRes t r)) (substIdx-gt {j} {m} (unsuc hjn))) (cong var (liftVar-ge {c} {m} (<→≤ hcm))))
                 (sym (trans (cong (λ x → substRes (tlift c t) (substIdx j (suc x))) (liftVar-ge {c} {m} (<→≤ hcm)))
                             (cong (substRes (tlift c t)) (substIdx-gt {j} {suc m} (≤-trans (unsuc hjn) ≤-suc)))))

tlift-subst' : (j c : ℕ) → j ≤ c → (t s : Tm) → tlift c (tsubst j t s) ≡ tsubst j (tlift c t) (tlift (suc c) s)
flift-subst' : (j c : ℕ) → j ≤ c → (t : Tm) (φ : Fml) → flift c (fsubst j t φ) ≡ fsubst j (tlift c t) (flift (suc c) φ)
tlift-subst' j c h t (var n) = var-lift-subst' j c h t n
tlift-subst' j c h t (setOf φ) =
  cong setOf (trans (flift-subst' (suc j) (suc c) (s≤s h) (tlift 0 t) φ) (cong (λ x → fsubst (suc j) x (flift (suc (suc c)) φ)) (tlift-lift c 0 z≤n t)))
flift-subst' j c h t (mem a b) = cong₂ mem (tlift-subst' j c h t a) (tlift-subst' j c h t b)
flift-subst' j c h t bot = refl
flift-subst' j c h t (imp p q) = cong₂ imp (flift-subst' j c h t p) (flift-subst' j c h t q)
flift-subst' j c h t (all p) =
  cong all (trans (flift-subst' (suc j) (suc c) (s≤s h) (tlift 0 t) p) (cong (λ x → fsubst (suc j) x (flift (suc (suc c)) p)) (tlift-lift c 0 z≤n t)))

------------------------------------------------------------------------
-- π: a ∈ {y : ψ} ↦ ψ(a)

piTm : Tm → Tm
piFml : Fml → Fml
piTm (var n) = var n
piTm (setOf ψ) = setOf (piFml ψ)
piFml (mem a (setOf ψ)) = fsubst 0 (piTm a) (piFml ψ)
piFml (mem a (var m)) = mem (piTm a) (var m)
piFml bot = bot
piFml (imp p q) = imp (piFml p) (piFml q)
piFml (all p) = all (piFml p)

piTm-lift : (c : ℕ) (u : Tm) → piTm (tlift c u) ≡ tlift c (piTm u)
piFml-lift : (c : ℕ) (φ : Fml) → piFml (flift c φ) ≡ flift c (piFml φ)
piTm-lift c (var n) = refl
piTm-lift c (setOf ψ) = cong setOf (piFml-lift (suc c) ψ)
piFml-lift c (mem a (setOf ψ)) =
  trans (cong₂ (fsubst 0) (piTm-lift c a) (piFml-lift (suc c) ψ)) (sym (flift-subst' 0 c z≤n (piTm a) (piFml ψ)))
piFml-lift c (mem a (var m)) = cong (λ x → mem x (var (liftVar c m))) (piTm-lift c a)
piFml-lift c bot = refl
piFml-lift c (imp p q) = cong₂ imp (piFml-lift c p) (piFml-lift c q)
piFml-lift c (all p) = cong all (piFml-lift (suc c) p)

liftz : (i : ℕ) → tlift 0 (var i) ≡ var (suc i)
liftz i = refl

piTm-subst : (j i : ℕ) (u : Tm) → piTm (tsubst j (var i) u) ≡ tsubst j (var i) (piTm u)
piFml-subst : (j i : ℕ) (φ : Fml) → piFml (fsubst j (var i) φ) ≡ fsubst j (var i) (piFml φ)
piTm-subst j i (var n) with substIdx j n
... | hit = refl
... | miss m = refl
piTm-subst j i (setOf ψ) = cong setOf (piFml-subst (suc j) (suc i) ψ)
piFml-subst j i (mem a (setOf ψ)) =
  trans (cong₂ (fsubst 0) (piTm-subst j i a) (piFml-subst (suc j) (suc i) ψ)) (sym (fsubst-subst j 0 z≤n (var i) (piTm a) (piFml ψ)))
piFml-subst j i (mem a (var m)) with substIdx j m
... | hit = cong (λ x → mem x (var i)) (piTm-subst j i a)
... | miss m' = cong (λ x → mem x (var m')) (piTm-subst j i a)
piFml-subst j i bot = refl
piFml-subst j i (imp p q) = cong₂ imp (piFml-subst j i p) (piFml-subst j i q)
piFml-subst j i (all p) = cong all (piFml-subst (suc j) (suc i) p)

-- The operational fragment: no set abstracts.
IsOp : Tm → Set
IsOp (var _) = ⊤
IsOp (setOf _) = ⊥

IsL0 : Fml → Set
IsL0 (mem a b) = IsOp a × IsOp b
IsL0 bot = ⊤
IsL0 (imp p q) = IsL0 p × IsL0 q
IsL0 (all p) = IsL0 p

piTm-id : {u : Tm} → IsOp u → piTm u ≡ u
piTm-id {var n} _ = refl
piTm-id {setOf _} ()

piFml-id : {φ : Fml} → IsL0 φ → piFml φ ≡ φ
piFml-id {mem a (var m)} (ha , _) = cong (λ x → mem x (var m)) (piTm-id ha)
piFml-id {mem a (setOf _)} (_ , ())
piFml-id {bot} _ = refl
piFml-id {imp p q} (hp , hq) = cong₂ imp (piFml-id hp) (piFml-id hq)
piFml-id {all p} h = cong all (piFml-id h)

-- Classical FOL provability (∀-elim at variables).
data Provable (T : Fml → Set) : Fml → Set where
  ax : {φ : Fml} → T φ → Provable T φ
  k : {φ ψ : Fml} → Provable T (imp φ (imp ψ φ))
  s : {φ ψ χ : Fml} → Provable T (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  peirce : {φ ψ : Fml} → Provable T (imp (imp (imp φ ψ) φ) φ)
  mp : {φ ψ : Fml} → Provable T (imp φ ψ) → Provable T φ → Provable T ψ
  allElim : {φ : Fml} (i : ℕ) → Provable T (all φ) → Provable T (fsubst 0 (var i) φ)
  allDistrib : {φ ψ : Fml} → Provable T (imp (all (imp φ ψ)) (imp (all φ) (all ψ)))
  gen : {φ : Fml} → Provable T φ → Provable T (all φ)

substP : {X : Set} (P : X → Set) {x y : X} → x ≡ y → P x → P y
substP P refl p = p

-- THE π-TRANSLATION LEMMA (comprehension).
piFml-provable : (T₁ T₀ : Fml → Set) → ((α : Fml) → T₁ α → Provable T₀ (piFml α)) → {ψ : Fml} → Provable T₁ ψ → Provable T₀ (piFml ψ)
piFml-provable T₁ T₀ hax (ax h) = hax _ h
piFml-provable T₁ T₀ hax k = k
piFml-provable T₁ T₀ hax s = s
piFml-provable T₁ T₀ hax peirce = peirce
piFml-provable T₁ T₀ hax (mp h₁ h₂) = mp (piFml-provable T₁ T₀ hax h₁) (piFml-provable T₁ T₀ hax h₂)
piFml-provable T₁ T₀ hax (allElim {φ} i h) = substP (Provable T₀) (sym (piFml-subst 0 i φ)) (allElim i (piFml-provable T₁ T₀ hax h))
piFml-provable T₁ T₀ hax allDistrib = allDistrib
piFml-provable T₁ T₀ hax (gen h) = gen (piFml-provable T₁ T₀ hax h)

-- CONSERVATIVITY (Theorem III.1, comprehension storey): an operational formula provable with comprehension is
-- provable without it.
conservativity : (T₁ T₀ : Fml → Set) → ((α : Fml) → T₁ α → Provable T₀ (piFml α)) → (φ : Fml) → IsL0 φ → Provable T₁ φ → Provable T₀ φ
conservativity T₁ T₀ hax φ hL0 h = substP (Provable T₀) (piFml-id hL0) (piFml-provable T₁ T₀ hax h)

imp-self : (T : Fml → Set) (φ : Fml) → Provable T (imp φ φ)
imp-self T φ = mp (mp (s {ψ = imp φ φ} {χ = φ}) k) (k {ψ = φ})

-- A concrete comprehension axiom: var₀ ∈ {y : var₁ ∈ y} → (var₁ ∈ y)[var₀].
psi : Fml
psi = mem (var 1) (var 0)

compAx : Fml
compAx = imp (mem (var 0) (setOf psi)) (fsubst 0 (var 0) psi)

T1c T0c : Fml → Set
T1c φ = φ ≡ compAx
T0c _ = ⊥

-- π(compAx) is pure logic: imp X X (definitionally here).
T1c-haxioms : (α : Fml) → T1c α → Provable T0c (piFml α)
T1c-haxioms .compAx refl = imp-self T0c _

conservativity-comprehension-concrete : (φ : Fml) → IsL0 φ → Provable T1c φ → Provable T0c φ
conservativity-comprehension-concrete φ hL0 h = conservativity T1c T0c T1c-haxioms φ hL0 h
