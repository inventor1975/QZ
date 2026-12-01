-- Q.QZ2 — the strict (strong Kleene) reading is sound in every lattice with an order-reversing negation and x ≤ ¬¬x.
-- Twin of ../ZTL/lean/QZ2.lean (Logik2, 2026-11-28). K's connectives by clauses (Lean: if-chains); same tables.
module Q.QZ2 where

open import Prelude.Base

record NLat (α : Set) : Set₁ where
  field
    le : α → α → Set
    meet join : α → α → α
    neg : α → α
    le-trans : {a b c : α} → le a b → le b c → le a c
    meet-le-l : (a b : α) → le (meet a b) a
    meet-le-r : (a b : α) → le (meet a b) b
    le-meet : {s a b : α} → le s a → le s b → le s (meet a b)
    le-join-l : (a b : α) → le a (join a b)
    le-join-r : (a b : α) → le b (join a b)
    join-le : {a b c : α} → le a c → le b c → le (join a b) c
    anti : {a b : α} → le a b → le (neg b) (neg a)
    le-nn : (a : α) → le a (neg (neg a))

data K : Set where
  kT kF kU : K

kneg : K → K
kneg kT = kF
kneg kF = kT
kneg kU = kU

kand kor : K → K → K
kand kF _ = kF
kand kT kF = kF
kand kU kF = kF
kand kT kT = kT
kand kT kU = kU
kand kU kT = kU
kand kU kU = kU
kor kT _ = kT
kor kF kT = kT
kor kU kT = kT
kor kF kF = kF
kor kF kU = kU
kor kU kF = kU
kor kU kU = kU

kneg-T : (p : K) → kneg p ≡ kT → p ≡ kF
kneg-T kF _ = refl
kneg-T kT ()
kneg-T kU ()

kneg-F : (p : K) → kneg p ≡ kF → p ≡ kT
kneg-F kT _ = refl
kneg-F kF ()
kneg-F kU ()

kand-T : (p q : K) → kand p q ≡ kT → (p ≡ kT) × (q ≡ kT)
kand-T kT kT _ = refl , refl
kand-T kF _ ()
kand-T kT kF ()
kand-T kU kF ()
kand-T kT kU ()
kand-T kU kT ()
kand-T kU kU ()

kand-F : (p q : K) → kand p q ≡ kF → (p ≡ kF) ⊎ (q ≡ kF)
kand-F kF _ _ = inl refl
kand-F kT kF _ = inr refl
kand-F kU kF _ = inr refl
kand-F kT kT ()
kand-F kT kU ()
kand-F kU kT ()
kand-F kU kU ()

kor-T : (p q : K) → kor p q ≡ kT → (p ≡ kT) ⊎ (q ≡ kT)
kor-T kT _ _ = inl refl
kor-T kF kT _ = inr refl
kor-T kU kT _ = inr refl
kor-T kF kF ()
kor-T kF kU ()
kor-T kU kF ()
kor-T kU kU ()

kor-F : (p q : K) → kor p q ≡ kF → (p ≡ kF) × (q ≡ kF)
kor-F kF kF _ = refl , refl
kor-F kT _ ()
kor-F kF kT ()
kor-F kU kT ()
kor-F kF kU ()
kor-F kU kF ()
kor-F kU kU ()

data Fm : Set where
  atom : ℕ → Fm
  fnot : Fm → Fm
  fand for : Fm → Fm → Fm

ke : (ℕ → K) → Fm → K
ke k (atom n) = k n
ke k (fnot f) = kneg (ke k f)
ke k (fand f g) = kand (ke k f) (ke k g)
ke k (for f g) = kor (ke k f) (ke k g)

module _ {α : Set} (L : NLat α) where
  open NLat L

  qe : (ℕ → α) → Fm → α
  qe v (atom n) = v n
  qe v (fnot f) = neg (qe v f)
  qe v (fand f g) = meet (qe v f) (qe v g)
  qe v (for f g) = join (qe v f) (qe v g)

  Agrees : α → K → α → Set
  Agrees s m x = ((m ≡ kT) → le s x) × ((m ≡ kF) → le s (neg x))

  neg-join : {s x y : α} → le s (neg x) → le s (neg y) → le s (neg (join x y))
  neg-join {s} {x} {y} hx hy = le-trans (le-meet hx hy) (le-trans (le-nn _) (anti (join-le ux uy)))
    where
    ux : le x (neg (meet (neg x) (neg y)))
    ux = le-trans (le-nn x) (anti (meet-le-l (neg x) (neg y)))
    uy : le y (neg (meet (neg x) (neg y)))
    uy = le-trans (le-nn y) (anti (meet-le-r (neg x) (neg y)))

  strict-sound : (s : α) (v : ℕ → α) (k : ℕ → K) → ((n : ℕ) → Agrees s (k n) (v n)) → (f : Fm) → Agrees s (ke k f) (qe v f)
  strict-sound s v k h (atom n) = h n
  strict-sound s v k h (fnot f) =
    (λ e → snd ih (kneg-T (ke k f) e)) , (λ e → le-trans (fst ih (kneg-F (ke k f) e)) (le-nn _))
    where ih = strict-sound s v k h f
  strict-sound s v k h (fand f g) = tT , tF
    where
    ihf = strict-sound s v k h f
    ihg = strict-sound s v k h g
    tT : kand (ke k f) (ke k g) ≡ kT → le s (meet (qe v f) (qe v g))
    tT e = le-meet (fst ihf (fst (kand-T _ _ e))) (fst ihg (snd (kand-T _ _ e)))
    tF : kand (ke k f) (ke k g) ≡ kF → le s (neg (meet (qe v f) (qe v g)))
    tF e with kand-F (ke k f) (ke k g) e
    ... | inl h1 = le-trans (snd ihf h1) (anti (meet-le-l (qe v f) (qe v g)))
    ... | inr h2 = le-trans (snd ihg h2) (anti (meet-le-r (qe v f) (qe v g)))
  strict-sound s v k h (for f g) = tT , tF
    where
    ihf = strict-sound s v k h f
    ihg = strict-sound s v k h g
    tT : kor (ke k f) (ke k g) ≡ kT → le s (join (qe v f) (qe v g))
    tT e with kor-T (ke k f) (ke k g) e
    ... | inl h1 = le-trans (fst ihf h1) (le-join-l (qe v f) (qe v g))
    ... | inr h2 = le-trans (fst ihg h2) (le-join-r (qe v f) (qe v g))
    tF : kor (ke k f) (ke k g) ≡ kF → le s (neg (join (qe v f) (qe v g)))
    tF e = neg-join (snd ihf (fst (kor-F _ _ e))) (snd ihg (snd (kor-F _ _ e)))
