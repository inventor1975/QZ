-- VR.Sets.Naive.Intensional — Stage N18: identity INSIDE the naive language, after Hinnion (RML 42, 2007): earned by the
-- SAME CONSTRUCTION, refuted by a WITNESSED difference, Z otherwise. The atom runs no ∀ over the universe, so the
-- dirty probe D never enters it: X ≡ X EARNED for every closed X, 1 ∈ 2 EARNED (N10's wall gone, without the
-- carrier); Russell still Z; Hinnion's τ* ∈ τ* grounded neither way. Price: coextensive sets written differently are
-- not identified. Twin of ../VR/VRCycle/VR/SetsNaive/Intensional.lean (namespace Intensional).
-- Constructors prefixed i (ivar iabs itop imem iidt ineg iand iall). Agda's absurd patterns replace the Lean
-- "φ ≠ …" lemmas and the propext-free projections (negArg/andL/isTop) are kept only where injectivity needs them.
module VR.Sets.Naive.Intensional where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax using (ble; blt; blt-ble-absurd; band-l; band-r; ble-zero)

data ITm : Set
data IFm : Set
data ITm where
  ivar : ℕ → ITm
  iabs : IFm → ITm
data IFm where
  itop : IFm
  imem : ITm → ITm → IFm
  iidt : ITm → ITm → IFm
  ineg : IFm → IFm
  iand : IFm → IFm → IFm
  iall : IFm → IFm

itsubst : ℕ → ITm → ITm → ITm
ifsubst : ℕ → ITm → IFm → IFm
itsubst k c (ivar n) with n ≟ℕ k
... | yes _ = c
... | no _ = ivar n
itsubst k c (iabs φ) = iabs (ifsubst (suc k) c φ)
ifsubst k c itop = itop
ifsubst k c (imem a b) = imem (itsubst k c a) (itsubst k c b)
ifsubst k c (iidt a b) = iidt (itsubst k c a) (itsubst k c b)
ifsubst k c (ineg φ) = ineg (ifsubst k c φ)
ifsubst k c (iand φ ψ) = iand (ifsubst k c φ) (ifsubst k c ψ)
ifsubst k c (iall φ) = iall (ifsubst (suc k) c φ)

iinst : IFm → ITm → IFm
iinst φ c = ifsubst 0 c φ

itclosedAt : ℕ → ITm → Bool
ifclosedAt : ℕ → IFm → Bool
itclosedAt d (ivar n) = blt n d
itclosedAt d (iabs φ) = ifclosedAt (suc d) φ
ifclosedAt d itop = true
ifclosedAt d (imem a b) = itclosedAt d a && itclosedAt d b
ifclosedAt d (iidt a b) = itclosedAt d a && itclosedAt d b
ifclosedAt d (ineg φ) = ifclosedAt d φ
ifclosedAt d (iand φ ψ) = ifclosedAt d φ && ifclosedAt d ψ
ifclosedAt d (iall φ) = ifclosedAt (suc d) φ

ICl : ITm → Set
ICl t = itclosedAt 0 t ≡ true

itsubst-closed : (c t : ITm) (d k : ℕ) → itclosedAt d t ≡ true → ble d k ≡ true → itsubst k c t ≡ t
ifsubst-closed : (c : ITm) (φ : IFm) (d k : ℕ) → ifclosedAt d φ ≡ true → ble d k ≡ true → ifsubst k c φ ≡ φ
itsubst-closed c (ivar n) d k h hk with n ≟ℕ k
... | yes refl = ⊥-elim (blt-ble-absurd n d h hk)
... | no _ = refl
itsubst-closed c (iabs φ) d k h hk = cong iabs (ifsubst-closed c φ (suc d) (suc k) h hk)
ifsubst-closed c itop d k h hk = refl
ifsubst-closed c (imem a b) d k h hk = cong₂ imem (itsubst-closed c a d k (band-l h) hk) (itsubst-closed c b d k (band-r {itclosedAt d a} h) hk)
ifsubst-closed c (iidt a b) d k h hk = cong₂ iidt (itsubst-closed c a d k (band-l h) hk) (itsubst-closed c b d k (band-r {itclosedAt d a} h) hk)
ifsubst-closed c (ineg φ) d k h hk = cong ineg (ifsubst-closed c φ d k h hk)
ifsubst-closed c (iand φ ψ) d k h hk = cong₂ iand (ifsubst-closed c φ d k (band-l h) hk) (ifsubst-closed c ψ d k (band-r {ifclosedAt d φ} h) hk)
ifsubst-closed c (iall φ) d k h hk = cong iall (ifsubst-closed c φ (suc d) (suc k) h hk)

ICl-subst : {t : ITm} → ICl t → (k : ℕ) (c : ITm) → itsubst k c t ≡ t
ICl-subst {t} h k c = itsubst-closed c t 0 k h (ble-zero k)

-- The grounded register with the identity atom: EARNED by the same construction, REFUTED by a separating witness.
data IVal : Bool → IFm → Set where
  top : IVal true itop
  memT : {a : ITm} {φ : IFm} → IVal true (iinst φ a) → IVal true (imem a (iabs φ))
  memF : {a : ITm} {φ : IFm} → IVal false (iinst φ a) → IVal false (imem a (iabs φ))
  idT : {a : ITm} → ICl a → IVal true (iidt a a)
  idFl : {a b : ITm} (c : ITm) → ICl c → ¬ (a ≡ b) → IVal true (imem c a) → IVal false (imem c b) → IVal false (iidt a b)
  idFr : {a b : ITm} (c : ITm) → ICl c → ¬ (a ≡ b) → IVal false (imem c a) → IVal true (imem c b) → IVal false (iidt a b)
  negT : {φ : IFm} → IVal false φ → IVal true (ineg φ)
  negF : {φ : IFm} → IVal true φ → IVal false (ineg φ)
  andT : {φ ψ : IFm} → IVal true φ → IVal true ψ → IVal true (iand φ ψ)
  andFl : {φ ψ : IFm} → IVal false φ → IVal false (iand φ ψ)
  andFr : {φ ψ : IFm} → IVal false ψ → IVal false (iand φ ψ)
  allT : {φ : IFm} → ((c : ITm) → ICl c → IVal true (iinst φ c)) → IVal true (iall φ)
  allF : {φ : IFm} (c : ITm) → ICl c → IVal false (iinst φ c) → IVal false (iall φ)

-- Consistency survives the identity atom.
iconsistent : {b : Bool} {φ : IFm} → IVal b φ → IVal (not b) φ → ⊥
iconsistent top ()
iconsistent (memT h) (memF h') = iconsistent h h'
iconsistent (memF h) (memT h') = iconsistent h h'
iconsistent (idT _) (idFl _ _ hne _ _) = hne refl
iconsistent (idT _) (idFr _ _ hne _ _) = hne refl
iconsistent (idFl _ _ hne _ _) (idT _) = hne refl
iconsistent (idFr _ _ hne _ _) (idT _) = hne refl
iconsistent (negT h) (negF h') = iconsistent h h'
iconsistent (negF h) (negT h') = iconsistent h h'
iconsistent (andT h1 h2) (andFl h') = iconsistent h1 h'
iconsistent (andT h1 h2) (andFr h') = iconsistent h2 h'
iconsistent (andFl h) (andT h' _) = iconsistent h h'
iconsistent (andFr h) (andT _ h') = iconsistent h h'
iconsistent (allT f) (allF c hc h') = iconsistent (f c hc) h'
iconsistent (allF c hc h) (allT f) = iconsistent h (f c hc)

icomprehension : (b : Bool) (a : ITm) (φ : IFm) → IVal b (imem a (iabs φ)) ↔ IVal b (iinst φ a)
icomprehension true a φ = mk↔ (λ { (memT h) → h }) memT
icomprehension false a φ = mk↔ (λ { (memF h) → h }) memF

-- SELF-IDENTITY IS EARNED FOR EVERY CLOSED TERM (N10 had it quarantined for every nontrivial set).
self-identity : {X : ITm} → ICl X → IVal true (iidt X X)
self-identity hX = idT hX

------------------------------------------------------------------------
-- The von Neumann numerals, intensionally

ior : IFm → IFm → IFm
ior φ ψ = ineg (iand (ineg φ) (ineg ψ))

izero ione itwo : ITm
izero = iabs (ineg itop)
ione = iabs (iidt (ivar 0) izero)
itwo = iabs (ior (iidt (ivar 0) izero) (iidt (ivar 0) ione))

izero-closed : ICl izero
izero-closed = refl
ione-closed : ICl ione
ione-closed = refl
itwo-closed : ICl itwo
itwo-closed = refl

not-in-zero : (c : ITm) → IVal false (imem c izero)
not-in-zero c = memF (negF top)

zero-in-one : IVal true (imem izero ione)
zero-in-one = memT (idT izero-closed)

-- 1 ≢ 0: the witness 0.
one-ne-zero : IVal false (iidt ione izero)
one-ne-zero = idFl izero izero-closed (λ ()) zero-in-one (not-in-zero izero)

one-not-in-one : IVal false (imem ione ione)
one-not-in-one = memF one-ne-zero

zero-in-two : IVal true (imem izero itwo)
zero-in-two = memT (negT (andFl (negF (idT izero-closed))))

-- 1 ∈ 2 IS EARNED — the von Neumann 2 has both its members (N10: vn-two-breaks).
one-in-two : IVal true (imem ione itwo)
one-in-two = memT (negT (andFr (negF (idT ione-closed))))

two-ne-zero : IVal false (iidt itwo izero)
two-ne-zero = idFl izero izero-closed (λ ()) zero-in-two (not-in-zero izero)

two-ne-one : IVal false (iidt itwo ione)
two-ne-one = idFl ione ione-closed (λ ()) one-in-two one-not-in-one

two-not-in-two : IVal false (imem itwo itwo)
two-not-in-two = memF (negF (andT (negT two-ne-zero) (negT two-ne-one)))

------------------------------------------------------------------------
-- Russell is untouched

IR : ITm
IR = iabs (ineg (imem (ivar 0) (ivar 0)))

IR-inst : iinst (ineg (imem (ivar 0) (ivar 0))) IR ≡ ineg (imem IR IR)
IR-inst = refl

russell-still-quarantined : (b : Bool) → ¬ IVal b (imem IR IR)
russell-still-quarantined true (memT (negT h)) = russell-still-quarantined false h
russell-still-quarantined false (memF (negF h)) = russell-still-quarantined true h

------------------------------------------------------------------------
-- The price, stated

izero' : ITm
izero' = iabs (ineg (iand itop itop))

no-member-zero : (c : ITm) → ¬ IVal true (imem c izero)
no-member-zero c (memT (negT ()))

no-member-zero' : (c : ITm) → ¬ IVal true (imem c izero')
no-member-zero' c (memT (negT (andFl ())))
no-member-zero' c (memT (negT (andFr ())))

-- THE INTENSIONAL COST: two coextensive (empty) sets written differently are NOT identified — the atom stays Z.
intensional-cost : (¬ IVal true (iidt izero izero')) × (¬ IVal false (iidt izero izero'))
intensional-cost = (λ ()) , (λ { (idFl c _ _ h1 _) → no-member-zero c h1 ; (idFr c _ _ _ h2) → no-member-zero' c h2 })

------------------------------------------------------------------------
-- Hinnion's construction: the identity atom over a dirty set is Z, and τ* ∈ τ* with it

iphi : ITm
iphi = iabs (imem IR IR)   -- Hinnion's "double empty" set (every cell dirty)

iphi-closed : ICl iphi
iphi-closed = refl

itau imeet : ITm → ITm
itau t = iabs (imem t (ivar 0))
imeet t = iabs (iand (imem t (ivar 0)) (imem (ivar 0) iphi))

itau-inst : {t : ITm} → ICl t → (c : ITm) → iinst (imem t (ivar 0)) c ≡ imem t c
itau-inst ht c = cong (λ y → imem y c) (ICl-subst ht 0 c)

imeet-inst : {t : ITm} → ICl t → (c : ITm) → iinst (iand (imem t (ivar 0)) (imem (ivar 0) iphi)) c ≡ iand (imem t c) (imem c iphi)
imeet-inst ht c = cong (λ y → iand (imem y c) (imem c iphi)) (ICl-subst ht 0 c)

no-member-phi : (c : ITm) (b : Bool) → ¬ IVal b (imem c iphi)
no-member-phi c true (memT h) = russell-still-quarantined true h
no-member-phi c false (memF h) = russell-still-quarantined false h

-- τ(t) ∩ φ ≡ τ(t) IS Z for every closed t.
meet-tau-quarantine : {t : ITm} → ICl t → (¬ IVal true (iidt (imeet t) (itau t))) × (¬ IVal false (iidt (imeet t) (itau t)))
meet-tau-quarantine {t} ht = (λ ()) , g
  where
  g : ¬ IVal false (iidt (imeet t) (itau t))
  g (idFl c _ _ (memT h1) _) with subst (IVal true) (imeet-inst {t} ht c) h1
  ... | andT _ h1' = no-member-phi c true h1'
  g (idFr c _ _ (memF h1) (memT h2)) with subst (IVal false) (imeet-inst {t} ht c) h1
  ... | andFl h = iconsistent (subst (IVal true) (itau-inst {t} ht c) h2) h
  ... | andFr h = no-member-phi c false h

-- τ* = {t : τ(t) ∩ φ ≡ τ(t)}.
itaustar : ITm
itaustar = iabs (iidt (iabs (iand (imem (ivar 1) (ivar 0)) (imem (ivar 0) iphi))) (iabs (imem (ivar 1) (ivar 0))))

itaustar-closed : ICl itaustar
itaustar-closed = refl

itaustar-inst : (t : ITm) → iinst (iidt (iabs (iand (imem (ivar 1) (ivar 0)) (imem (ivar 0) iphi))) (iabs (imem (ivar 1) (ivar 0)))) t ≡ iidt (imeet t) (itau t)
itaustar-inst t = refl

-- HINNION'S τ* ∈ τ*, READ HERE, IS GROUNDED NEITHER WAY: the identity atom over φ is Z; no contradiction follows.
taustar-quarantine : (b : Bool) → ¬ IVal b (imem itaustar itaustar)
taustar-quarantine true h = fst (meet-tau-quarantine itaustar-closed) (to (icomprehension true itaustar _) h)
taustar-quarantine false h = snd (meet-tau-quarantine itaustar-closed) (to (icomprehension false itaustar _) h)

------------------------------------------------------------------------
-- Every von Neumann numeral, intensionally

ible-refl : (k : ℕ) → ble k k ≡ true
ible-refl zero = refl
ible-refl (suc k) = ible-refl k

iblt-zero-false : (k : ℕ) → ¬ (blt k 0 ≡ true)
iblt-zero-false k ()

iblt-irrefl : (m : ℕ) → blt m m ≡ false
iblt-irrefl zero = refl
iblt-irrefl (suc m) = iblt-irrefl m

ible-cases : (k n : ℕ) → ble k n ≡ true → (ble (suc k) n ≡ true) ⊎ (k ≡ n)
ible-cases zero zero _ = inr refl
ible-cases zero (suc _) _ = inl refl
ible-cases (suc k) zero ()
ible-cases (suc k) (suc n) h with ible-cases k n h
... | inl h' = inl h'
... | inr e = inr (cong suc e)

iblt-succ-cases : (k n : ℕ) → blt k (suc n) ≡ true → (blt k n ≡ true) ⊎ (k ≡ n)
iblt-succ-cases k n h = ible-cases k n h

ible-false-succ : (k n : ℕ) → ble k n ≡ false → ble (suc k) n ≡ false
ible-false-succ zero n ()
ible-false-succ (suc k) zero _ = refl
ible-false-succ (suc k) (suc n) h = ible-false-succ k n h

iflip : (a b : ℕ) → ble a b ≡ false → ble (suc b) a ≡ true
iflip zero _ ()
iflip (suc a) zero _ = refl
iflip (suc a) (suc b) h = iflip a b h

ible-succ-of-ne : (n d : ℕ) → ble n d ≡ true → ¬ (n ≡ d) → ble (suc n) d ≡ true
ible-succ-of-ne zero zero _ hne = ⊥-elim (hne refl)
ible-succ-of-ne zero (suc _) _ _ = refl
ible-succ-of-ne (suc n) zero () _
ible-succ-of-ne (suc n) (suc d) h hne = ible-succ-of-ne n d h (λ e → hne (cong suc e))

-- The body of n: x ≡ 0 ∨ … ∨ x ≡ n−1 (the empty disjunction is ¬⊤).
ibody : ℕ → IFm
ibody zero = ineg itop
ibody (suc n) = ior (ibody n) (iidt (ivar 0) (iabs (ibody n)))

ivn : ℕ → ITm
ivn n = iabs (ibody n)

ibody-closed : (n d : ℕ) → ifclosedAt (suc d) (ibody n) ≡ true
ibody-closed zero _ = refl
ibody-closed (suc n) d rewrite ibody-closed n d | ibody-closed n (suc d) = refl

ivn-closed : (n : ℕ) → ICl (ivn n)
ivn-closed n = ibody-closed n 0

ibody-inst : (m : ℕ) (c : ITm) → iinst (ibody (suc m)) c ≡ ior (iinst (ibody m) c) (iidt c (ivn m))
ibody-inst m c = cong (λ y → ior (iinst (ibody m) c) (iidt c y)) (ICl-subst (ivn-closed m) 0 c)

-- Distinct numerals are distinct constructions.
ibodyOf : ITm → IFm
ibodyOf (iabs φ) = φ
ibodyOf (ivar _) = itop

negArg andL : IFm → IFm
negArg (ineg φ) = φ
negArg itop = itop
negArg (imem _ _) = itop
negArg (iidt _ _) = itop
negArg (iand _ _) = itop
negArg (iall _) = itop
andL (iand φ _) = φ
andL itop = itop
andL (imem _ _) = itop
andL (iidt _ _) = itop
andL (ineg _) = itop
andL (iall _) = itop

ibody-inj : (k m : ℕ) → ibody k ≡ ibody m → k ≡ m
ibody-inj zero zero _ = refl
ibody-inj zero (suc m) ()
ibody-inj (suc k) zero ()
ibody-inj (suc k) (suc m) h = cong suc (ibody-inj k m (cong (λ φ → negArg (andL (negArg φ))) h))

ivn-inj : {k m : ℕ} → ivn k ≡ ivn m → k ≡ m
ivn-inj {k} {m} h = ibody-inj k m (cong ibodyOf h)

or-left : {φ ψ : IFm} → IVal true φ → IVal true (ior φ ψ)
or-left h = negT (andFl (negF h))

or-right : {φ ψ : IFm} → IVal true ψ → IVal true (ior φ ψ)
or-right h = negT (andFr (negF h))

or-false : {φ ψ : IFm} → IVal false φ → IVal false ψ → IVal false (ior φ ψ)
or-false h1 h2 = negF (andT (negT h1) (negT h2))

-- k ∈ m IS EARNED WHENEVER k < m — every numeral, not only 2.
ivn-mem : (m k : ℕ) → blt k m ≡ true → IVal true (imem (ivn k) (ivn m))
ivn-mem zero k ()
ivn-mem (suc m) k h = memT (subst (IVal true) (sym (ibody-inst m (ivn k))) (g (iblt-succ-cases k m h)))
  where
  g : (blt k m ≡ true) ⊎ (k ≡ m) → IVal true (ior (iinst (ibody m) (ivn k)) (iidt (ivn k) (ivn m)))
  g (inl hl) with ivn-mem m k hl
  ... | memT hb = or-left hb
  g (inr refl) = or-right (idT (ivn-closed m))

-- k ∈ m IS REFUTED WHENEVER k ≥ m — by witnesses, all the way down.
ivn-not-mem : (m k : ℕ) → blt k m ≡ false → IVal false (imem (ivn k) (ivn m))
ivn-not-mem zero _ _ = memF (negF top)
ivn-not-mem (suc m) k h = memF (subst (IVal false) (sym (ibody-inst m (ivn k))) (or-false left right))
  where
  hkm : blt k m ≡ false
  hkm = ible-false-succ k m h
  hmk : blt m k ≡ true
  hmk = iflip k m h
  hne : ¬ (ivn k ≡ ivn m)
  hne e = true≢false (trans (sym (subst (λ j → blt m j ≡ true) (ivn-inj e) hmk)) (iblt-irrefl m))
  left : IVal false (iinst (ibody m) (ivn k))
  left with ivn-not-mem m k hkm
  ... | memF hb = hb
  right : IVal false (iidt (ivn k) (ivn m))
  right = idFl (ivn m) (ivn-closed m) hne (ivn-mem k m hmk) (ivn-not-mem m m (iblt-irrefl m))

-- Every membership between numerals is DECIDED.
ivn-mem-decided : (k m : ℕ) → IVal true (imem (ivn k) (ivn m)) ⊎ IVal false (imem (ivn k) (ivn m))
ivn-mem-decided k m with blt k m in eq
... | true = inl (ivn-mem m k eq)
... | false = inr (ivn-not-mem m k eq)

-- Identity between numerals: earned for the same numeral …
ivn-idt-self : (n : ℕ) → IVal true (iidt (ivn n) (ivn n))
ivn-idt-self n = idT (ivn-closed n)

-- … and REFUTED, by a witness, for different ones.
ivn-idt-ne : {k m : ℕ} → ¬ (k ≡ m) → IVal false (iidt (ivn k) (ivn m))
ivn-idt-ne {k} {m} hne with blt m k in eq
... | true = idFl (ivn m) (ivn-closed m) (λ e → hne (ivn-inj e)) (ivn-mem k m eq) (ivn-not-mem m m (iblt-irrefl m))
... | false = idFr (ivn k) (ivn-closed k) (λ e → hne (ivn-inj e)) (ivn-not-mem k k (iblt-irrefl k)) (ivn-mem m k (ible-succ-of-ne k m (iflip (suc m) k eq) hne))
