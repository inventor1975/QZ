-- VR.Sets.Naive.IntensionalStrong — Stage N18b: Hinnion's coarser rule, tried as a ladder. STEP 1, strong equivalence
-- in PURE LOGIC: consistent, compositional, transports membership, removes N18's price ({x:¬⊤} ≡ {x:¬(⊤∧⊤)}), τ* still
-- Z. STEP 2, equivalence by the MODEL's memberships: NOT monotone — no least fixed point; it stops there.
-- Twin of ../VR/VRCycle/VR/SetsNaive/IntensionalStrong.lean.
--
-- THE AGDA FINDING (impredicativity, load-bearing, and ELIMINATED). Lean's StrEq quantifies over ALL Prop-valuations of
-- the atoms, and transport2 instantiates it with IVal2 — the very register whose definition uses StrEq: an
-- impredicative self-application. Predicatively that regresses (StrEq over level-ℓ valuations lives at ℓ+1, IVal2 with
-- it, and transport needs valuations at IVal2's level). Here StrEq quantifies over SMALL valuations (IFm → Set) only,
-- and strEq-lift proves that this already gives equivalence under valuations of EVERY level: Sk-formulas are positive
-- in the atoms and finitely supported (support / mono below), so a big valuation is reached from a finite small one.
-- So the definition is predicative and the theorem the same. IVal2 lives in Set₁.
module VR.Sets.Naive.IntensionalStrong where

open import Prelude.Base hiding (all)
open import Prelude.Level using (⊤ℓ; ttℓ; ⊥ℓ; Σℓ; _×ℓ_; _⊎ℓ_; _↔ℓ_; mk↔ℓ; ↔ℓ-trans; ↔ℓ-sym; _,_; inl; inr) renaming (to to toℓ; from to fromℓ; fst to fstℓ; snd to sndℓ)
open import Prelude.List using (_++_; _∈_; here; there)
open import VR.Continuum.ListCore using (mem-++-to; mem-++-from)
open import VR.Sets.Naive.Intensional

substℓ : {a b : Level} {A : Set a} (P : A → Set b) {x y : A} → x ≡ y → P x → P y
substℓ P refl p = p

------------------------------------------------------------------------
-- Strong-Kleene status of a formula under a valuation of its atoms

bsel : {ℓ : Level} → Bool → Set ℓ → Set ℓ → Set ℓ
bsel true p _ = p
bsel false _ q = q

Sk : {ℓ : Level} (vt vf : IFm → Set ℓ) → Bool → IFm → Set ℓ
Sk vt vf b (imem a c) = bsel b (vt (imem a c)) (vf (imem a c))
Sk vt vf b (iidt a c) = bsel b (vt (iidt a c)) (vf (iidt a c))
Sk vt vf b (iall φ) = bsel b (vt (iall φ)) (vf (iall φ))
Sk vt vf b (ineg φ) = Sk vt vf (not b) φ
Sk vt vf true itop = ⊤ℓ
Sk vt vf false itop = ⊥ℓ
Sk vt vf true (iand φ ψ) = Sk vt vf true φ ×ℓ Sk vt vf true ψ
Sk vt vf false (iand φ ψ) = Sk vt vf false φ ⊎ℓ Sk vt vf false ψ

-- STRONG equivalence in pure logic: the same status under every SMALL valuation of the atoms.
StrEq : IFm → IFm → Set₁
StrEq φ ψ = (vt vf : IFm → Set) (b : Bool) → Sk vt vf b φ ↔ Sk vt vf b ψ

-- Sk is monotone in the valuation (positivity).
mono : {a c : Level} {vt vf : IFm → Set a} {wt wf : IFm → Set c} → ((χ : IFm) → vt χ → wt χ) → ((χ : IFm) → vf χ → wf χ) →
  (b : Bool) (φ : IFm) → Sk vt vf b φ → Sk wt wf b φ
mono st sf b (ineg φ) h = mono st sf (not b) φ h
mono st sf true itop _ = ttℓ
mono st sf false itop ()
mono st sf true (imem a c) h = st _ h
mono st sf false (imem a c) h = sf _ h
mono st sf true (iidt a c) h = st _ h
mono st sf false (iidt a c) h = sf _ h
mono st sf true (iall φ) h = st _ h
mono st sf false (iall φ) h = sf _ h
mono st sf true (iand φ ψ) (h1 , h2) = mono st sf true φ h1 , mono st sf true ψ h2
mono st sf false (iand φ ψ) (inl h) = inl (mono st sf false φ h)
mono st sf false (iand φ ψ) (inr h) = inr (mono st sf false ψ h)

-- The valuation given by two finite lists of atoms.
inL : List IFm → IFm → Set
inL L χ = χ ∈ L

Support : {ℓ : Level} (vt vf : IFm → Set ℓ) → Bool → IFm → Set ℓ
Support vt vf b φ = Σℓ (List IFm × List IFm) (λ A → Sk (inL (fst A)) (inL (snd A)) b φ ×ℓ ((χ : IFm) → χ ∈ fst A → vt χ) ×ℓ ((χ : IFm) → χ ∈ snd A → vf χ))

atomT : {ℓ : Level} {vt vf : IFm → Set ℓ} (χ : IFm) → vt χ → Σℓ (List IFm × List IFm) (λ A → (χ ∈ fst A) ×ℓ ((x : IFm) → x ∈ fst A → vt x) ×ℓ ((x : IFm) → x ∈ snd A → vf x))
atomT χ h = (χ ∷ [] , []) , here , (λ { _ here → h ; _ (there ()) }) , (λ _ ())

atomF : {ℓ : Level} {vt vf : IFm → Set ℓ} (χ : IFm) → vf χ → Σℓ (List IFm × List IFm) (λ A → (χ ∈ snd A) ×ℓ ((x : IFm) → x ∈ fst A → vt x) ×ℓ ((x : IFm) → x ∈ snd A → vf x))
atomF χ h = ([] , χ ∷ []) , here , (λ _ ()) , (λ { _ here → h ; _ (there ()) })

-- FINITE SUPPORT: a status under any valuation is already a status under a finite one below it.
support : {ℓ : Level} {vt vf : IFm → Set ℓ} (b : Bool) (φ : IFm) → Sk vt vf b φ → Support vt vf b φ
support b (ineg φ) h = support (not b) φ h
support true itop _ = ([] , []) , ttℓ , (λ _ ()) , (λ _ ())
support false itop ()
support true (imem a c) h with atomT (imem a c) h
... | A , hA , st , sf = A , hA , st , sf
support false (imem a c) h with atomF (imem a c) h
... | A , hA , st , sf = A , hA , st , sf
support true (iidt a c) h with atomT (iidt a c) h
... | A , hA , st , sf = A , hA , st , sf
support false (iidt a c) h with atomF (iidt a c) h
... | A , hA , st , sf = A , hA , st , sf
support true (iall φ) h with atomT (iall φ) h
... | A , hA , st , sf = A , hA , st , sf
support false (iall φ) h with atomF (iall φ) h
... | A , hA , st , sf = A , hA , st , sf
support true (iand φ ψ) (h1 , h2) with support true φ h1 | support true ψ h2
... | (T1 , F1) , k1 , st1 , sf1 | (T2 , F2) , k2 , st2 , sf2 =
  (T1 ++ T2 , F1 ++ F2) ,
  (mono (λ χ hχ → mem-++-from T1 T2 (inl hχ)) (λ χ hχ → mem-++-from F1 F2 (inl hχ)) true φ k1 ,
   mono (λ χ hχ → mem-++-from T1 T2 (inr hχ)) (λ χ hχ → mem-++-from F1 F2 (inr hχ)) true ψ k2) ,
  (λ χ hχ → cases (mem-++-to T1 T2 hχ) (st1 χ) (st2 χ)) , (λ χ hχ → cases (mem-++-to F1 F2 hχ) (sf1 χ) (sf2 χ))
  where
  cases : {a : Level} {P Q : Set} {R : Set a} → P ⊎ Q → (P → R) → (Q → R) → R
  cases (inl p) f g = f p
  cases (inr q) f g = g q
support false (iand φ ψ) (inl h) with support false φ h
... | A , k , st , sf = A , inl k , st , sf
support false (iand φ ψ) (inr h) with support false ψ h
... | A , k , st , sf = A , inr k , st , sf

-- SMALL STRONG EQUIVALENCE IS STRONG EQUIVALENCE AT EVERY LEVEL (the impredicative quantifier is eliminable).
strEq-lift : {φ ψ : IFm} → StrEq φ ψ → {ℓ : Level} (vt vf : IFm → Set ℓ) (b : Bool) → Sk vt vf b φ ↔ℓ Sk vt vf b ψ
strEq-lift {φ} {ψ} hs vt vf b = mk↔ℓ (go φ ψ (λ A → to (hs (inL (fst A)) (inL (snd A)) b))) (go ψ φ (λ A → from (hs (inL (fst A)) (inL (snd A)) b)))
  where
  go : (φ ψ : IFm) → ((A : List IFm × List IFm) → Sk (inL (fst A)) (inL (snd A)) b φ → Sk (inL (fst A)) (inL (snd A)) b ψ) → Sk vt vf b φ → Sk vt vf b ψ
  go φ ψ e h with support b φ h
  ... | A , k , st , sf = mono st sf b ψ (e A k)

-- Two closed abstracts with strongly equivalent definitions.
StrEqT : ITm → ITm → Set₁
StrEqT (iabs φ) (iabs ψ) = (c : ITm) → ICl c → StrEq (iinst φ c) (iinst ψ c)
StrEqT (iabs _) (ivar _) = Lift₁ ⊥
StrEqT (ivar _) (iabs _) = Lift₁ ⊥
StrEqT (ivar _) (ivar _) = Lift₁ ⊥

strEq-refl : (φ : IFm) → StrEq φ φ
strEq-refl φ _ _ _ = mk↔ (λ h → h) (λ h → h)

strEqT-refl-abs : (φ : IFm) → StrEqT (iabs φ) (iabs φ)
strEqT-refl-abs φ c _ = strEq-refl (iinst φ c)

-- The grounded register with STEP-1 identity (in Set₁: StrEq quantifies over small valuations).
data IVal2 : Bool → IFm → Set₁ where
  top : IVal2 true itop
  memT : {a : ITm} {φ : IFm} → IVal2 true (iinst φ a) → IVal2 true (imem a (iabs φ))
  memF : {a : ITm} {φ : IFm} → IVal2 false (iinst φ a) → IVal2 false (imem a (iabs φ))
  idS : {a b : ITm} → StrEqT a b → IVal2 true (iidt a b)
  idFl : {a b : ITm} (c : ITm) → ICl c → (StrEqT a b → ⊥) → IVal2 true (imem c a) → IVal2 false (imem c b) → IVal2 false (iidt a b)
  idFr : {a b : ITm} (c : ITm) → ICl c → (StrEqT a b → ⊥) → IVal2 false (imem c a) → IVal2 true (imem c b) → IVal2 false (iidt a b)
  negT : {φ : IFm} → IVal2 false φ → IVal2 true (ineg φ)
  negF : {φ : IFm} → IVal2 true φ → IVal2 false (ineg φ)
  andT : {φ ψ : IFm} → IVal2 true φ → IVal2 true ψ → IVal2 true (iand φ ψ)
  andFl : {φ ψ : IFm} → IVal2 false φ → IVal2 false (iand φ ψ)
  andFr : {φ ψ : IFm} → IVal2 false ψ → IVal2 false (iand φ ψ)
  allT : {φ : IFm} → ((c : ITm) → ICl c → IVal2 true (iinst φ c)) → IVal2 true (iall φ)
  allF : {φ : IFm} (c : ITm) → ICl c → IVal2 false (iinst φ c) → IVal2 false (iall φ)

iconsistent2 : {b : Bool} {φ : IFm} → IVal2 b φ → IVal2 (not b) φ → ⊥
iconsistent2 top ()
iconsistent2 (memT h) (memF h') = iconsistent2 h h'
iconsistent2 (memF h) (memT h') = iconsistent2 h h'
iconsistent2 (idS hs) (idFl _ _ hn _ _) = hn hs
iconsistent2 (idS hs) (idFr _ _ hn _ _) = hn hs
iconsistent2 (idFl _ _ hn _ _) (idS hs) = hn hs
iconsistent2 (idFr _ _ hn _ _) (idS hs) = hn hs
iconsistent2 (negT h) (negF h') = iconsistent2 h h'
iconsistent2 (negF h) (negT h') = iconsistent2 h h'
iconsistent2 (andT h1 h2) (andFl h') = iconsistent2 h1 h'
iconsistent2 (andT h1 h2) (andFr h') = iconsistent2 h2 h'
iconsistent2 (andFl h) (andT h' _) = iconsistent2 h h'
iconsistent2 (andFr h) (andT _ h') = iconsistent2 h h'
iconsistent2 (allT f) (allF c hc h') = iconsistent2 (f c hc) h'
iconsistent2 (allF c hc h) (allT f) = iconsistent2 h (f c hc)

icomprehension2 : (b : Bool) (a : ITm) (φ : IFm) → IVal2 b (imem a (iabs φ)) ↔ℓ IVal2 b (iinst φ a)
icomprehension2 true a φ = mk↔ℓ (λ { (memT h) → h }) memT
icomprehension2 false a φ = mk↔ℓ (λ { (memF h) → h }) memF

neg2 : (b : Bool) (φ : IFm) → IVal2 b (ineg φ) ↔ℓ IVal2 (not b) φ
neg2 true φ = mk↔ℓ (λ { (negT h) → h }) negT
neg2 false φ = mk↔ℓ (λ { (negF h) → h }) negF

-- THE REGISTER IS STRONG-KLEENE COMPOSITIONAL over the atoms.
comp2 : (φ : IFm) (b : Bool) → IVal2 b φ ↔ℓ Sk (IVal2 true) (IVal2 false) b φ
comp2 itop true = mk↔ℓ (λ _ → ttℓ) (λ _ → top)
comp2 itop false = mk↔ℓ (λ ()) (λ ())
comp2 (imem _ _) true = mk↔ℓ (λ h → h) (λ h → h)
comp2 (imem _ _) false = mk↔ℓ (λ h → h) (λ h → h)
comp2 (iidt _ _) true = mk↔ℓ (λ h → h) (λ h → h)
comp2 (iidt _ _) false = mk↔ℓ (λ h → h) (λ h → h)
comp2 (iall _) true = mk↔ℓ (λ h → h) (λ h → h)
comp2 (iall _) false = mk↔ℓ (λ h → h) (λ h → h)
comp2 (ineg φ) true = ↔ℓ-trans (neg2 true φ) (comp2 φ false)
comp2 (ineg φ) false = ↔ℓ-trans (neg2 false φ) (comp2 φ true)
comp2 (iand φ ψ) true = mk↔ℓ (λ { (andT h1 h2) → toℓ (comp2 φ true) h1 , toℓ (comp2 ψ true) h2 }) (λ { (h1 , h2) → andT (fromℓ (comp2 φ true) h1) (fromℓ (comp2 ψ true) h2) })
comp2 (iand φ ψ) false = mk↔ℓ (λ { (andFl h) → inl (toℓ (comp2 φ false) h) ; (andFr h) → inr (toℓ (comp2 ψ false) h) })
                               (λ { (inl h) → andFl (fromℓ (comp2 φ false) h) ; (inr h) → andFr (fromℓ (comp2 ψ false) h) })

-- EARNED STEP-1 IDENTITY TRANSPORTS MEMBERSHIP, both ways, every status (via strEq-lift at IVal2's level).
transport2 : {φ ψ : IFm} → StrEqT (iabs φ) (iabs ψ) → {c : ITm} → ICl c → (b : Bool) → IVal2 b (imem c (iabs φ)) ↔ℓ IVal2 b (imem c (iabs ψ))
transport2 {φ} {ψ} hs {c} hc b =
  ↔ℓ-trans (icomprehension2 b c φ) (↔ℓ-trans (comp2 (iinst φ c) b) (↔ℓ-trans (strEq-lift {iinst φ c} {iinst ψ c} (hs c hc) (IVal2 true) (IVal2 false) b)
    (↔ℓ-trans (↔ℓ-sym (comp2 (iinst ψ c) b)) (↔ℓ-sym (icomprehension2 b c ψ)))))

------------------------------------------------------------------------
-- What step 1 identifies that N18 could not

-- {x : ¬⊤} ≡ {x : ¬(⊤ ∧ ⊤)} — N18's intensional-cost removed.
zero-strong : IVal2 true (iidt izero izero')
zero-strong = idS (λ c _ → z)
  where
  z : (vt vf : IFm → Set) (b : Bool) → Sk vt vf b (ineg itop) ↔ Sk vt vf b (ineg (iand itop itop))
  z vt vf true = mk↔ (λ ()) (λ { (inl ()) ; (inr ()) })
  z vt vf false = mk↔ (λ _ → ttℓ , ttℓ) (λ _ → ttℓ)

-- {x : x∈a ∧ x∈b} ≡ {x : x∈b ∧ x∈a}.
and-comm-strong : (a b : ITm) → ICl a → ICl b →
  IVal2 true (iidt (iabs (iand (imem (ivar 0) a) (imem (ivar 0) b))) (iabs (iand (imem (ivar 0) b) (imem (ivar 0) a))))
and-comm-strong a b ha hb = idS acs
  where
  acs : (c : ITm) → ICl c → StrEq (iinst (iand (imem (ivar 0) a) (imem (ivar 0) b)) c) (iinst (iand (imem (ivar 0) b) (imem (ivar 0) a)) c)
  acs c _ vt vf true = mk↔ (λ { (x , y) → y , x }) (λ { (x , y) → y , x })
  acs c _ vt vf false =
    mk↔ (λ { (inl x) → inr x ; (inr x) → inl x }) (λ { (inl x) → inr x ; (inr x) → inl x })

-- {x : ¬¬φ} ≡ {x : φ}, for every body.
dneg-strong : (φ : IFm) → IVal2 true (iidt (iabs (ineg (ineg φ))) (iabs φ))
dneg-strong φ = idS (λ c _ vt vf → dn c vt vf)
  where
  dn : (c : ITm) (vt vf : IFm → Set) (b : Bool) → Sk vt vf b (iinst (ineg (ineg φ)) c) ↔ Sk vt vf b (iinst φ c)
  dn c vt vf true = mk↔ (λ h → h) (λ h → h)
  dn c vt vf false = mk↔ (λ h → h) (λ h → h)

------------------------------------------------------------------------
-- Russell and Hinnion's τ*, under step 1

russell2-quarantined : (b : Bool) → IVal2 b (imem IR IR) → ⊥
russell2-quarantined true (memT (negT h)) = russell2-quarantined false h
russell2-quarantined false (memF (negF h)) = russell2-quarantined true h

no-member-phi2 : (c : ITm) (b : Bool) → IVal2 b (imem c iphi) → ⊥
no-member-phi2 c true (memT h) = russell2-quarantined true h
no-member-phi2 c false (memF h) = russell2-quarantined false h

-- τ(t) ∩ φ and τ(t) are NOT strongly equivalent: value the atom t∈0 true and 0∈φ not.
meet-tau-not-strEq : {t : ITm} → ICl t → StrEqT (imeet t) (itau t) → ⊥
meet-tau-not-strEq {t} ht hs with substℓ (λ Y → Sk vt vf true (iand (imem t izero) (imem izero iphi)) ↔ Sk vt vf true Y) (itau-inst {t} ht izero)
                                 (substℓ (λ X → Sk vt vf true X ↔ Sk vt vf true (iinst (imem t (ivar 0)) izero)) (imeet-inst {t} ht izero) (hs izero izero-closed vt vf true))
  where
  vt vf : IFm → Set
  vt χ = χ ≡ imem t izero
  vf _ = ⊥
... | h with sndℓ (from h refl)
...   | ()

meet-tau-quarantine2 : {t : ITm} → ICl t → (IVal2 true (iidt (imeet t) (itau t)) → ⊥) ×ℓ (IVal2 false (iidt (imeet t) (itau t)) → ⊥)
meet-tau-quarantine2 {t} ht = (λ { (idS hs) → meet-tau-not-strEq {t} ht hs }) , g
  where
  g : IVal2 false (iidt (imeet t) (itau t)) → ⊥
  g (idFl c _ _ (memT h1) _) with substℓ (IVal2 true) (imeet-inst {t} ht c) h1
  ... | andT _ h1' = no-member-phi2 c true h1'
  g (idFr c _ _ (memF h1) (memT h2)) with substℓ (IVal2 false) (imeet-inst {t} ht c) h1
  ... | andFl h = iconsistent2 (substℓ (IVal2 true) (itau-inst {t} ht c) h2) h
  ... | andFr h = no-member-phi2 c false h

-- HINNION'S τ* ∈ τ*, UNDER STEP-1 IDENTITY, IS STILL GROUNDED NEITHER WAY.
taustar2-quarantine : (b : Bool) → IVal2 b (imem itaustar itaustar) → ⊥
taustar2-quarantine true h = fstℓ (meet-tau-quarantine2 itaustar-closed) (toℓ (icomprehension2 true itaustar _) h)
taustar2-quarantine false h = sndℓ (meet-tau-quarantine2 itaustar-closed) (toℓ (icomprehension2 false itaustar _) h)

------------------------------------------------------------------------
-- Step 2 — where it stops: identity that consults the model is not monotone

ModelId : (Bool → IFm → Set) → IFm → IFm → Set
ModelId P φ ψ = (c : ITm) → ICl c → (P true (iinst φ c) ↔ P true (iinst ψ c)) × (P false (iinst φ c) ↔ P false (iinst ψ c))

-- NOT MONOTONE: with nothing established V and ∅ agree everywhere; establishing ⊤ alone separates them.
model-identity-not-monotone :
  ((b : Bool) (φ : IFm) → ⊥ → (b ≡ true) × (φ ≡ itop)) ×
  ModelId (λ _ _ → ⊥) itop (ineg itop) ×
  ¬ ModelId (λ b φ → (b ≡ true) × (φ ≡ itop)) itop (ineg itop)
model-identity-not-monotone = (λ _ _ ()) , (λ _ _ → mk↔ (λ h → h) (λ h → h) , mk↔ (λ h → h) (λ h → h)) , noMono
  where
  noMono : ¬ ModelId (λ b φ → (b ≡ true) × (φ ≡ itop)) itop (ineg itop)
  noMono h with to (fst (h izero izero-closed)) (refl , refl)
  ... | _ , ()
