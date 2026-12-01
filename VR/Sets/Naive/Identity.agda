{-# OPTIONS --guardedness #-}
-- VR.Sets.Naive.Identity — Stage N9: identity by extension, a ≐ b := ∀z (z∈a ↔ z∈b). An EARNED identity is
-- substitutive in every closed formula (earned-eq-subst, a META theorem; Gilmore's object-language sentence is not
-- claimed). D ≐ D: quarantined lazily, EARNED IF STABLE, greedy value xnor(Z,Z) = F. E ≐ D: OPEN — the identity
-- verdict keeps the mark the two-valued carrier forgot. Twin of ../VR/VRCycle/VR/SetsNaive/Identity.lean.
module VR.Sets.Naive.Identity where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
import ZTL.Values as ZV
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Bridge using (E; D; E-no-member; D-no-member)
open import VR.Sets.Naive.Ext
open import VR.Sets.Naive.Strength using (D-no-value; D-closed)
open import VR.Sets.Naive.Judge

------------------------------------------------------------------------
-- Closedness under substitution

ble-succ-of-ne : (n d : ℕ) → ble n d ≡ true → ¬ (n ≡ d) → ble (suc n) d ≡ true
ble-succ-of-ne zero zero _ h = ⊥-elim (h refl)
ble-succ-of-ne zero (suc d) _ _ = refl
ble-succ-of-ne (suc n) zero () _
ble-succ-of-ne (suc n) (suc d) h hne = ble-succ-of-ne n d h (λ e → hne (cong suc e))

ble-trans : (a b c : ℕ) → ble a b ≡ true → ble b c ≡ true → ble a c ≡ true
ble-trans zero _ c _ _ = refl
ble-trans (suc a) zero _ () _
ble-trans (suc a) (suc b) zero _ ()
ble-trans (suc a) (suc b) (suc c) h1 h2 = ble-trans a b c h1 h2

band-intro : {x y : Bool} → x ≡ true → y ≡ true → (x && y) ≡ true
band-intro refl refl = refl

tclosed-mono : (t : Tm) (d e : ℕ) → tclosedAt d t ≡ true → ble d e ≡ true → tclosedAt e t ≡ true
fclosed-mono : (φ : Fm) (d e : ℕ) → fclosedAt d φ ≡ true → ble d e ≡ true → fclosedAt e φ ≡ true
tclosed-mono (var n) d e h hde = ble-trans (suc n) d e h hde
tclosed-mono (abs φ) d e h hde = fclosed-mono φ (suc d) (suc e) h hde
fclosed-mono top _ _ _ _ = refl
fclosed-mono (mem a b) d e h hde = band-intro (tclosed-mono a d e (band-l h) hde) (tclosed-mono b d e (band-r {tclosedAt d a} h) hde)
fclosed-mono (neg φ) d e h hde = fclosed-mono φ d e h hde
fclosed-mono (and φ ψ) d e h hde = band-intro (fclosed-mono φ d e (band-l h) hde) (fclosed-mono ψ d e (band-r {fclosedAt d φ} h) hde)
fclosed-mono (all φ) d e h hde = fclosed-mono φ (suc d) (suc e) h hde

Cl-mono : (c : Tm) → Cl c → (d : ℕ) → tclosedAt d c ≡ true
Cl-mono c h d = tclosed-mono c 0 d h (ble-zero d)

-- Substituting a closed term for the top index closes one level.
tclosed-subst : {c : Tm} → Cl c → (t : Tm) (d : ℕ) → tclosedAt (suc d) t ≡ true → tclosedAt d (tsubst d c t) ≡ true
fclosed-subst : {c : Tm} → Cl c → (φ : Fm) (d : ℕ) → fclosedAt (suc d) φ ≡ true → fclosedAt d (fsubst d c φ) ≡ true
tclosed-subst {c} hc (var n) d h with n ≟ℕ d
... | yes _ = Cl-mono c hc d
... | no e = ble-succ-of-ne n d h e
tclosed-subst hc (abs φ) d h = fclosed-subst hc φ (suc d) h
fclosed-subst hc top _ _ = refl
fclosed-subst hc (mem a b) d h = band-intro (tclosed-subst hc a d (band-l h)) (tclosed-subst hc b d (band-r {tclosedAt (suc d) a} h))
fclosed-subst hc (neg φ) d h = fclosed-subst hc φ d h
fclosed-subst hc (and φ ψ) d h = band-intro (fclosed-subst hc φ d (band-l h)) (fclosed-subst hc ψ d (band-r {fclosedAt (suc d) φ} h))
fclosed-subst hc (all φ) d h = fclosed-subst hc φ (suc d) h

-- The congruence closure preserves closedness (when the ρ-pairs are closed).
TC-closed : {ρ : Tm → Tm → Set} → ((s s' : Tm) → ρ s s' → Cl s') → {t t' : Tm} (d : ℕ) → TC ρ t t' → tclosedAt d t ≡ true → tclosedAt d t' ≡ true
FC-closed : {ρ : Tm → Tm → Set} → ((s s' : Tm) → ρ s s' → Cl s') → {φ φ' : Fm} (d : ℕ) → FC ρ φ φ' → fclosedAt d φ ≡ true → fclosedAt d φ' ≡ true
TC-closed hρ d (base {s' = s'} h) _ = Cl-mono s' (hρ _ _ h) d
TC-closed hρ _ (var _) h = h
TC-closed hρ d (abs h) hc = FC-closed hρ (suc d) h hc
FC-closed hρ _ top h = h
FC-closed hρ d (mem {a} ha hb) h = band-intro (TC-closed hρ d ha (band-l h)) (TC-closed hρ d hb (band-r {tclosedAt d a} h))
FC-closed hρ d (neg h) hc = FC-closed hρ d h hc
FC-closed hρ d (and {φ} h1 h2) hc = band-intro (FC-closed hρ d h1 (band-l hc)) (FC-closed hρ d h2 (band-r {fclosedAt d φ} hc))
FC-closed hρ d (all h) hc = FC-closed hρ (suc d) h hc

------------------------------------------------------------------------
-- Identity by extension

fiff : Fm → Fm → Fm
fiff φ ψ = and (imp φ ψ) (imp ψ φ)

-- a ≐ b := ∀z (z∈a ↔ z∈b)
Eqv : Tm → Tm → Fm
Eqv a b = all (fiff (mem x0 a) (mem x0 b))

Eqv-inst : {a b : Tm} → Cl a → Cl b → (c : Tm) → inst (fiff (mem x0 a) (mem x0 b)) c ≡ fiff (mem c a) (mem c b)
Eqv-inst ha hb c = cong₂ (λ y z → fiff (mem c y) (mem c z)) (Cl-subst ha 0 c) (Cl-subst hb 0 c)

-- An earned biconditional transports both verdicts.
iff-transport : {p q : Fm} → Val true (fiff p q) → (Val true p → Val true q) × (Val false p → Val false q)
iff-transport {p} {q} (andT (negT h1) (negT h2)) = f h1 , g h2
  where
  f : Val false (and p (neg q)) → Val true p → Val true q
  f (andFl h1') hp = ⊥-elim (consistent hp h1')
  f (andFr (negF hq)) _ = hq
  g : Val false (and q (neg p)) → Val false p → Val false q
  g (andFl h2') _ = h2'
  g (andFr (negF h2')) hp = ⊥-elim (consistent h2' hp)

-- AN EARNED IDENTITY CARRIES EVERY GROUNDED MEMBERSHIP VERDICT.
eq-coext : {a b : Tm} → Cl a → Cl b → Val true (Eqv a b) → (c : Tm) → Cl c → (v : Bool) → Val v (mem c a) → Val v (mem c b)
eq-coext ha hb (allT f) c hc true hv = fst (iff-transport (subst (Val true) (Eqv-inst ha hb c) (f c hc))) hv
eq-coext ha hb (allT f) c hc false hv = snd (iff-transport (subst (Val true) (Eqv-inst ha hb c) (f c hc))) hv

module _ {a b : Tm} (ha : Cl a) (hb : Cl b) (hab : Val true (Eqv a b)) where
  ρab : Tm → Tm → Set
  ρab s s' = (s ≡ a) × (s' ≡ b)

  hρab : Inert ρab
  hρab .a .b (refl , refl) k c = Cl-subst ha k c , Cl-subst hb k c

  hρc : (s s' : Tm) → ρab s s' → Cl s'
  hρc s .b (_ , refl) = hb

  -- AN EARNED IDENTITY IS SUBSTITUTIVE in every closed formula.
  eq-cong : {v : Bool} {φ : Fm} → Val v φ → fclosedAt 0 φ ≡ true → {ψ : Fm} → FC ρab φ ψ → Val v ψ
  eq-cong top _ top = top
  eq-cong (memT {x} {φ} h) hcl (mem {a' = x'} hxx (base (e1 , refl))) =
    eq-coext ha hb hab x' (TC-closed hρc 0 hxx (band-l hcl)) true
      (subst (λ y → Val true (mem x' y)) e1 (memT (eq-cong h (fclosed-subst (band-l hcl) φ 0 (band-r {tclosedAt 0 x} hcl)) (FC-subst hρab hxx 0 (FC-refl ρab φ)))))
  eq-cong (memT {x} {φ} h) hcl (mem hxx (abs hφ')) =
    memT (eq-cong h (fclosed-subst (band-l hcl) φ 0 (band-r {tclosedAt 0 x} hcl)) (FC-subst hρab hxx 0 hφ'))
  eq-cong (memF {x} {φ} h) hcl (mem {a' = x'} hxx (base (e1 , refl))) =
    eq-coext ha hb hab x' (TC-closed hρc 0 hxx (band-l hcl)) false
      (subst (λ y → Val false (mem x' y)) e1 (memF (eq-cong h (fclosed-subst (band-l hcl) φ 0 (band-r {tclosedAt 0 x} hcl)) (FC-subst hρab hxx 0 (FC-refl ρab φ)))))
  eq-cong (memF {x} {φ} h) hcl (mem hxx (abs hφ')) =
    memF (eq-cong h (fclosed-subst (band-l hcl) φ 0 (band-r {tclosedAt 0 x} hcl)) (FC-subst hρab hxx 0 hφ'))
  eq-cong (negT h) hcl (neg h') = negT (eq-cong h hcl h')
  eq-cong (negF h) hcl (neg h') = negF (eq-cong h hcl h')
  eq-cong (andT {φ} h1 h2) hcl (and k1 k2) = andT (eq-cong h1 (band-l hcl) k1) (eq-cong h2 (band-r {fclosedAt 0 φ} hcl) k2)
  eq-cong (andFl h) hcl (and k1 _) = andFl (eq-cong h (band-l hcl) k1)
  eq-cong (andFr {φ} h) hcl (and _ k2) = andFr (eq-cong h (band-r {fclosedAt 0 φ} hcl) k2)
  eq-cong (allT {φ} f) hcl (all h') = allT (λ c hc → eq-cong (f c hc) (fclosed-subst hc φ 0 hcl) (FC-subst hρab (TC-refl ρab c) 0 h'))
  eq-cong (allF {φ} c hc h) hcl (all h') = allF c hc (eq-cong h (fclosed-subst hc φ 0 hcl) (FC-subst hρab (TC-refl ρab c) 0 h'))

  -- SUBSTITUTION THROUGH AN EARNED IDENTITY: in any context closed but for its hole, a → b carries every verdict.
  earned-eq-subst : (χ : Fm) → fclosedAt 1 χ ≡ true → (v : Bool) → Val v (inst χ a) → Val v (inst χ b)
  earned-eq-subst χ hχ v h = eq-cong h (fclosed-subst ha χ 0 hχ) (FC-subst hρab (base (refl , refl)) 0 (FC-refl ρab χ))

------------------------------------------------------------------------
-- The registers on identity

E'-closed : Cl E'
E'-closed = refl

E-closed : Cl E
E-closed = refl

-- E ≐ E' — EARNED.
E-eq-E' : Val true (Eqv E E')
E-eq-E' = allT (λ c _ → andT (negT (andFl (memF (negF top)))) (negT (andFl (memF (negF (memT top))))))

-- D ≐ D — quarantined in the lazy register …
D-eq-D-quarantine : (v : Bool) → ¬ Val v (Eqv D D)
D-eq-D-quarantine true (allT f) with f E refl
... | andT (negT (andFl h1)) _ = D-no-value E false h1
... | andT (negT (andFr (negF h1))) _ = D-no-value E true h1
D-eq-D-quarantine false (allF c _ (andFl (negF (andT h _)))) = D-no-value c true h
D-eq-D-quarantine false (allF c _ (andFr (negF (andT h _)))) = D-no-value c true h

-- … EARNED IF STABLE …
D-eq-D-stable : StableT (Eqv D D)
D-eq-D-stable M = allT (λ c _ → andT (rd-self-imp M c D) (rd-self-imp M c D))

-- … and the greedy kernel value of an identity cell over two marks is F: "not earned".
greedy-identity-values : (ZV.zxnor ZV.Z ZV.Z ≡ ZV.F) × (ZV.zxnor ZV.F ZV.Z ≡ ZV.F) × (ZV.zxnor ZV.T ZV.T ≡ ZV.T) × (ZV.zxnor ZV.F ZV.F ≡ ZV.T)
greedy-identity-values = refl , refl , refl , refl

-- E ≐ D — not earned.
E-eq-D-not-earned : ¬ Val true (Eqv E D)
E-eq-D-not-earned (allT f) with f E refl
... | andT _ (negT (andFl h2)) = D-no-value E false h2
... | andT _ (negT (andFr (negF (memT (negT ()))))) 

-- Given excluded middle, a completion reading the dirty cell E∈D as TRUE.
EinD : LEM → Completion
EinD lem = record { o = λ a b → Val true (mem a b) ⊎ ((a ≡ E) × (b ≡ D)) ; dec = λ _ _ → lem _ ; agreeT = inl ; agreeF = aF }
  where
  aF : {a b : Tm} → Val false (mem a b) → ¬ (Val true (mem a b) ⊎ ((a ≡ E) × (b ≡ D)))
  aF h (inl h') = consistent h h'
  aF h (inr (refl , refl)) = D-no-value E false h

-- E ≐ D IS OPEN: one completion reads it true, another false.
E-eq-D-open : (lem : LEM) → Rd (o (lfpC lem)) true (Eqv E D) × Rd (o (EinD lem)) false (Eqv E D)
E-eq-D-open lem =
  allT (λ c _ → andT (negT (andFl (memF (E-no-member c)))) (negT (andFl (memF (D-no-member c))))) ,
  allF E refl (andFr (negF (andT (memT (inr (refl , refl))) (negT (memF (agreeF (EinD lem) (memF (negF top))))))))
