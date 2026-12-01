-- VR.Numbers.ZNone — check_none, executable by the kernel and sound. Twin of ../ZTL/lean/ZNone.lean (2026-11-27).
-- A system is a list of equations E_k = 0 and a list of conditions N_j (to be APART from 0, the constructive ≠). A
-- certificate is a tree: nz k (the interval reading of E_k excludes 0), nzA k (the affine reading does), exz j (N_j is
-- identically 0, so never apart), split i t δ lo hi (a cut WITH OVERLAP δ > 0 — ZField.split-cover, the constructive
-- price of a cut), chart u v a b ρ j … (a blow-up at the centre (a, b): the piece lies in the square of radius ρ, N_j
-- vanishes at the centre, and on each side X: u ↦ a + u, v ↦ b + u·v / Y: u ↦ a + u·v, v ↦ b + u every E_k(φ) = uᵐ·G_k
-- and N_j(φ) = u^q·H_j is an identity, with a sub-tree for (G, H) — ZField.chart-cover). chk is a Boolean the kernel
-- evaluates; chk-sound: an accepted certificate leaves NO point of the box, and no values of the expressions there
-- (division included), where every E_k is 0 and every N_j apart from 0 — in every constructive ordered field. The
-- proof ends in ⊥, where the case split is constructive (ZField.nn-case). "∀ e ∈ l" is All P l here. The untrusted
-- steps of the readings are parameters (ZIv … ZXEAff). --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZNone where

open import Prelude.Base
open import Prelude.Nat using (subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle; beq; ble; beq-sound; ble-sound; and-split)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZPoly using (PX; xvar; xcst; xadd; xsub; xmul; xpow; psubst; ident)
import VR.Numbers.ZPoly as ZP
open import VR.Numbers.ZIv using (Iv; Box)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (zeroD)
import VR.Numbers.ZAff as ZA
open import VR.Numbers.ZDivIv using (posX; negX)
import VR.Numbers.ZDivIv as ZD
open import VR.Numbers.ZExpIv using (nb-true)
import VR.Numbers.ZSinIv as ZS
open import VR.Numbers.ZKron using (identK; if-true; if-false; beq-self)
import VR.Numbers.ZKron as ZK
open import VR.Numbers.ZXE using (XE; ofPE; toPE)
import VR.Numbers.ZXE as ZX
import VR.Numbers.ZXEAff as ZXA

record Sys : Set where
  constructor sys
  field eqs neqs : List XE

data Cert : Set where
  nz nzA exz : ℕ → Cert
  split : ℕ → D → D → Cert → Cert → Cert
  chart : (u v : ℕ) (a b ρ : D) (j : ℕ) (gX : List PX) (mX : List ℕ) (hX : List PX) (qX : List ℕ) (tX : Cert)
          (gY : List PX) (mY : List ℕ) (hY : List PX) (qY : List ℕ) (tY : Cert) → Cert

-- an identity: by ONE integer evaluation (ZKron), the symbolic normal form (ZPoly.ident) when that does not settle it
identX : PX → PX → Bool
identX e₁ e₂ = identK e₁ e₂ || ident e₁ e₂

-- ── lists ──
nth : {X : Set} → List X → ℕ → Maybe X
nth [] _ = nothing
nth (e ∷ _) zero = just e
nth (_ ∷ l) (suc n) = nth l n

All : {X : Set} → (X → Set) → List X → Set
All P [] = ⊤
All P (a ∷ l) = P a × All P l

nth-all : {X : Set} {P : X → Set} (l : List X) (n : ℕ) {e : X} → All P l → nth l n ≡ just e → P e
nth-all [] n _ ()
nth-all {P = P} (a ∷ l) zero h refl = fst h
nth-all (a ∷ l) (suc n) h e = nth-all l n (snd h) e

consQ : PX → List PX → Maybe (List PX)
consQ q qs = just (q ∷ qs)
consM : Maybe PX → Maybe (List PX) → Maybe (List PX)
consM nothing _ = nothing
consM (just q) ml = ZS.bindM ml (consQ q)

-- all expressions of a list as polynomials (none if one has a division or a transcendental node)
toPEs : List XE → Maybe (List PX)
toPEs [] = just []
toPEs (e ∷ l) = consM (toPE e) (toPEs l)

-- ── the kernel's checks ──
upd : Box → ℕ → Iv → Box
upd B i I j = if beq j i then just I else B j

two : D
two = dy (bz 2 0) 0

-- the chart box: u ∈ [−ρ, ρ], v ∈ [−2, 2], the rest unchanged
chartBox : Box → ℕ → ℕ → D → Box
chartBox B u v ρ = upd (upd B u (dneg ρ , ρ)) v (dneg two , two)

phiX phiY cen : ℕ → ℕ → D → D → ℕ → PX
phiX u v a b i = if beq i u then xadd (xcst a) (xvar u) else (if beq i v then xadd (xcst b) (xmul (xvar u) (xvar v)) else xvar i)
phiY u v a b i = if beq i u then xadd (xcst a) (xmul (xvar u) (xvar v)) else (if beq i v then xadd (xcst b) (xvar u) else xvar i)
cen u v a b i = if beq i u then xcst a else (if beq i v then xcst b else xvar i)

zeroPE : PX
zeroPE = xcst zeroD

-- E(φ) = uᵐ·G, for every pair of the two lists (same lengths)
allId : (ℕ → PX) → ℕ → List PX → List PX → List ℕ → Bool
allId φ u [] [] [] = true
allId φ u [] [] (_ ∷ _) = false
allId φ u [] (_ ∷ _) _ = false
allId φ u (_ ∷ _) [] _ = false
allId φ u (_ ∷ _) (_ ∷ _) [] = false
allId φ u (e ∷ es) (g ∷ gs) (m ∷ ms) = identX (psubst φ e) (xmul (xpow (xvar u) m) g) && allId φ u es gs ms

inSqH : D → D → Maybe Iv → Bool
inSqH a ρ nothing = false
inSqH a ρ (just I) = dle (dadd a (dneg ρ)) (fst I) && dle (snd I) (dadd a ρ)

inSq : Box → ℕ → D → D → Bool
inSq B u a ρ = inSqH a ρ (B u)

readsNZ : Maybe Iv → Bool
readsNZ nothing = false
readsNZ (just K) = posX (fst K) || negX (snd K)

cenH : ℕ → ℕ → D → D → Maybe PX → Bool
cenH u v a b nothing = false
cenH u v a b (just n) = identX (psubst (cen u v a b) n) zeroPE

module Reading (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D) where
  open ZX.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (ivX)
  open ZXA.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (afIvX)

  nzH : Box → Maybe XE → Bool
  nzH B nothing = false
  nzH B (just e) = readsNZ (ivX B e)
  nzAH : Box → Maybe XE → Bool
  nzAH B nothing = false
  nzAH B (just e) = readsNZ (afIvX B e)
  exQ : Maybe PX → Bool
  exQ nothing = false
  exQ (just q) = identX q zeroPE
  exH : Maybe XE → Bool
  exH nothing = false
  exH (just n) = exQ (toPE n)

  -- THE CHECKER
  mutual
    chk : Sys → Box → Cert → Bool
    chk Sy B (nz k) = nzH B (nth (Sys.eqs Sy) k)
    chk Sy B (nzA k) = nzAH B (nth (Sys.eqs Sy) k)
    chk Sy B (exz j) = exH (nth (Sys.neqs Sy) j)
    chk Sy B (split i t δ lo hi) = posX δ && splitH Sy B i t δ lo hi (B i)
    chk Sy B (chart u v a b ρ j gX mX hX qX tX gY mY hY qY tY) =
      chartH Sy B u v a b ρ j gX mX hX qX tX gY mY hY qY tY (toPEs (Sys.eqs Sy)) (toPEs (Sys.neqs Sy))

    splitH : Sys → Box → ℕ → D → D → Cert → Cert → Maybe Iv → Bool
    splitH Sy B i t δ lo hi nothing = false
    splitH Sy B i t δ lo hi (just I) = chk Sy (upd B i (fst I , dadd t δ)) lo && chk Sy (upd B i (dadd t (dneg δ) , snd I)) hi

    chartH : Sys → Box → (u v : ℕ) (a b ρ : D) (j : ℕ) (gX : List PX) (mX : List ℕ) (hX : List PX) (qX : List ℕ) (tX : Cert)
      (gY : List PX) (mY : List ℕ) (hY : List PX) (qY : List ℕ) (tY : Cert) → Maybe (List PX) → Maybe (List PX) → Bool
    chartH Sy B u v a b ρ j gX mX hX qX tX gY mY hY qY tY nothing _ = false
    chartH Sy B u v a b ρ j gX mX hX qX tX gY mY hY qY tY (just es) nothing = false
    chartH Sy B u v a b ρ j gX mX hX qX tX gY mY hY qY tY (just es) (just ns) =
      not (beq u v) && posX ρ && inSq B u a ρ && inSq B v b ρ && cenH u v a b (nth ns j) &&
      allId (phiX u v a b) u es gX mX && allId (phiX u v a b) u ns hX qX && chk (sys (map ofPE gX) (map ofPE hX)) (chartBox B u v ρ) tX &&
      allId (phiY u v a b) u es gY mY && allId (phiY u v a b) u ns hY qY && chk (sys (map ofPE gY) (map ofPE hY)) (chartBox B u v ρ) tY

  -- a cut is accepted when both halves are: the pieces may be checked separately (e.g. one kernel run per piece)
  chk-split-intro : {Sy : Sys} {B : Box} {i : ℕ} {t δ : D} {lo hi : Cert} {I : Iv} → posX δ ≡ true → B i ≡ just I →
    chk Sy (upd B i (fst I , dadd t δ)) lo ≡ true → chk Sy (upd B i (dadd t (dneg δ) , snd I)) hi ≡ true →
    chk Sy B (split i t δ lo hi) ≡ true
  chk-split-intro {Sy} {B} {i} {t} {δ} {lo} {hi} {I} hδ hI h1 h2 =
    subst (λ o → (posX δ && splitH Sy B i t δ lo hi o) ≡ true) (sym hI)
      (subst (λ b → (b && (chk Sy (upd B i (fst I , dadd t δ)) lo && chk Sy (upd B i (dadd t (dneg δ) , snd I)) hi)) ≡ true) (sym hδ)
        (subst (λ b → (b && chk Sy (upd B i (dadd t (dneg δ) , snd I)) hi) ≡ true) (sym h1) h2))

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (eq-of-normC)
  open OCRN S using (hypsOK) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half)
               (rd ru g1 g2 : D → D) (ordN : D → ℕ) (divL divU : D → ℕ → D) (rA rB lnG : D → D)
               (rd-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rd d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-ru : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (ru d)))
               (rA-le : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg (rA d)) (NB.Read.dv S half half-spec mul-nonneg d))
               (le-rB : (d : D) → le (NB.Read.dv S half half-spec mul-nonneg d) (NB.Read.dv S half half-spec mul-nonneg (rB d))) where
    open ZF.CFLaws LW using (pos; pos-congr; pos-mono; pos-mul; inv; ap-mul; ap-tight)
    open ZF.Field S half half-spec LW using (ap; ap-ne; pos-one; nn-case; split-cover; chart-cover)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-neg; dle-sound; nI; nI-le; zv; hp)
    open ZP.Sound S half half-spec mul-nonneg using (eval; powS; powS-congr; eval-subst)
    open ZI.Sound S half half-spec mul-nonneg LW rd ru using (Mem; InBox)
    open ZA.Sound S half half-spec mul-nonneg LW rd ru using (dv-zeroD)
    open ZD.Sound S half half-spec mul-nonneg LW g1 g2 using (pos-hp; pos-of-posX)
    open ZX.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (ivX)
    open ZXA.Reading rd ru g1 g2 ordN divL divU rA rB lnG using (afIvX)
    open ZX.Sound S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB using (Val; ivX-sound)
    open ZXA.Sound S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB using (afIvX-sound)
    open Reading rd ru g1 g2 ordN divL divU rA rB lnG

    E : List A → ℕ → A
    E = envOf zer

    identX-sound : (env : ℕ → A) (e₁ e₂ : PX) → identX e₁ e₂ ≡ true → r (eval env e₁) (eval env e₂)
    identX-sound env e₁ e₂ h = go (identK e₁ e₂) refl h
      where
      go : (b : Bool) → b ≡ identK e₁ e₂ → (b || ident e₁ e₂) ≡ true → r (eval env e₁) (eval env e₂)
      go true e _ = ZK.Sound.identK-sound S half half-spec mul-nonneg {e₁} {e₂} (sym e) env
      go false e h' = ZP.Sound.At.identity-sound S half half-spec mul-nonneg env e₁ e₂ h'

    eval-congr-env : {env env' : ℕ → A} → ((i : ℕ) → r (env i) (env' i)) → (e : PX) → r (eval env e) (eval env' e)
    eval-congr-env h (xvar i) = h i
    eval-congr-env h (xcst _) = r-refl _
    eval-congr-env h (xadd p q) = add-congr (eval-congr-env h p) (eval-congr-env h q)
    eval-congr-env h (xsub p q) = add-congr (eval-congr-env h p) (neg-congr (eval-congr-env h q))
    eval-congr-env h (xmul p q) = mul-congr (eval-congr-env h p) (eval-congr-env h q)
    eval-congr-env h (xpow p n) = powS-congr (eval-congr-env h p) n

    pos-of-negX : (d : D) → negX d ≡ true → pos (neg (dv d))
    pos-of-negX d h = pos-congr (eq-of-normC (E (zv (D.m d) ∷ hp (D.e d) ∷ [])) (pmul (pneg (atom 0)) (atom 1)) (pneg (pmul (atom 0) (atom 1))) refl)
      (pos-mul (pos-mono pos-one (lin (envOf zer (P ∷ N ∷ [])) (((padd pone (atom 0)) , (atom 1)) ∷ []) (1 ∷ []) 0 0 pone (pneg (padd (atom 0) (pneg (atom 1)))) (l , tt) refl)) (pos-hp (D.e d)))
      where
      P = nI (BZ.p (D.m d)) ; N = nI (BZ.n (D.m d))
      l : le (add one P) N
      l = nI-le (ble-sound (suc (BZ.p (D.m d))) (BZ.n (D.m d)) h)

    ap-congr : {x y : A} → r x y → ap x → ap y
    ap-congr e (inl p) = inl (pos-congr e p)
    ap-congr e (inr p) = inr (pos-congr (neg-congr e) p)

    -- the leaf nz: a reading that excludes 0 contradicts E = 0
    nz-sound : {x : A} {K : Iv} → Mem x K → r x zer → (posX (fst K) || negX (snd K)) ≡ true → ⊥
    nz-sound {x} {K} hm hx h = go (posX (fst K)) refl h
      where
      go : (b : Bool) → b ≡ posX (fst K) → (b || negX (snd K)) ≡ true → ⊥
      go true e _ = ap-ne (inl (pos-mono (pos-of-posX (fst K) (sym e)) (fst hm))) hx
      go false e h' = ap-ne (inr (pos-mono (pos-of-negX (snd K) h') (lin (envOf zer (x ∷ U ∷ [])) (((atom 0) , (atom 1)) ∷ []) (1 ∷ []) 0 0 (pneg (atom 1)) (pneg (atom 0)) ((snd hm) , tt) refl))) hx
        where U = dv (snd K)

    beq-sym : (u v : ℕ) → beq u v ≡ beq v u
    beq-sym zero zero = refl
    beq-sym zero (suc v) = refl
    beq-sym (suc u) zero = refl
    beq-sym (suc u) (suc v) = beq-sym u v

    inBox-upd : {B : Box} {p : ℕ → A} {i : ℕ} {I : Iv} → InBox B p → Mem (p i) I → InBox (upd B i I) p
    inBox-upd {B} {p} {i} {I} hp hi j J hj = go (beq j i) refl hj
      where
      go : (b : Bool) → b ≡ beq j i → (if b then just I else B j) ≡ just J → Mem (p j) J
      go true e h' = subst (Mem (p j)) (just-inj h') (subst (λ k → Mem (p k) I) (sym (beq-sound j i (sym e))) hi)
      go false e h' = hp j J h'

    -- with r apart from 0: rᵐ · g = 0 gives g = 0
    cancel-pow : {rr g : A} → ap rr → (m : ℕ) → r (mul (powS rr m) g) zer → r g zer
    cancel-pow {rr} {g} hr zero h = r-trans (r-symm (one-mul g)) h
    cancel-pow {rr} {g} hr (suc m) h = cancel-pow hr m (r-trans e1 (r-trans (mul-congr (r-refl iv) h)
        (eq-of-normC (E (iv ∷ [])) (pmul (atom 0) pzero) pzero refl)))
      where
      iv = fst (inv hr)
      Pm = powS rr m
      e1 : r (mul Pm g) (mul iv (mul (mul rr Pm) g))
      e1 = r-symm (r-trans (eq-of-normC (E (iv ∷ rr ∷ Pm ∷ g ∷ [])) (pmul (atom 0) (pmul (pmul (atom 1) (atom 2)) (atom 3)))
             (pmul (pmul (atom 1) (atom 0)) (pmul (atom 2) (atom 3))) refl) (r-trans (mul-congr (snd (inv hr)) (r-refl _)) (one-mul _)))

    -- ap (rᵍ · h) gives ap h
    ap-of-pow-mul : {rr h : A} (q : ℕ) → ap (mul (powS rr q) h) → ap h
    ap-of-pow-mul {rr} {h} q H = ap-mul (ap-congr (mul-comm (powS rr q) h) H)

    -- equations carried through a chart: E(φ) = uᵐ·G, E = 0 at the image point, u apart: G = 0
    allId-eqs : {φ : ℕ → PX} {u : ℕ} {p p' : ℕ → A} → ((i : ℕ) → r (eval p' (φ i)) (p i)) → ap (p' u) →
      (es gs : List PX) (ms : List ℕ) → allId φ u es gs ms ≡ true →
      All (λ e → r (eval p e) zer) es → All (λ g → r (eval p' g) zer) gs
    allId-eqs henv hu [] [] [] _ _ = tt
    allId-eqs henv hu [] [] (_ ∷ _) () _
    allId-eqs henv hu [] (_ ∷ _) _ () _
    allId-eqs henv hu (_ ∷ _) [] _ () _
    allId-eqs henv hu (_ ∷ _) (_ ∷ _) [] () _
    allId-eqs {φ} {u} {p} {p'} henv hu (e ∷ es) (g ∷ gs) (m ∷ ms) h he =
      cancel-pow hu m z , allId-eqs henv hu es gs ms (snd hh) (snd he)
      where
      hh = and-split (identX (psubst φ e) (xmul (xpow (xvar u) m) g)) (allId φ u es gs ms) h
      hid = identX-sound p' (psubst φ e) (xmul (xpow (xvar u) m) g) (fst hh)
      z : r (mul (powS (p' u) m) (eval p' g)) zer
      z = r-trans (r-symm hid) (r-trans (eval-subst p' φ e) (r-trans (eval-congr-env henv e) (fst he)))

    -- conditions carried through a chart: N(φ) = u^q·H, N apart at the image point: H apart
    allId-neqs : {φ : ℕ → PX} {u : ℕ} {p p' : ℕ → A} → ((i : ℕ) → r (eval p' (φ i)) (p i)) →
      (ns hs : List PX) (qs : List ℕ) → allId φ u ns hs qs ≡ true →
      All (λ n → ap (eval p n)) ns → All (λ h → ap (eval p' h)) hs
    allId-neqs henv [] [] [] _ _ = tt
    allId-neqs henv [] [] (_ ∷ _) () _
    allId-neqs henv [] (_ ∷ _) _ () _
    allId-neqs henv (_ ∷ _) [] _ () _
    allId-neqs henv (_ ∷ _) (_ ∷ _) [] () _
    allId-neqs {φ} {u} {p} {p'} henv (n ∷ ns) (h ∷ hs) (q ∷ qs) H hn =
      ap-of-pow-mul {p' u} {eval p' h} q (ap-congr hid a1) , allId-neqs henv ns hs qs (snd hh) (snd hn)
      where
      hh = and-split (identX (psubst φ n) (xmul (xpow (xvar u) q) h)) (allId φ u ns hs qs) H
      hid = identX-sound p' (psubst φ n) (xmul (xpow (xvar u) q) h) (fst hh)
      a1 : ap (eval p' (psubst φ n))
      a1 = ap-congr (r-symm (r-trans (eval-subst p' φ n) (eval-congr-env henv n))) (fst hn)

    inSq-sound : {B : Box} {p : ℕ → A} → InBox B p → {u : ℕ} {a ρ : D} → inSq B u a ρ ≡ true →
      le (add (dv a) (neg (dv ρ))) (p u) × le (p u) (add (dv a) (dv ρ))
    inSq-sound {B} {p} hp {u} {a} {ρ} h = go (B u) refl h
      where
      go : (o : Maybe Iv) → o ≡ B u → inSqH a ρ o ≡ true → le (add (dv a) (neg (dv ρ))) (p u) × le (p u) (add (dv a) (dv ρ))
      go nothing e ()
      go (just I) e h' = le-trans (le-respects e1 (r-refl _) (dle-sound {dadd a (dneg ρ)} {fst I} (fst hh))) (fst m) ,
                         le-trans (snd m) (le-respects (r-refl _) (dv-add a ρ) (dle-sound {snd I} {dadd a ρ} (snd hh)))
        where
        hh = and-split (dle (dadd a (dneg ρ)) (fst I)) (dle (snd I) (dadd a ρ)) h'
        m = hp u I (sym e)
        e1 = r-trans (dv-add a (dneg ρ)) (add-congr (r-refl _) (dv-neg ρ))

    dv-two : r (dv two) (add one one)
    dv-two = eq-of-normC (E []) (pmul (padd (padd pone (padd pone pzero)) (pneg pzero)) pone) (padd pone pone) refl

    -- the chart point: rr at u, s at v, p elsewhere
    cpt : (ℕ → A) → ℕ → ℕ → A → A → ℕ → A
    cpt p u v rr s j = if beq j u then rr else (if beq j v then s else p j)

    cpt-u : (p : ℕ → A) (u v : ℕ) (rr s : A) → cpt p u v rr s u ≡ rr
    cpt-u p u v rr s = if-true (beq-self u)
    cpt-v : (p : ℕ → A) {u v : ℕ} (rr s : A) → beq u v ≡ false → cpt p u v rr s v ≡ s
    cpt-v p {u} {v} rr s h = trans (if-false (trans (beq-sym v u) h)) (if-true (beq-self v))

    inBox-chart : {B : Box} {p : ℕ → A} → InBox B p → {u v : ℕ} → beq u v ≡ false → {ρ : D} {rr s : A} →
      le (neg (dv ρ)) rr → le rr (dv ρ) → le (neg (add one one)) s → le s (add one one) →
      InBox (chartBox B u v ρ) (cpt p u v rr s)
    inBox-chart {B} {p} hp {u} {v} huv {ρ} {rr} {s} hr1 hr2 hs1 hs2 j J hj = go (beq j v) refl hj
      where
      cp = cpt p u v rr s
      mS : Mem s (dneg two , two)
      mS = le-respects (r-symm (r-trans (dv-neg two) (neg-congr dv-two))) (r-refl _) hs1 , le-respects (r-refl _) (r-symm dv-two) hs2
      mR : Mem rr (dneg ρ , ρ)
      mR = le-respects (r-symm (dv-neg ρ)) (r-refl _) hr1 , hr2
      go2 : (b : Bool) → b ≡ beq j u → beq j v ≡ false → (if b then just (dneg ρ , ρ) else B j) ≡ just J → Mem (cp j) J
      go2 true e ev h' = subst (Mem (cp j)) (just-inj h')
        (subst (λ k → Mem (cp k) (dneg ρ , ρ)) (sym (beq-sound j u (sym e))) (subst (λ y → Mem y (dneg ρ , ρ)) (sym (cpt-u p u v rr s)) mR))
      go2 false e ev h' = subst (λ y → Mem y J) (sym (trans (if-false (sym e)) (if-false ev))) (hp j J h')
      go : (b : Bool) → b ≡ beq j v → (if b then just (dneg two , two) else upd B u (dneg ρ , ρ) j) ≡ just J → Mem (cp j) J
      go true e h' = subst (Mem (cp j)) (just-inj h')
        (subst (λ k → Mem (cp k) (dneg two , two)) (sym (beq-sound j v (sym e))) (subst (λ y → Mem y (dneg two , two)) (sym (cpt-v p {u} {v} rr s huv)) mS))
      go false e h' = go2 (beq j u) refl (sym e) h'

    env-X : {p : ℕ → A} {u v : ℕ} → beq u v ≡ false → {a b : D} {rr s : A} →
      r (p u) (add (dv a) rr) → r (p v) (add (dv b) (mul rr s)) → (i : ℕ) → r (eval (cpt p u v rr s) (phiX u v a b i)) (p i)
    env-X {p} {u} {v} huv {a} {b} {rr} {s} ex ey i = go (beq i u) refl
      where
      cp = cpt p u v rr s
      go2 : (b2 : Bool) → b2 ≡ beq i v → beq i u ≡ false →
        r (eval cp (if b2 then xadd (xcst b) (xmul (xvar u) (xvar v)) else xvar i)) (p i)
      go2 true e eu = subst (λ k → r (add (dv b) (mul (cp u) (cp v))) (p k)) (sym (beq-sound i v (sym e)))
        (subst (λ y → r (add (dv b) (mul (cp u) y)) (p v)) (sym (cpt-v p {u} {v} rr s huv))
          (subst (λ y → r (add (dv b) (mul y s)) (p v)) (sym (cpt-u p u v rr s)) (r-symm ey)))
      go2 false e eu = subst (λ y → r y (p i)) (sym (trans (if-false eu) (if-false (sym e)))) (r-refl _)
      go : (b1 : Bool) → b1 ≡ beq i u →
        r (eval cp (if b1 then xadd (xcst a) (xvar u) else (if beq i v then xadd (xcst b) (xmul (xvar u) (xvar v)) else xvar i))) (p i)
      go true e = subst (λ k → r (add (dv a) (cp u)) (p k)) (sym (beq-sound i u (sym e)))
        (subst (λ y → r (add (dv a) y) (p u)) (sym (cpt-u p u v rr s)) (r-symm ex))
      go false e = go2 (beq i v) refl (sym e)

    env-Y : {p : ℕ → A} {u v : ℕ} → beq u v ≡ false → {a b : D} {rr s : A} →
      r (p u) (add (dv a) (mul rr s)) → r (p v) (add (dv b) rr) → (i : ℕ) → r (eval (cpt p u v rr s) (phiY u v a b i)) (p i)
    env-Y {p} {u} {v} huv {a} {b} {rr} {s} ex ey i = go (beq i u) refl
      where
      cp = cpt p u v rr s
      go2 : (b2 : Bool) → b2 ≡ beq i v → beq i u ≡ false →
        r (eval cp (if b2 then xadd (xcst b) (xvar u) else xvar i)) (p i)
      go2 true e eu = subst (λ k → r (add (dv b) (cp u)) (p k)) (sym (beq-sound i v (sym e)))
        (subst (λ y → r (add (dv b) y) (p v)) (sym (cpt-u p u v rr s)) (r-symm ey))
      go2 false e eu = subst (λ y → r y (p i)) (sym (trans (if-false eu) (if-false (sym e)))) (r-refl _)
      go : (b1 : Bool) → b1 ≡ beq i u →
        r (eval cp (if b1 then xadd (xcst a) (xmul (xvar u) (xvar v)) else (if beq i v then xadd (xcst b) (xvar u) else xvar i))) (p i)
      go true e = subst (λ k → r (add (dv a) (mul (cp u) (cp v))) (p k)) (sym (beq-sound i u (sym e)))
        (subst (λ y → r (add (dv a) (mul (cp u) y)) (p u)) (sym (cpt-v p {u} {v} rr s huv))
          (subst (λ y → r (add (dv a) (mul y s)) (p u)) (sym (cpt-u p u v rr s)) (r-symm ex)))
      go false e = go2 (beq i v) refl (sym e)

    env-cen : {p : ℕ → A} {u v : ℕ} {a b : D} → r (p u) (dv a) → r (p v) (dv b) → (i : ℕ) → r (eval p (cen u v a b i)) (p i)
    env-cen {p} {u} {v} {a} {b} ex ey i = go (beq i u) refl
      where
      go2 : (b2 : Bool) → b2 ≡ beq i v → r (eval p (if b2 then xcst b else xvar i)) (p i)
      go2 true e = subst (λ k → r (dv b) (p k)) (sym (beq-sound i v (sym e))) (r-symm ey)
      go2 false e = r-refl _
      go : (b1 : Bool) → b1 ≡ beq i u → r (eval p (if b1 then xcst a else (if beq i v then xcst b else xvar i))) (p i)
      go true e = subst (λ k → r (dv a) (p k)) (sym (beq-sound i u (sym e))) (r-symm ex)
      go false e = go2 (beq i v) refl

    eval-zero : (p : ℕ → A) → r (eval p zeroPE) zer
    eval-zero p = dv-zeroD

    module Sys-sound (exf atn sn cs : A → A) (mn : A → A → A) where
      ZeroAt : (ℕ → A) → XE → Set
      ZeroAt p x = Σ A (λ v → Val exf atn sn cs mn p x v × r v zer)
      ApAt : (ℕ → A) → XE → Set
      ApAt p x = Σ A (λ v → Val exf atn sn cs mn p x v × ap v)

      toPEs-eqs : {p : ℕ → A} (xs : List XE) {qs : List PX} → toPEs xs ≡ just qs → All (ZeroAt p) xs → All (λ q → r (eval p q) zer) qs
      toPEs-eqs [] refl _ = tt
      toPEs-eqs {p} (x ∷ xs) {qs} h hx = go (toPE x) refl (toPEs xs) refl h
        where
        go : (mq : Maybe PX) → mq ≡ toPE x → (ml : Maybe (List PX)) → ml ≡ toPEs xs → consM mq ml ≡ just qs → All (λ q → r (eval p q) zer) qs
        go nothing e1 ml e2 ()
        go (just q) e1 nothing e2 ()
        go (just q) e1 (just qs') e2 h' = subst (All (λ q → r (eval p q) zer)) (just-inj h')
          (r-trans (r-symm (ZX.Sound.V.val-toPE S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB
              exf atn sn cs mn p {x} {q} {fst (fst hx)} (sym e1) (fst (snd (fst hx))))) (snd (snd (fst hx))) ,
           toPEs-eqs xs (sym e2) (snd hx))

      toPEs-neqs : {p : ℕ → A} (xs : List XE) {qs : List PX} → toPEs xs ≡ just qs → All (ApAt p) xs → All (λ q → ap (eval p q)) qs
      toPEs-neqs [] refl _ = tt
      toPEs-neqs {p} (x ∷ xs) {qs} h hx = go (toPE x) refl (toPEs xs) refl h
        where
        go : (mq : Maybe PX) → mq ≡ toPE x → (ml : Maybe (List PX)) → ml ≡ toPEs xs → consM mq ml ≡ just qs → All (λ q → ap (eval p q)) qs
        go nothing e1 ml e2 ()
        go (just q) e1 nothing e2 ()
        go (just q) e1 (just qs') e2 h' = subst (All (λ q → ap (eval p q))) (just-inj h')
          (ap-congr (ZX.Sound.V.val-toPE S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB
              exf atn sn cs mn p {x} {q} {fst (fst hx)} (sym e1) (fst (snd (fst hx)))) (snd (snd (fst hx))) ,
           toPEs-neqs xs (sym e2) (snd hx))

      sub-eqs : {p : ℕ → A} (gs : List PX) → All (λ g → r (eval p g) zer) gs → All (ZeroAt p) (map ofPE gs)
      sub-eqs [] _ = tt
      sub-eqs {p} (g ∷ gs) (hg , hgs) =
        (eval p g , (ZX.Sound.V.val-ofPE S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB exf atn sn cs mn p g , hg)) ,
        sub-eqs gs hgs

      sub-neqs : {p : ℕ → A} (hs : List PX) → All (λ g → ap (eval p g)) hs → All (ApAt p) (map ofPE hs)
      sub-neqs [] _ = tt
      sub-neqs {p} (g ∷ gs) (hg , hgs) =
        (eval p g , (ZX.Sound.V.val-ofPE S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB exf atn sn cs mn p g , hg)) ,
        sub-neqs gs hgs

      -- check_none IS SOUND: an accepted certificate leaves no point of the box, and no values of the expressions
      -- there (division included), where every equation is 0 and every condition apart from 0
      chk-sound : (c : Cert) (Sy : Sys) (B : Box) (p : ℕ → A) → chk Sy B c ≡ true → InBox B p →
        All (ZeroAt p) (Sys.eqs Sy) → All (ApAt p) (Sys.neqs Sy) → ⊥
      chk-sound (nz k) Sy B p h hp hE hN = go (nth (Sys.eqs Sy) k) refl h
        where
        go2 : (e : XE) → ZeroAt p e → (o : Maybe Iv) → o ≡ ivX B e → readsNZ o ≡ true → ⊥
        go2 e z nothing eo ()
        go2 e z (just K) eo h' = nz-sound {fst z} {K} (ivX-sound {exf} {atn} {sn} {cs} {mn} {B} {p} hp {e} {fst z} (fst (snd z)) K (sym eo)) (snd (snd z)) h'
        go : (o : Maybe XE) → o ≡ nth (Sys.eqs Sy) k → nzH B o ≡ true → ⊥
        go nothing eo ()
        go (just e) eo h' = go2 e (nth-all (Sys.eqs Sy) k hE (sym eo)) (ivX B e) refl h'
      chk-sound (nzA k) Sy B p h hp hE hN = go (nth (Sys.eqs Sy) k) refl h
        where
        go2 : (e : XE) → ZeroAt p e → (o : Maybe Iv) → o ≡ afIvX B e → readsNZ o ≡ true → ⊥
        go2 e z nothing eo ()
        go2 e z (just K) eo h' = nz-sound {fst z} {K} (afIvX-sound {exf} {atn} {sn} {cs} {mn} {B} {p} hp {e} {fst z} (fst (snd z)) K (sym eo)) (snd (snd z)) h'
        go : (o : Maybe XE) → o ≡ nth (Sys.eqs Sy) k → nzAH B o ≡ true → ⊥
        go nothing eo ()
        go (just e) eo h' = go2 e (nth-all (Sys.eqs Sy) k hE (sym eo)) (afIvX B e) refl h'
      chk-sound (exz j) Sy B p h hp hE hN = go (nth (Sys.neqs Sy) j) refl h
        where
        go2 : (n : XE) → ApAt p n → (o : Maybe PX) → o ≡ toPE n → exQ o ≡ true → ⊥
        go2 n z nothing eo ()
        go2 n z (just q) eo h' = ap-ne (snd (snd z))
          (r-trans (ZX.Sound.V.val-toPE S half half-spec mul-nonneg LW rd ru g1 g2 ordN divL divU rA rB lnG rd-le le-ru rA-le le-rB
              exf atn sn cs mn p {n} {q} {fst z} (sym eo) (fst (snd z)))
            (r-trans (identX-sound p q zeroPE h') (eval-zero p)))
        go : (o : Maybe XE) → o ≡ nth (Sys.neqs Sy) j → exH o ≡ true → ⊥
        go nothing eo ()
        go (just n) eo h' = go2 n (nth-all (Sys.neqs Sy) j hN (sym eo)) (toPE n) refl h'
      chk-sound (split i t δ lo hi) Sy B p h hp hE hN = go (B i) refl (snd s)
        where
        s = and-split (posX δ) (splitH Sy B i t δ lo hi (B i)) h
        pδ = pos-of-posX δ (fst s)
        go : (o : Maybe Iv) → o ≡ B i → splitH Sy B i t δ lo hi o ≡ true → ⊥
        go nothing eo ()
        go (just I) eo h' = pick (split-cover {dv (fst I)} {dv (snd I)} {dv t} {dv δ} {p i} pδ (fst m) (snd m))
          where
          hc = and-split (chk Sy (upd B i (fst I , dadd t δ)) lo) (chk Sy (upd B i (dadd t (dneg δ) , snd I)) hi) h'
          m = hp i I (sym eo)
          a1 = dv-add t δ
          a2 = r-trans (dv-add t (dneg δ)) (add-congr (r-refl _) (dv-neg δ))
          pick : (le (dv (fst I)) (p i) × le (p i) (add (dv t) (dv δ))) ⊎ (le (add (dv t) (neg (dv δ))) (p i) × le (p i) (dv (snd I))) → ⊥
          pick (inl hl) = chk-sound lo Sy (upd B i (fst I , dadd t δ)) p (fst hc)
            (inBox-upd {B} {p} {i} {fst I , dadd t δ} hp (fst hl , le-respects (r-refl _) (r-symm a1) (snd hl))) hE hN
          pick (inr hr) = chk-sound hi Sy (upd B i (dadd t (dneg δ) , snd I)) p (snd hc)
            (inBox-upd {B} {p} {i} {dadd t (dneg δ) , snd I} hp (le-respects (r-symm a2) (r-refl _) (fst hr) , snd hr)) hE hN
      chk-sound (chart u v a b ρ j gX mX hX qX tX gY mY hY qY tY) Sy B p h hp hE hN =
        go (toPEs (Sys.eqs Sy)) refl (toPEs (Sys.neqs Sy)) refl h
        where
        go : (o1 : Maybe (List PX)) → o1 ≡ toPEs (Sys.eqs Sy) → (o2 : Maybe (List PX)) → o2 ≡ toPEs (Sys.neqs Sy) →
          chartH Sy B u v a b ρ j gX mX hX qX tX gY mY hY qY tY o1 o2 ≡ true → ⊥
        go nothing e1 o2 e2 ()
        go (just es) e1 nothing e2 ()
        go (just es) e1 (just ns) e2 h' = gn (nth ns j) refl (fst c4)
          where
          hE' = toPEs-eqs (Sys.eqs Sy) (sym e1) hE
          hN' = toPEs-neqs (Sys.neqs Sy) (sym e2) hN
          c0 = and-split (not (beq u v)) _ h'
          c1 = and-split (posX ρ) _ (snd c0)
          c2 = and-split (inSq B u a ρ) _ (snd c1)
          c3 = and-split (inSq B v b ρ) _ (snd c2)
          c4 = and-split (cenH u v a b (nth ns j)) _ (snd c3)
          c5 = and-split (allId (phiX u v a b) u es gX mX) _ (snd c4)
          c6 = and-split (allId (phiX u v a b) u ns hX qX) _ (snd c5)
          c7 = and-split (chk (sys (map ofPE gX) (map ofPE hX)) (chartBox B u v ρ) tX) _ (snd c6)
          c8 = and-split (allId (phiY u v a b) u es gY mY) _ (snd c7)
          c9 = and-split (allId (phiY u v a b) u ns hY qY) _ (snd c8)
          huv : beq u v ≡ false
          huv = nb-true (beq u v) (fst c0)
          hxs = inSq-sound {B} {p} hp {u} {a} {ρ} (fst c2)
          hys = inSq-sound {B} {p} hp {v} {b} {ρ} (fst c3)
          side : ZF.Field.Chart S half half-spec LW (p u) (p v) (dv a) (dv b) (dv ρ) ⊎ ZF.Field.ChartY S half half-spec LW (p u) (p v) (dv a) (dv b) (dv ρ) → ⊥
          side (inl (rr , (s , (apr , (r1 , (r2 , (sl , (sh , (hxe , hye))))))))) =
            chk-sound tX (sys (map ofPE gX) (map ofPE hX)) (chartBox B u v ρ) (cpt p u v rr s) (fst c7)
              (inBox-chart {B} {p} hp {u} {v} huv {ρ} {rr} {s} r1 r2 sl sh)
              (sub-eqs gX (allId-eqs {phiX u v a b} {u} {p} {cpt p u v rr s} henv hu es gX mX (fst c5) hE'))
              (sub-neqs hX (allId-neqs {phiX u v a b} {u} {p} {cpt p u v rr s} henv ns hX qX (fst c6) hN'))
            where
            henv = env-X {p} {u} {v} huv {a} {b} {rr} {s} hxe hye
            hu : ap (cpt p u v rr s u)
            hu = subst ap (sym (cpt-u p u v rr s)) apr
          side (inr (rr , (s , (apr , (r1 , (r2 , (sl , (sh , (hxe , hye))))))))) =
            chk-sound tY (sys (map ofPE gY) (map ofPE hY)) (chartBox B u v ρ) (cpt p u v rr s) (snd c9)
              (inBox-chart {B} {p} hp {u} {v} huv {ρ} {rr} {s} r1 r2 sl sh)
              (sub-eqs gY (allId-eqs {phiY u v a b} {u} {p} {cpt p u v rr s} henv hu es gY mY (fst c8) hE'))
              (sub-neqs hY (allId-neqs {phiY u v a b} {u} {p} {cpt p u v rr s} henv ns hY qY (fst c9) hN'))
            where
            henv = env-Y {p} {u} {v} huv {a} {b} {rr} {s} hxe hye
            hu : ap (cpt p u v rr s u)
            hu = subst ap (sym (cpt-u p u v rr s)) apr
          gn : (o : Maybe PX) → o ≡ nth ns j → cenH u v a b o ≡ true → ⊥
          gn nothing eo ()
          gn (just n) eo hc =
            nn-case (ap (add (p u) (neg (dv a))) ⊎ ap (add (p v) (neg (dv b))))
              (λ hap → side (chart-cover {p u} {p v} {dv a} {dv b} {dv ρ} (fst hxs) (snd hxs) (fst hys) (snd hys) hap))
              (λ hno → ap-ne apn (r-trans (r-symm (r-trans (eval-subst p (cen u v a b) n) (eval-congr-env (env-cen {p} {u} {v} {a} {b} (ex' hno) (ey' hno)) n)))
                         (r-trans (identX-sound p (psubst (cen u v a b) n) zeroPE hc) (eval-zero p))))
            where
            apn = nth-all ns j hN' (sym eo)
            ex' : ¬ (ap (add (p u) (neg (dv a))) ⊎ ap (add (p v) (neg (dv b)))) → r (p u) (dv a)
            ex' hno = r-trans (eq-of-normC (E (p u ∷ dv a ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl)
              (r-trans (add-congr (ap-tight (λ h'' → hno (inl h''))) (r-refl _)) (zero-add _))
            ey' : ¬ (ap (add (p u) (neg (dv a))) ⊎ ap (add (p v) (neg (dv b)))) → r (p v) (dv b)
            ey' hno = r-trans (eq-of-normC (E (p v ∷ dv b ∷ [])) (atom 0) (padd (padd (atom 0) (pneg (atom 1))) (atom 1)) refl)
              (r-trans (add-congr (ap-tight (λ h'' → hno (inr h''))) (r-refl _)) (zero-add _))

-- ── the kernel, both ways (exact rounding; reciprocal guesses 3, 4) ──
private
  module K = Reading (λ d → d) (λ d → d) (λ _ → dy (bz 3 0) 0) (λ _ → dy (bz 4 0) 0) (λ _ → 4) (λ _ _ → zeroD) (λ _ _ → zeroD) (λ d → d) (λ d → d) (λ d → d)
  X Y : PX
  X = xvar 0
  Y = xvar 1
  sq : PX → PX
  sq e = xpow e 2
  hlf : D
  hlf = dy (bz 1 0) 1
  -- E = x² + y² = 0 with N = x² + y² apart, on [−½, ½]²: no solution, but every reading of E near 0 contains 0.
  -- A chart at (0, 0): on both sides E(φ) = r²·(1 + s²); 1 + s² is read positive after one cut of s at 0 (overlap ⅛).
  E0 G0 : PX
  E0 = xadd (sq X) (sq Y)
  G0 = xadd (xcst (dy (bz 1 0) 0)) (sq Y)
  B0 : Box
  B0 zero = just (dneg hlf , hlf)
  B0 (suc zero) = just (dneg hlf , hlf)
  B0 (suc (suc _)) = nothing
  side : Cert
  side = split 1 zeroD (dy (bz 1 0) 3) (nz 0) (nz 0)
  C0 : Cert
  C0 = chart 0 1 zeroD zeroD hlf 0 (G0 ∷ []) (2 ∷ []) (G0 ∷ []) (2 ∷ []) side (G0 ∷ []) (2 ∷ []) (G0 ∷ []) (2 ∷ []) side
  -- x − x + 1 on [−1, 1]: the interval reading gives [−1, 3] (refused), the affine reading exactly 1 (accepted)
  B1 : Box
  B1 zero = just (dy (bz 0 1) 0 , dy (bz 1 0) 0)
  B1 (suc _) = nothing
  E1 : PX
  E1 = xadd (xsub X X) (xcst (dy (bz 1 0) 0))
  -- 1/x − 2 on [¼, 21/64]: reads inside [1, 2] (accepted)
  Ed : XE
  Ed = ZX.Xsub (ZX.Xdiv (ZX.Xcst (dy (bz 1 0) 0)) (ZX.Xvar 0)) (ZX.Xcst (dy (bz 2 0) 0))
  Bd1 : Box
  Bd1 zero = just (dy (bz 1 0) 2 , dy (bz 21 0) 6)
  Bd1 (suc _) = nothing

example-chart : K.chk (sys (ofPE E0 ∷ []) (ofPE E0 ∷ [])) B0 C0 ≡ true
example-chart = refl

-- with N = 1 the centre IS a solution: the same certificate is refused
example-chart-refused : K.chk (sys (ofPE E0 ∷ []) (ZX.Xcst (dy (bz 1 0) 0) ∷ [])) B0 C0 ≡ false
example-chart-refused = refl

example-interval-refused : K.chk (sys (ofPE E1 ∷ []) []) B1 (nz 0) ≡ false
example-interval-refused = refl

example-affine : K.chk (sys (ofPE E1 ∷ []) []) B1 (nzA 0) ≡ true
example-affine = refl

example-div : K.chk (sys (Ed ∷ []) []) Bd1 (nz 0) ≡ true
example-div = refl
