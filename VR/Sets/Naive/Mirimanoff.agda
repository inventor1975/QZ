-- VR.Sets.Naive.Mirimanoff — N19: Mirimanoff's paradox (the set of all well-founded sets), the core of Girard's paradox
-- via Hurkens. Twin of ../VR/VRCycle/VR/SetsNaive/Mirimanoff.lean (curator 2026-12-16).
--   WF(x) := ¬ ∃y ( x ∈ y ∧ ∀z ( z ∈ y → ∃w ( w ∈ z ∧ w ∈ y ) ) ),   W := { x : WF(x) }.
--   mirimanoff-paradox : W ∈ W is decided in NO consistent fixed point (a PARADOX, as Russell's R ∈ R) — no ladder of
--     universes, no explosion. T fails on the witness S = {z : z ∈ z}; F fails: a witness for W is one against a member.
--   empty-in-W-paradox : ∅ ∈ W is a PARADOX too — WF quantifies over {x : R ∈ R}, Russell's cell leaks in (N7).
module VR.Sets.Naive.Mirimanoff where

open import Prelude.Base hiding (all)
open import Prelude.Nat using (subst)
open import VR.Sets.Naive.Syntax
open import VR.Sets.Naive.Ground
open import VR.Sets.Naive.Passport

-- Implication, defined (as Judge's; Judge needs --guardedness, this module does not).
imp : Fm → Fm → Fm
imp φ ψ = neg (and φ (neg ψ))

-- Existence, defined: ∃φ := ¬ ∀ ¬φ (binds index 0).
ex : Fm → Fm
ex φ = neg (all (neg φ))

-- Every member of the closed Y meets Y (body in z).
DescB : Tm → Fm
DescB Y = imp (mem (var 0) Y) (ex (and (mem (var 0) (var 1)) (mem (var 0) Y)))

Desc : Tm → Fm
Desc Y = all (DescB Y)

WFb : Fm
WFb = neg (ex (and (mem (var 1) (var 0))
  (all (imp (mem (var 0) (var 1)) (ex (and (mem (var 0) (var 1)) (mem (var 0) (var 2))))))))

W E0 YR : Tm
W = abs WFb
E0 = abs (neg top)
YR = abs (mem R R)

W-cl : Cl W
W-cl = refl
S-cl : Cl S
S-cl = refl
E0-cl : Cl E0
E0-cl = refl
YR-cl : Cl YR
YR-cl = refl

A1 : Tm → Fm
A1 X = and (mem X (var 0))
  (all (imp (mem (var 0) (var 1)) (ex (and (mem (var 0) (var 1)) (mem (var 0) (var 2))))))

WF-inst : (X : Tm) → inst WFb X ≡ neg (ex (A1 X))
WF-inst X = refl

A1-inst : {X : Tm} → Cl X → (Y : Tm) → inst (A1 X) Y ≡ and (mem X Y) (Desc Y)
A1-inst {X} hX Y = cong (λ t → and (mem t Y) (Desc Y)) (Cl-subst hX 0 Y)

DescB-inst : {Y : Tm} → Cl Y → (Z : Tm) →
  inst (DescB Y) Z ≡ imp (mem Z Y) (ex (and (mem (var 0) Z) (mem (var 0) Y)))
DescB-inst {Y} hY Z =
  cong₂ (λ a b → imp (mem Z a) (ex (and (mem (var 0) Z) (mem (var 0) b)))) (Cl-subst hY 0 Z) (Cl-subst hY 1 Z)

meet-inst : {Z Y : Tm} → Cl Z → Cl Y → (w : Tm) → inst (and (mem (var 0) Z) (mem (var 0) Y)) w ≡ and (mem w Z) (mem w Y)
meet-inst hZ hY w = cong₂ (λ a b → and (mem w a) (mem w b)) (Cl-subst hZ 0 w) (Cl-subst hY 0 w)

------------------------------------------------------------------------
-- One evaluation step inside a consistent fixed point (formulas explicit: P M is not injective)

module Steps (M : FixPt) where
  pmem : (b : Bool) (a : Tm) (φ : Fm) → P M b (mem a (abs φ)) → P M b (inst φ a)
  pmem true a φ = to (fix M true (mem a (abs φ)))
  pmem false a φ = to (fix M false (mem a (abs φ)))

  pnegT : (φ : Fm) → P M true (neg φ) → P M false φ
  pnegT φ = to (fix M true (neg φ))
  pnegF : (φ : Fm) → P M false (neg φ) → P M true φ
  pnegF φ = to (fix M false (neg φ))
  pandT : (φ ψ : Fm) → P M true (and φ ψ) → P M true φ × P M true ψ
  pandT φ ψ = to (fix M true (and φ ψ))
  pandF : (φ ψ : Fm) → P M false (and φ ψ) → P M false φ ⊎ P M false ψ
  pandF φ ψ = to (fix M false (and φ ψ))
  pallT : (φ : Fm) → P M true (all φ) → (c : Tm) → Cl c → P M true (inst φ c)
  pallT φ = to (fix M true (all φ))
  pallF : (φ : Fm) → P M false (all φ) → Σ Tm (λ c → Cl c × P M false (inst φ c))
  pallF φ = to (fix M false (all φ))

  pimpT : (φ ψ : Fm) → P M true (imp φ ψ) → P M false φ ⊎ P M true ψ
  pimpT φ ψ h with pandF φ (neg ψ) (pnegT (and φ (neg ψ)) h)
  ... | inl a = inl a
  ... | inr b = inr (pnegF ψ b)

  pimpF : (φ ψ : Fm) → P M false (imp φ ψ) → P M true φ × P M false ψ
  pimpF φ ψ h with pandT φ (neg ψ) (pnegF (and φ (neg ψ)) h)
  ... | a , b = a , pnegT ψ b

  pexT : (φ : Fm) → P M true (ex φ) → Σ Tm (λ c → Cl c × P M true (inst φ c))
  pexT φ h with pallF (neg φ) (pnegT (all (neg φ)) h)
  ... | c , hc , hn = c , hc , pnegF (inst φ c) hn

  pexF : (φ : Fm) → P M false (ex φ) → (c : Tm) → Cl c → P M false (inst φ c)
  pexF φ h c hc = pnegT (inst φ c) (pallT (neg φ) (pnegF (all (neg φ)) h) c hc)

  -- If X ∈ W holds, every closed Y makes X ∈ Y ∧ Desc Y false.
  inW-kills : {X : Tm} → Cl X → P M true (mem X W) → (Y : Tm) → Cl Y → P M false (mem X Y) ⊎ P M false (Desc Y)
  inW-kills {X} hX h Y hY =
    pandF (mem X Y) (Desc Y)
      (subst (P M false) (A1-inst hX Y)
        (pexF (A1 X) (pnegT (ex (A1 X)) (pmem true X WFb h)) Y hY))

open Steps

------------------------------------------------------------------------
-- W ∈ W

mirimanoff-paradox : Paradox (mem W W)
mirimanoff-paradox M true h with inW-kills M W-cl h S S-cl
... | inl hS = cons M true (mem W W) h (pmem M false W (mem x0 x0) hS)
... | inr hD with pallF M (DescB S) hD
...   | Z , hZ , hz with pimpF M (mem Z S) (ex (and (mem (var 0) Z) (mem (var 0) S))) hz
...     | hZS , hnx with pandF M (mem Z Z) (mem Z S)
                          (subst (P M false) (meet-inst hZ S-cl Z) (pexF M (and (mem (var 0) Z) (mem (var 0) S)) hnx Z hZ))
...       | inl h1 = cons M true (mem Z Z) (pmem M true Z (mem x0 x0) hZS) h1
...       | inr h2 = cons M true (mem Z Z) (pmem M true Z (mem x0 x0) hZS) (pmem M false Z (mem x0 x0) h2)
mirimanoff-paradox M false h with pexT M (A1 W) (pnegF M (ex (A1 W)) (pmem M false W WFb h))
... | Y , hY , hy with pandT M (mem W Y) (Desc Y) (subst (P M true) (A1-inst W-cl Y) hy)
...   | hWY , hD with pimpT M (mem W Y) (ex (and (mem (var 0) W) (mem (var 0) Y)))
                       (subst (P M true) (DescB-inst hY W) (pallT M (DescB Y) hD W W-cl))
...     | inl hF = cons M true (mem W Y) hWY hF
...     | inr hEx with pexT M (and (mem (var 0) W) (mem (var 0) Y)) hEx
...       | w , hw , hm with pandT M (mem w W) (mem w Y) (subst (P M true) (meet-inst W-cl hY w) hm)
...         | hwW , hwY with inW-kills M hw hwW Y hY
...           | inl h1 = cons M true (mem w Y) hwY h1
...           | inr h2 = cons M true (Desc Y) hD h2

------------------------------------------------------------------------
-- ∅ ∈ W — the concept is not alive on the naive layer

empty-in-W-paradox : Paradox (mem E0 W)
empty-in-W-paradox M true h with inW-kills M E0-cl h YR YR-cl
... | inl hY = russell-paradox M false (pmem M false E0 (mem R R) hY)
... | inr hD with pallF M (DescB YR) hD
...   | Z , _ , hz with pimpF M (mem Z YR) (ex (and (mem (var 0) Z) (mem (var 0) YR))) hz
...     | hZY , _ = russell-paradox M true (pmem M true Z (mem R R) hZY)
empty-in-W-paradox M false h with pexT M (A1 E0) (pnegF M (ex (A1 E0)) (pmem M false E0 WFb h))
... | Y , hY , hy with pandT M (mem E0 Y) (Desc Y) (subst (P M true) (A1-inst E0-cl Y) hy)
...   | hEY , hD with pimpT M (mem E0 Y) (ex (and (mem (var 0) E0) (mem (var 0) Y)))
                       (subst (P M true) (DescB-inst hY E0) (pallT M (DescB Y) hD E0 E0-cl))
...     | inl hF = cons M true (mem E0 Y) hEY hF
...     | inr hEx with pexT M (and (mem (var 0) E0) (mem (var 0) Y)) hEx
...       | w , _ , hm with pandT M (mem w E0) (mem w Y) (subst (P M true) (meet-inst E0-cl hY w) hm)
...         | hwE , _ = to (fix M false top) (pnegT M top (pmem M true w (neg top) hwE))

mirimanoff-summary : Paradox (mem W W) ×₁ Paradox (mem E0 W)
mirimanoff-summary = mirimanoff-paradox ,₁ empty-in-W-paradox
