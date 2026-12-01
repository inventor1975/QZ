-- VR.Numbers.ZExpIv — bounds of exp at a dyadic from its partial sums, and the interval readings of exp and ln.
-- Twin of ../ZTL/lean/ZExpIv.lean (2026-11-27). For d ≥ 0: n!·Tₙ(d) ≤ n!·eᵈ ≤ n!·Tₙ(d) + 2dⁿ when 2d ≤ n + 1
-- (ExpLaws.lo / hi); W n d = n!·Tₙ(d) is computed EXACTLY on dyadics, and the division by n! is a candidate, then
-- CHECKED (q·n! ≤ W, U·n! ≥ W + 2dⁿ, 2d ≤ n + 1, d ≥ 0). For d < 0: eᵈ = 1/e⁻ᵈ through the reciprocal interval. exp on
-- [l, h] is [low(l'), up(h')], l' ≤ l, h ≤ h' rounded first, by monotonicity. ln is read through exp: candidates
-- (untrusted), then CHECKED e^Lb ≤ l, h ≤ e^Ub, and reflection; three widths tried, as in Lean.
-- Every UNTRUSTED step is a PARAMETER (Prelude has no Nat division): the order ordN, the divisions divL / divU, the
-- reciprocal guesses g1 / g2, the coarse roundings rA / rB (with their soundness), the ln guess lnG. Lean's
-- ordN / divD / recipD / rdnA / rupA / lnGuess are one choice of them. --safe --without-K, no postulates. Written with AI.
module VR.Numbers.ZExpIv where

open import Prelude.Base
open import Prelude.Nat using (_+_; _*_; _≤_; subst)
open import Prelude.List
open import VR.Meta.CSRNorm using (CSR; envOf; atom; padd; pmul; pneg; pzero; pone)
open import VR.Meta.CRNorm
open import VR.Meta.OCRNorm
open import VR.Numbers.ZNumBin using (BZ; bz; D; dy; dadd; dmul; dneg; dle; and-split)
import VR.Numbers.ZNumBin as NB
import VR.Numbers.ZField as ZF
open import VR.Numbers.ZIv using (Iv)
import VR.Numbers.ZIv as ZI
open import VR.Numbers.ZAff using (isNeg; zeroD; oneD)
import VR.Numbers.ZAff as ZA
open import VR.Numbers.ZDivIv using (posX)
import VR.Numbers.ZDivIv as ZD
open import VR.Numbers.ZExpLaw using (fact)
import VR.Numbers.ZExpLaw as ZL

-- ── exact partial sums on dyadics ──
natD : ℕ → D
natD k = dy (bz k 0) 0

pwD : D → ℕ → D
pwD d zero = oneD
pwD d (suc n) = dmul d (pwD d n)

WD : D → ℕ → D
WD d zero = zeroD
WD d (suc n) = dmul (natD (suc n)) (dadd (WD d n) (pwD d n))

comb : Maybe Iv → Maybe Iv → Maybe Iv
comb nothing _ = nothing
comb (just _) nothing = nothing
comb (just a) (just b) = just (fst a , snd b)

orElse : Maybe Iv → Maybe Iv → Maybe Iv
orElse (just K) m = just K
orElse nothing m = m

orElse-sound : {K : Iv} (a b : Maybe Iv) → orElse a b ≡ just K → (a ≡ just K) ⊎ (b ≡ just K)
orElse-sound (just K') b h = inl h
orElse-sound nothing b h = inr h

tiny tiny20 tiny8 : D
tiny = dy (bz 1 0) 40
tiny20 = dy (bz 1 0) 20
tiny8 = dy (bz 1 0) 8

module Reading (ordN : D → ℕ) (divL divU : D → ℕ → D) (g1 g2 : D → D) (rA rB : D → D) (lnG : D → D) where
  open ZD.Reading g1 g2 using (ivInv)

  wD tD LqD UqD : D → D
  wD d = WD d (ordN d)
  tD d = dadd (wD d) (dmul (natD 2) (pwD d (ordN d)))
  LqD d = divL (wD d) (fact (ordN d))
  UqD d = divU (tD d) (fact (ordN d))

  -- every inequality the proof needs, CHECKED
  chkP : D → Bool
  chkP d = dle (dmul (LqD d) (natD (fact (ordN d)))) (wD d) && (dle (tD d) (dmul (UqD d) (natD (fact (ordN d)))) &&
           (dle (dadd d d) (natD (suc (ordN d))) && not (isNeg d)))

  -- [L, U] ∋ eᵈ for d ≥ 0, from the partial sums
  expPosB : D → Maybe Iv
  expPosB d = if chkP d then just (LqD d , UqD d) else nothing

  invB : Maybe Iv → Maybe Iv
  invB nothing = nothing
  invB (just B) = ivInv B

  -- [L, U] ∋ eᵈ for any dyadic; d < 0 through 1/e⁻ᵈ
  expAt : D → Maybe Iv
  expAt d = if isNeg d then invB (expPosB (dneg d)) else expPosB d

  -- exp on [l, h]
  ivExp : Iv → Maybe Iv
  ivExp I = comb (expAt (rA (fst I))) (expAt (rB (snd I)))

  lnH : D → D → Iv → Maybe Iv → Maybe Iv → Maybe Iv
  lnH Lb Ub I nothing m = nothing
  lnH Lb Ub I (just A) nothing = nothing
  lnH Lb Ub I (just A) (just B) = if dle (snd A) (fst I) && dle (snd I) (fst B) then just (Lb , Ub) else nothing

  -- ln on [l, h], l > 0, with candidates Lb, Ub (any — CHECKED: e^Lb ≤ l, h ≤ e^Ub)
  ivLnC : D → D → Iv → Maybe Iv
  ivLnC Lb Ub I = if posX (fst I) then lnH Lb Ub I (expAt Lb) (expAt Ub) else nothing

  ivLnW : D → Iv → Maybe Iv
  ivLnW w I = ivLnC (dadd (lnG (fst I)) (dneg w)) (dadd (lnG (snd I)) w) I

  -- the guess ∓ 2⁻⁴⁰ first; when the check refuses, ∓ 2⁻²⁰, then ∓ 2⁻⁸
  ivLn : Iv → Maybe Iv
  ivLn I = orElse (ivLnW tiny I) (orElse (ivLnW tiny20 I) (ivLnW tiny8 I))

nb-true : (b : Bool) → not b ≡ true → b ≡ false
nb-true false _ = refl
nb-true true ()

module _ {A : Set} (S : OCR A) (half : A) where
  open OCR S
  open CR cr using (csr)
  open CSR csr
  open CRN cr using (numeral; eq-of-normC)
  open OCRN S using (hypsOK; nonneg-numeral) renaming (le-of-cert to lin)

  module Sound (half-spec : r (add half half) one) (mul-nonneg : {a b : A} → le zer a → le zer b → le zer (mul a b))
               (LW : ZF.CFLaws S half)
               (ordN : D → ℕ) (divL divU : D → ℕ → D) (g1 g2 : D → D) (rA rB : D → D) (lnG : D → D)
               (ex : A → A) (H : ZL.Law.ExpLaws S half half-spec mul-nonneg LW ex) where
    open ZF.CFLaws LW
    open ZF.Field S half half-spec LW using (pos-one)
    open NB.Read S half half-spec mul-nonneg using (dv; dv-add; dv-mul; dv-neg; dle-sound; nI-mul)
    open ZI.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) using (Mem)
    open ZA.Sound S half half-spec mul-nonneg LW (λ d → d) (λ d → d) using (dv-zeroD; dv-oneD; dv-nonneg-of)
    open ZD.Sound S half half-spec mul-nonneg LW g1 g2 using (mem-inv)
    open ZL.Law S half half-spec mul-nonneg LW using (pw; W; ex-reflect)
    open ZL.Law.ExpLaws H
    open Reading ordN divL divU g1 g2 rA rB lnG

    E : List A → ℕ → A
    E = envOf zer

    dv-natD : (k : ℕ) → r (dv (natD k)) (numeral k)
    dv-natD k = eq-of-normC (E (numeral k ∷ [])) (pmul (padd (atom 0) (pneg pzero)) pone) (atom 0) refl

    dv-pwD : (d : D) (n : ℕ) → r (dv (pwD d n)) (pw (dv d) n)
    dv-pwD d zero = dv-oneD
    dv-pwD d (suc n) = r-trans (dv-mul d (pwD d n)) (mul-congr (r-refl _) (dv-pwD d n))

    dv-WD : (d : D) (n : ℕ) → r (dv (WD d n)) (W (dv d) n)
    dv-WD d zero = dv-zeroD
    dv-WD d (suc n) = r-trans (dv-mul (natD (suc n)) (dadd (WD d n) (pwD d n)))
      (mul-congr (dv-natD (suc n)) (r-trans (dv-add (WD d n) (pwD d n)) (add-congr (dv-WD d n) (dv-pwD d n))))

    pos-numeral-fact : (n : ℕ) → pos (numeral (fact n))
    pos-numeral-fact zero = pos-congr (eq-of-normC (E []) pone (padd pone pzero) refl) pos-one
    pos-numeral-fact (suc n) = pos-congr (r-symm (nI-mul (suc n) (fact n))) (pos-mul (pos-mono pos-one (lin (envOf zer (N ∷ [])) ((pzero , (atom 0)) ∷ []) (1 ∷ []) 0 0 pone (padd pone (atom 0)) ((nonneg-numeral n) , tt) refl)) (pos-numeral-fact n))
      where
      N = numeral n

    -- q·n! ≤ x ≤ n!·eᵃ, n! > 0: q ≤ eᵃ
    le-of-scaled : {q : D} {n : ℕ} {x a : A} → le (mul (dv q) (numeral (fact n))) x → le x (mul (numeral (fact n)) (ex a)) → le (dv q) (ex a)
    le-of-scaled {q} {n} {x} {a} hq hx = le-of-not-pos {Q} {e} (λ hp → pos-not-le (pos-mul hp (pos-numeral-fact n)) (lin (envOf zer (Q ∷ F ∷ x ∷ e ∷ [])) (((pmul (atom 0) (atom 1)) , (atom 2)) ∷ ((atom 2) , (pmul (atom 1) (atom 3))) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 0) (pneg (atom 3))) (atom 1)) pzero (hq , hx , tt) refl))
      where
      Q = dv q ; F = numeral (fact n) ; e = ex a

    -- n!·eᵃ ≤ x ≤ U·n!: eᵃ ≤ U
    ge-of-scaled : {u : D} {n : ℕ} {x a : A} → le x (mul (dv u) (numeral (fact n))) → le (mul (numeral (fact n)) (ex a)) x → le (ex a) (dv u)
    ge-of-scaled {u} {n} {x} {a} hU hx = le-of-not-pos {e} {U} (λ hp → pos-not-le (pos-mul hp (pos-numeral-fact n)) (lin (envOf zer (U ∷ F ∷ x ∷ e ∷ [])) (((atom 2) , (pmul (atom 0) (atom 1))) ∷ ((pmul (atom 1) (atom 3)) , (atom 2)) ∷ []) (1 ∷ 1 ∷ []) 0 0 (pmul (padd (atom 3) (pneg (atom 0))) (atom 1)) pzero (hU , hx , tt) refl))
      where
      U = dv u ; F = numeral (fact n) ; e = ex a

    -- ── bounds at a dyadic ──
    mem-chk : (d : D) → chkP d ≡ true → Mem (ex (dv d)) (LqD d , UqD d)
    mem-chk d hb = le-of-scaled {LqD d} {n} l1 lo' , ge-of-scaled {UqD d} {n} l2 hi'
      where
      n = ordN d
      s1 = and-split (dle (dmul (LqD d) (natD (fact n))) (wD d)) _ hb
      s2 = and-split (dle (tD d) (dmul (UqD d) (natD (fact n)))) _ (snd s1)
      s3 = and-split (dle (dadd d d) (natD (suc n))) _ (snd s2)
      d0 : le zer (dv d)
      d0 = dv-nonneg-of d (nb-true (isNeg d) (snd s3))
      eW = dv-WD d n
      eP = dv-pwD d n
      eF = dv-natD (fact n)
      l1 : le (mul (dv (LqD d)) (numeral (fact n))) (W (dv d) n)
      l1 = le-respects (r-trans (dv-mul (LqD d) (natD (fact n))) (mul-congr (r-refl _) eF)) eW
             (dle-sound {dmul (LqD d) (natD (fact n))} {wD d} (fst s1))
      lo' = lo n d d0
      et : r (dv (tD d)) (add (W (dv d) n) (mul (numeral 2) (pw (dv d) n)))
      et = r-trans (dv-add (wD d) (dmul (natD 2) (pwD d n)))
             (add-congr eW (r-trans (dv-mul (natD 2) (pwD d n)) (mul-congr (dv-natD 2) eP)))
      l2 : le (add (W (dv d) n) (mul (numeral 2) (pw (dv d) n))) (mul (dv (UqD d)) (numeral (fact n)))
      l2 = le-respects et (r-trans (dv-mul (UqD d) (natD (fact n))) (mul-congr (r-refl _) eF))
             (dle-sound {tD d} {dmul (UqD d) (natD (fact n))} (fst s2))
      l3 : le (add (dv d) (dv d)) (numeral (suc n))
      l3 = le-respects (dv-add d d) (dv-natD (suc n)) (dle-sound {dadd d d} {natD (suc n)} (fst s3))
      hi' = hi n d d0 l3

    mem-expPosB : (d : D) {K : Iv} → expPosB d ≡ just K → Mem (ex (dv d)) K
    mem-expPosB d {K} h = go (chkP d) refl h
      where
      go : (b : Bool) → b ≡ chkP d → (if b then just (LqD d , UqD d) else nothing) ≡ just K → Mem (ex (dv d)) K
      go true e h' = subst (Mem (ex (dv d))) (just-inj h') (mem-chk d (sym e))
      go false e ()

    mem-expAt : (d : D) {K : Iv} → expAt d ≡ just K → Mem (ex (dv d)) K
    mem-expAt d {K} h = go (isNeg d) h
      where
      one' : r (mul (ex (dv (dneg d))) (ex (dv d))) one
      one' = r-trans (r-trans (mul-congr (congr (dv-neg d)) (r-refl _)) (mul-comm _ _)) (recip d)
      go2 : (o : Maybe Iv) → o ≡ expPosB (dneg d) → invB o ≡ just K → Mem (ex (dv d)) K
      go2 nothing e ()
      go2 (just B) e h' = mem-inv {ex (dv (dneg d))} {ex (dv d)} {B} {K} (mem-expPosB (dneg d) (sym e)) h' one'
      go : (b : Bool) → (if b then invB (expPosB (dneg d)) else expPosB d) ≡ just K → Mem (ex (dv d)) K
      go true h' = go2 (expPosB (dneg d)) refl h'
      go false h' = mem-expPosB d h'

    -- ── ln, read through exp ──
    mem-lnH : {x v : A} (Lb Ub : D) {I K : Iv} → Mem x I → r (ex v) x → (mA mB : Maybe Iv) → mA ≡ expAt Lb → mB ≡ expAt Ub →
      lnH Lb Ub I mA mB ≡ just K → Mem v K
    mem-lnH Lb Ub hx hv nothing mB eA eB ()
    mem-lnH Lb Ub hx hv (just A') nothing eA eB ()
    mem-lnH {x} {v} Lb Ub {I} {K} hx hv (just A') (just B) eA eB h = go (dle (snd A') (fst I) && dle (snd I) (fst B)) refl h
      where
      mA = mem-expAt Lb (sym eA)
      mB = mem-expAt Ub (sym eB)
      hv1 : le (dv (fst I)) (ex v)
      hv1 = le-respects (r-refl _) (r-symm hv) (fst hx)
      hv2 : le (ex v) (dv (snd I))
      hv2 = le-respects (r-symm hv) (r-refl _) (snd hx)
      go : (b : Bool) → b ≡ (dle (snd A') (fst I) && dle (snd I) (fst B)) → (if b then just (Lb , Ub) else nothing) ≡ just K → Mem v K
      go false e ()
      go true e h' = subst (Mem v) (just-inj h')
        (ex-reflect H (le-trans (snd mA) (le-trans (dle-sound {snd A'} {fst I} (fst c)) hv1)) ,
         ex-reflect H (le-trans hv2 (le-trans (dle-sound {snd I} {fst B} (snd c)) (fst mB))))
        where
        c = and-split (dle (snd A') (fst I)) (dle (snd I) (fst B)) (sym e)

    mem-lnC : {x v : A} (Lb Ub : D) {I K : Iv} → Mem x I → r (ex v) x → ivLnC Lb Ub I ≡ just K → Mem v K
    mem-lnC {x} {v} Lb Ub {I} {K} hx hv h = go (posX (fst I)) h
      where
      go : (b : Bool) → (if b then lnH Lb Ub I (expAt Lb) (expAt Ub) else nothing) ≡ just K → Mem v K
      go true h' = mem-lnH {x} {v} Lb Ub {I} {K} hx hv (expAt Lb) (expAt Ub) refl refl h'
      go false ()

    -- v with eᵛ = x lies in the ln reading of any interval holding x
    mem-ln : {x v : A} {I K : Iv} → Mem x I → r (ex v) x → ivLn I ≡ just K → Mem v K
    mem-ln {x} {v} {I} {K} hx hv h = go1 (orElse-sound (ivLnW tiny I) (orElse (ivLnW tiny20 I) (ivLnW tiny8 I)) h)
      where
      at : (w : D) → ivLnW w I ≡ just K → Mem v K
      at w = mem-lnC {x} {v} (dadd (lnG (fst I)) (dneg w)) (dadd (lnG (snd I)) w) {I} {K} hx hv
      go2 : (ivLnW tiny20 I ≡ just K) ⊎ (ivLnW tiny8 I ≡ just K) → Mem v K
      go2 (inl h3) = at tiny20 h3
      go2 (inr h4) = at tiny8 h4
      go1 : (ivLnW tiny I ≡ just K) ⊎ (orElse (ivLnW tiny20 I) (ivLnW tiny8 I) ≡ just K) → Mem v K
      go1 (inl h1) = at tiny h1
      go1 (inr h2) = go2 (orElse-sound (ivLnW tiny20 I) (ivLnW tiny8 I) h2)

    module Rounding (rA-le : (d : D) → le (dv (rA d)) (dv d)) (le-rB : (d : D) → le (dv d) (dv (rB d))) where

      -- eˣ lies in the exp reading of any interval holding x
      mem-exp : {x : A} {I K : Iv} → Mem x I → ivExp I ≡ just K → Mem (ex x) K
      mem-exp {x} {I} {K} hx h = go (expAt (rA (fst I))) refl (expAt (rB (snd I))) refl h
        where
        go : (oA : Maybe Iv) → oA ≡ expAt (rA (fst I)) → (oB : Maybe Iv) → oB ≡ expAt (rB (snd I)) → comb oA oB ≡ just K → Mem (ex x) K
        go nothing eA oB eB ()
        go (just A') eA nothing eB ()
        go (just A') eA (just B) eB h' = subst (Mem (ex x)) (just-inj h')
          (le-trans (fst mA) (mono (le-trans (rA-le (fst I)) (fst hx))) , le-trans (mono (le-trans (snd hx) (le-rB (snd I)))) (snd mB))
          where
          mA = mem-expAt (rA (fst I)) (sym eA)
          mB = mem-expAt (rB (snd I)) (sym eB)

-- e¹ ∈ [5/2, 3] and e⁻¹ ∈ [1/4, 1/2] CHECKED (n = 4, table guesses); ln on [3/2, 2] ⊆ [0, 1] CHECKED; ln candidates
-- [1, 1] refused (e¹ ≤ 3/2 fails)
private
  half' one' two' three' fiveh quart : D
  half' = dy (bz 1 0) 1
  one' = dy (bz 1 0) 0
  two' = dy (bz 2 0) 0
  three' = dy (bz 3 0) 0
  fiveh = dy (bz 5 0) 1
  quart = dy (bz 1 0) 2
  module G = Reading (λ _ → 4) (λ w _ → if dle w (natD 30) then one' else fiveh) (λ t _ → if dle t (natD 30) then one' else three')
                     (λ _ → quart) (λ _ → half') (λ d → d) (λ d → d) (λ d → d)
  isJust : Maybe Iv → Bool
  isJust nothing = false
  isJust (just _) = true

example-exp1 : isJust (G.expAt one') ≡ true
example-exp1 = refl

example-expm1 : isJust (G.expAt (dneg one')) ≡ true
example-expm1 = refl

example-ln : isJust (G.ivLnC zeroD one' (dy (bz 3 0) 1 , two')) ≡ true
example-ln = refl

example-ln-refused : isJust (G.ivLnC one' one' (dy (bz 3 0) 1 , two')) ≡ false
example-ln-refused = refl
