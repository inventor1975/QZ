-- ZTL.ZJudge — the layers above the core judge add no verdict of their own. Twin of Logik2's ZJudge.lean (parts 1,
-- 2, 2b; 2026-11-28; the Lean file lives outside the ZTL tree until Logik1's commit, then lean/ZJudge.lean).
-- Part 1: the numeric sheet's decision (`znumjudge.judge_sheet_claim`) never GRANTS a settled disposition: a settled
--   one it reports is the core's own (sheet-no-gift); so EARNED / IF STABLE is true in every cleaning (sheet-sound).
-- Part 2: zfl.run's overrides of the numeric verdict: every T and every F stands on an instrument's certificate.
-- Part 2b: the same with a missing core verdict and the last rule "no letter + REFUTED → F".
-- Bridged to Python by work-l2/zjudge_bridge.py (400 claims, AGREES) and zfl_overrides_bridge.py (34, AGREES).
-- --safe --without-K, no postulates. Written with AI.
module ZTL.ZJudge where

open import Prelude.Base
open import ZTL.Values
open import ZTL.Formula
open import ZTL.ZRead

-- ═══ Part 1: the dispositions, the core's specification, the numeric sheet's decision ═══

data Disp : Set where
  earned refuted eis ris onCredit opn unj : Disp

-- what the CORE's disposition means (ZRead: earnedR / refutedR, stableT / stableF)
record CoreSpec (v : ℕ → V) (φ : Fm) (d : Disp) : Set where
  field
    c-earned  : d ≡ earned → earnedR v φ
    c-refuted : d ≡ refuted → refutedR v φ
    c-eis     : d ≡ eis → stableT v φ
    c-ris     : d ≡ ris → stableF v φ
open CoreSpec

settled : Disp → Bool
settled earned = true
settled refuted = true
settled eis = true
settled ris = true
settled onCredit = false
settled opn = false
settled unj = false

-- THE NUMERIC SHEET'S DECISION: a comparison read E makes the claim E; a comparison with no subject the outcome bears
-- on makes it E; a settled disposition becomes ON CREDIT when a bearing quantity rides on credit; otherwise the core's
sheetB : Bool → Bool → Bool → Disp → Disp
sheetB true _ _ _ = unj
sheetB false true _ _ = unj
sheetB false false true _ = onCredit
sheetB false false false c = c

sheet : Bool → Bool → Bool → Disp → Disp
sheet anyE noSub bearing core = sheetB anyE noSub (settled core && bearing) core

sheetB-no-gift : (a n c : Bool) (core d : Disp) → sheetB a n c core ≡ d → settled d ≡ true → d ≡ core
sheetB-no-gift true n c core .unj refl ()
sheetB-no-gift false true c core .unj refl ()
sheetB-no-gift false false true core .onCredit refl ()
sheetB-no-gift false false false core .core refl _ = refl

-- the sheet never GRANTS: a settled disposition it reports is the core's own
sheet-no-gift : {a n b : Bool} {core d : Disp} → sheet a n b core ≡ d → settled d ≡ true → d ≡ core
sheet-no-gift {a} {n} {b} {core} {d} h hd = sheetB-no-gift a n (settled core && b) core d h hd

-- THE SHEET IS SOUND, given only what the core's dispositions mean
sheet-sound : {v : ℕ → V} {φ : Fm} {a n b : Bool} {core : Disp} → CoreSpec v φ core →
  ((sheet a n b core ≡ earned → stableT v φ) × (sheet a n b core ≡ eis → stableT v φ)) ×
  ((sheet a n b core ≡ refuted → stableF v φ) × (sheet a n b core ≡ ris → stableF v φ))
sheet-sound {v} {φ} hS = ((λ h → earnedR-stable {v} {φ} (c-earned hS (sym (sheet-no-gift h refl)))) ,
                  (λ h → c-eis hS (sym (sheet-no-gift h refl)))) ,
                 ((λ h → refutedR-stable {v} {φ} (c-refuted hS (sym (sheet-no-gift h refl)))) ,
                  (λ h → c-ris hS (sym (sheet-no-gift h refl))))

-- IN THE WORLD: truth values agreeing with every mark make an EARNED sheet TRUE, a REFUTED one FALSE
sheet-world : {v : ℕ → V} {φ : Fm} {a n b : Bool} {core : Disp} → CoreSpec v φ core → {c : ℕ → Bool} → cleans v c →
  (sheet a n b core ≡ earned → clEval c φ ≡ true) × (sheet a n b core ≡ refuted → clEval c φ ≡ false)
sheet-world hS {c} hc = (λ h → fst (fst (sheet-sound hS)) h c hc) , (λ h → fst (snd (sheet-sound hS)) h c hc)

-- ═══ Part 2: zfl.run's overrides of the numeric verdict (zfl.py ~2608–2700) ═══

data Vd : Set where
  vt vf vz : Vd

data ImpD : Set where
  iopen iearned icredit iother : ImpD

data SysD : Set where
  srefuted searned scredit : SysD

implicitStep : Maybe ImpD → Vd → Vd
implicitStep nothing v = v
implicitStep (just iopen) _ = vz
implicitStep (just iearned) _ = vt
implicitStep (just icredit) _ = vt
implicitStep (just iother) v = v

systemStep : Maybe SysD → Vd → Vd
systemStep nothing v = v
systemStep (just srefuted) _ = vf
systemStep (just searned) _ = vt
systemStep (just scredit) _ = vt

regionStep : Bool → Vd → Vd
regionStep true _ = vf
regionStep false v = v

-- THE OVERRIDES, in zfl's order: the region filter, then the implicit answer, then the system answer
zflVerdict : Vd → Bool → Maybe ImpD → Maybe SysD → Vd
zflVerdict core er im sys = systemStep sys (implicitStep im (regionStep er core))

-- what each instrument's result certifies (abstract, given with the instance)
record Instruments : Set₁ where
  field
    coreT coreF rootsNone impExists sysExists sysNone : Set
open Instruments

record Agrees (I : Instruments) (core : Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) : Set where
  field
    a-core-t : core ≡ vt → coreT I
    a-core-f : core ≡ vf → coreF I
    a-region : er ≡ true → rootsNone I
    a-im-t  : (im ≡ just iearned) ⊎ (im ≡ just icredit) → impExists I
    a-sys-t  : (sys ≡ just searned) ⊎ (sys ≡ just scredit) → sysExists I
    a-sys-f  : sys ≡ just srefuted → sysNone I
open Agrees

-- NO T WITHOUT A CERTIFICATE
zfl-t-sound : (I : Instruments) (core : Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) → Agrees I core er im sys →
  zflVerdict core er im sys ≡ vt → coreT I ⊎ (impExists I ⊎ sysExists I)
zfl-t-sound I core er im (just srefuted) hA ()
zfl-t-sound I core er im (just searned) hA h = inr (inr (a-sys-t hA (inl refl)))
zfl-t-sound I core er im (just scredit) hA h = inr (inr (a-sys-t hA (inr refl)))
zfl-t-sound I core er (just iopen) nothing hA ()
zfl-t-sound I core er (just iearned) nothing hA h = inr (inl (a-im-t hA (inl refl)))
zfl-t-sound I core er (just icredit) nothing hA h = inr (inl (a-im-t hA (inr refl)))
zfl-t-sound I core true (just iother) nothing hA ()
zfl-t-sound I core false (just iother) nothing hA h = inl (a-core-t hA h)
zfl-t-sound I core true nothing nothing hA ()
zfl-t-sound I core false nothing nothing hA h = inl (a-core-t hA h)

-- NO F WITHOUT A CERTIFICATE
zfl-f-sound : (I : Instruments) (core : Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) → Agrees I core er im sys →
  zflVerdict core er im sys ≡ vf → coreF I ⊎ (rootsNone I ⊎ sysNone I)
zfl-f-sound I core er im (just srefuted) hA h = inr (inr (a-sys-f hA refl))
zfl-f-sound I core er im (just searned) hA ()
zfl-f-sound I core er im (just scredit) hA ()
zfl-f-sound I core er (just iopen) nothing hA ()
zfl-f-sound I core er (just iearned) nothing hA ()
zfl-f-sound I core er (just icredit) nothing hA ()
zfl-f-sound I core true (just iother) nothing hA h = inr (inl (a-region hA refl))
zfl-f-sound I core false (just iother) nothing hA h = inl (a-core-f hA h)
zfl-f-sound I core true nothing nothing hA h = inr (inl (a-region hA refl))
zfl-f-sound I core false nothing nothing hA h = inl (a-core-f hA h)

-- ═══ Part 2b: the verdict with no letter («REFUTED WITH NO LETTER», zfl.py, 29.09) ═══

regionStepO : Bool → Maybe Vd → Maybe Vd
regionStepO true _ = just vf
regionStepO false v = v

implicitStepO : Maybe ImpD → Maybe Vd → Maybe Vd
implicitStepO nothing v = v
implicitStepO (just iopen) _ = just vz
implicitStepO (just iearned) _ = just vt
implicitStepO (just icredit) _ = just vt
implicitStepO (just iother) v = v

systemStepO : Maybe SysD → Maybe Vd → Maybe Vd
systemStepO nothing v = v
systemStepO (just srefuted) _ = just vf
systemStepO (just searned) _ = just vt
systemStepO (just scredit) _ = just vt

letterStep : Maybe Vd → Bool → Maybe Vd
letterStep (just v) _ = just v
letterStep nothing true = just vf
letterStep nothing false = nothing

zflVerdictO : Maybe Vd → Bool → Maybe ImpD → Maybe SysD → Bool → Maybe Vd
zflVerdictO core er im sys rd = letterStep (systemStepO sys (implicitStepO im (regionStepO er core))) rd

-- on a lettered core it is zflVerdict exactly
zflO-some : (c : Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) (rd : Bool) →
  zflVerdictO (just c) er im sys rd ≡ just (zflVerdict c er im sys)
zflO-some c er im (just srefuted) rd = refl
zflO-some c er im (just searned) rd = refl
zflO-some c er im (just scredit) rd = refl
zflO-some c er (just iopen) nothing rd = refl
zflO-some c er (just iearned) nothing rd = refl
zflO-some c er (just icredit) nothing rd = refl
zflO-some c true (just iother) nothing rd = refl
zflO-some c false (just iother) nothing rd = refl
zflO-some c true nothing nothing rd = refl
zflO-some c false nothing nothing rd = refl

record AgreesO (I : Instruments) (P : Set) (core : Maybe Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) (rd : Bool) : Set where
  field
    o-core-t : core ≡ just vt → coreT I
    o-core-f : core ≡ just vf → coreF I
    o-region : er ≡ true → rootsNone I
    o-im-t  : (im ≡ just iearned) ⊎ (im ≡ just icredit) → impExists I
    o-sys-t  : (sys ≡ just searned) ⊎ (sys ≡ just scredit) → sysExists I
    o-sys-f  : sys ≡ just srefuted → sysNone I
    o-disp-f : rd ≡ true → P
open AgreesO

zflO-t-sound : (I : Instruments) (P : Set) (core : Maybe Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) (rd : Bool) →
  AgreesO I P core er im sys rd → zflVerdictO core er im sys rd ≡ just vt → coreT I ⊎ (impExists I ⊎ sysExists I)
zflO-t-sound I P core er im (just srefuted) rd hA ()
zflO-t-sound I P core er im (just searned) rd hA h = inr (inr (o-sys-t hA (inl refl)))
zflO-t-sound I P core er im (just scredit) rd hA h = inr (inr (o-sys-t hA (inr refl)))
zflO-t-sound I P core er (just iopen) nothing rd hA ()
zflO-t-sound I P core er (just iearned) nothing rd hA h = inr (inl (o-im-t hA (inl refl)))
zflO-t-sound I P core er (just icredit) nothing rd hA h = inr (inl (o-im-t hA (inr refl)))
zflO-t-sound I P core true (just iother) nothing rd hA ()
zflO-t-sound I P (just vt) false (just iother) nothing rd hA h = inl (o-core-t hA refl)
zflO-t-sound I P (just vf) false (just iother) nothing rd hA ()
zflO-t-sound I P (just vz) false (just iother) nothing rd hA ()
zflO-t-sound I P nothing false (just iother) nothing true hA ()
zflO-t-sound I P nothing false (just iother) nothing false hA ()
zflO-t-sound I P core true nothing nothing rd hA ()
zflO-t-sound I P (just vt) false nothing nothing rd hA h = inl (o-core-t hA refl)
zflO-t-sound I P (just vf) false nothing nothing rd hA ()
zflO-t-sound I P (just vz) false nothing nothing rd hA ()
zflO-t-sound I P nothing false nothing nothing true hA ()
zflO-t-sound I P nothing false nothing nothing false hA ()

zflO-f-sound : (I : Instruments) (P : Set) (core : Maybe Vd) (er : Bool) (im : Maybe ImpD) (sys : Maybe SysD) (rd : Bool) →
  AgreesO I P core er im sys rd → zflVerdictO core er im sys rd ≡ just vf → coreF I ⊎ (rootsNone I ⊎ (sysNone I ⊎ P))
zflO-f-sound I P core er im (just srefuted) rd hA h = inr (inr (inl (o-sys-f hA refl)))
zflO-f-sound I P core er im (just searned) rd hA ()
zflO-f-sound I P core er im (just scredit) rd hA ()
zflO-f-sound I P core er (just iopen) nothing rd hA ()
zflO-f-sound I P core er (just iearned) nothing rd hA ()
zflO-f-sound I P core er (just icredit) nothing rd hA ()
zflO-f-sound I P core true (just iother) nothing rd hA h = inr (inl (o-region hA refl))
zflO-f-sound I P (just vt) false (just iother) nothing rd hA ()
zflO-f-sound I P (just vf) false (just iother) nothing rd hA h = inl (o-core-f hA refl)
zflO-f-sound I P (just vz) false (just iother) nothing rd hA ()
zflO-f-sound I P nothing false (just iother) nothing true hA h = inr (inr (inr (o-disp-f hA refl)))
zflO-f-sound I P nothing false (just iother) nothing false hA ()
zflO-f-sound I P core true nothing nothing rd hA h = inr (inl (o-region hA refl))
zflO-f-sound I P (just vt) false nothing nothing rd hA ()
zflO-f-sound I P (just vf) false nothing nothing rd hA h = inl (o-core-f hA refl)
zflO-f-sound I P (just vz) false nothing nothing rd hA ()
zflO-f-sound I P nothing false nothing nothing true hA h = inr (inr (inr (o-disp-f hA refl)))
zflO-f-sound I P nothing false nothing nothing false hA ()
