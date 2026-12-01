import ZNet

/-!
# RatOF — the kernel's ordered field `ZNet.OF` is INHABITED, nontrivially: Lean core's `Rat`. Written with AI (Logik2).

Every theorem "for any `F : OF α`" (ZNet, ZRound, ZStability, ZHigham, ZChi, ZFloatPath, ZEnergy, ZHypercircle, QZ8)
was conditional on such a field existing; no instance was built (Logik1 found it, 2026-11-28; searched ZTL/ and QZ/).
`ratOF : OF Rat`, with `0 ≠ 1` (`ratOF_nontrivial`), decidable equality, and `MinMax`-style min/max.

AXIOM TIER, MEASURED: FULL — `[propext, Classical.choice, Quot.sound]`. Lean 4.29.1's own `Rat` lemmas carry all
three (`#print axioms Rat.add_comm`, MEASURED 2026-11-28). This instance shows the laws are SATISFIABLE by a real
field; it does not put the theorems that use it on the empty axiom list. A zero-axiom instance (canonical fractions
over VR's QExpr) is the next step.
It does NOT compute in the kernel (see the note at the end): examples by `decide` are refused.
-/

namespace RatOF
open ZNet

def rabs (a : Rat) : Rat := if 0 ≤ a then a else -a

theorem neg_nonneg_of {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by grind
theorem nonpos_of_neg {a : Rat} (h : 0 ≤ -a) : a ≤ 0 := by grind

def ratOF : OF Rat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  le := (· ≤ ·)
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  add_zero := Rat.add_zero
  add_neg := Rat.add_neg_cancel
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  mul_one := Rat.mul_one
  mul_zero := Rat.mul_zero
  mul_add := Rat.mul_add
  neg_mul := Rat.neg_mul
  neg_neg := Rat.neg_neg
  le_refl := fun _ => Rat.le_refl
  le_trans := Rat.le_trans
  add_le_add := fun h1 h2 => Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)
  mul_le_mul_left := fun hc h => Rat.mul_le_mul_of_nonneg_left h hc
  mul_nonneg := Rat.mul_nonneg
  sq_nonneg := fun a => by
    rcases @Rat.le_total 0 a with h | h
    · exact Rat.mul_nonneg h h
    · have e : a * a = (-a) * (-a) := by rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
      rw [e]; exact Rat.mul_nonneg (neg_nonneg_of h) (neg_nonneg_of h)
  nonpos_mul := fun {a b} ha hb => by
    have h := Rat.mul_nonneg (neg_nonneg_of ha) hb
    rw [Rat.neg_mul] at h
    exact nonpos_of_neg h
  le_of_double := fun {a b} h => by grind
  le_total := fun a b => @Rat.le_total a b
  le_antisymm := Rat.le_antisymm
  mul_eq_zero := fun h => Rat.mul_eq_zero.mp h
  abs := rabs
  abs_mul := fun a b => by
    unfold rabs
    rcases @Rat.le_total 0 a with ha | ha <;> rcases @Rat.le_total 0 b with hb | hb
    · have := Rat.mul_nonneg ha hb; simp [ha, hb, this]
    · by_cases hab : 0 ≤ a * b
      · have hn : a * b ≤ 0 := by have := Rat.mul_nonneg ha (neg_nonneg_of hb); rw [Rat.mul_neg] at this; exact nonpos_of_neg this
        have z : a * b = 0 := Rat.le_antisymm hn hab
        rcases Rat.mul_eq_zero.mp z with h0 | h0 <;> simp [h0]
      · by_cases hb0 : 0 ≤ b
        · have z : b = 0 := Rat.le_antisymm hb hb0
          simp [z] at hab
        · simp [ha, hab, hb0, Rat.mul_neg]
    · by_cases hab : 0 ≤ a * b
      · have hn : a * b ≤ 0 := by have := Rat.mul_nonneg (neg_nonneg_of ha) hb; rw [Rat.neg_mul] at this; exact nonpos_of_neg this
        have z : a * b = 0 := Rat.le_antisymm hn hab
        rcases Rat.mul_eq_zero.mp z with h0 | h0 <;> simp [h0]
      · by_cases ha0 : 0 ≤ a
        · have z : a = 0 := Rat.le_antisymm ha ha0
          simp [z] at hab
        · simp [hb, hab, ha0, Rat.neg_mul]
    · have hp : 0 ≤ a * b := by
        have := Rat.mul_nonneg (neg_nonneg_of ha) (neg_nonneg_of hb); rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at this
      by_cases ha0 : 0 ≤ a
      · have z : a = 0 := Rat.le_antisymm ha ha0; simp [z]
      · by_cases hb0 : 0 ≤ b
        · have z : b = 0 := Rat.le_antisymm hb hb0; simp [z]
        · simp [hp, ha0, hb0, Rat.neg_mul, Rat.mul_neg]
  abs_add := fun a b => by unfold rabs; split <;> split <;> split <;> grind
  abs_zero := by unfold rabs; simp
  abs_nonneg := fun a => by unfold rabs; split <;> grind
  abs_of_nonneg := fun {a} h => by unfold rabs; simp [h]
  abs_neg := fun a => by unfold rabs; split <;> split <;> grind

/-- NONTRIVIAL: zero ≠ one (the laws of `OF` alone admit a one-element type). -/
theorem ratOF_nontrivial : ratOF.zero ≠ ratOF.one := by decide

/-- Equality on the carrier is decidable (Lean's `=`; for computed examples). -/
instance : DecidableEq Rat := inferInstance

/-- min / max with the laws QZ8.MinMax asks for. -/
def rmn (x y : Rat) : Rat := if x ≤ y then x else y
def rmx (x y : Rat) : Rat := if x ≤ y then y else x
theorem le_mn {a x y : Rat} (h1 : a ≤ x) (h2 : a ≤ y) : a ≤ rmn x y := by unfold rmn; split <;> assumption
theorem mx_le {a x y : Rat} (h1 : x ≤ a) (h2 : y ≤ a) : rmx x y ≤ a := by unfold rmx; split <;> assumption

/-- The inverse, for Gram–Schmidt later (not a field of `OF`). -/
theorem mul_inv {a : Rat} (h : a ≠ 0) : a * a⁻¹ = 1 := Rat.mul_inv_cancel a h

/- DOES NOT COMPUTE IN THE KERNEL, MEASURED 2026-11-28: `example : ratOF.add (1/2) (ratOF.mul (1/3) (-3/4)) = 1/4 :=
by decide` is refused — reduction sticks in `Rat.add`'s normalisation (`Nat.gcd`, well-founded). `native_decide` would
add an axiom (`Lean.ofReduceBool`). So examples cannot be CHECKED BY COMPUTATION on this instance; the zero-axiom
canonical-fraction instance (next step) is meant to compute by structural recursion. -/

end RatOF

#print axioms RatOF.ratOF
#print axioms RatOF.ratOF_nontrivial
#print axioms RatOF.le_mn
#print axioms RatOF.mx_le
