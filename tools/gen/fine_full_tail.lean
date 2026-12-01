
/-! ### the box, its probabilities, the mixture -/

def mA (B : NS α) : Bool → α
  | false => B.mA0
  | true => B.mA1

def mB (B : NS α) : Bool → α
  | false => B.mB0
  | true => B.mB1

def eE (B : NS α) : Bool → Bool → α
  | false, false => B.e00
  | false, true => B.e01
  | true, false => B.e10
  | true, true => B.e11

/-- 4·P(a,b|x,y) = 1 + a·mA_x + b·mB_y + ab·E(x,y) (a, b as signs; x, y: false = 0, true = 1) -/
def qP (B : NS α) (x y a b : Bool) : α :=
  F.add (F.add (F.add F.one (F.mul (sg F a) (mA B x))) (F.mul (sg F b) (mB B y))) (F.mul (F.mul (sg F a) (sg F b)) (eE B x y))

/-- all sixteen probabilities are ≥ 0 -/
def Positive (B : NS α) : Prop := ∀ x y a b : Bool, F.le F.zero (qP F B x y a b)

/-- the correlator part of the box -/
def corr (B : NS α) : Box α := ⟨B.e00, B.e01, B.e10, B.e11⟩

def sixtyfour : α := F.mul (eight F) (eight F)

def ra0 (r : Reading) : α := sg F r.a0
def ra1 (r : Reading) : α := sg F r.a1
def rb0 (r : Reading) : α := sg F r.b0
def rb1 (r : Reading) : α := sg F r.b1

/-- m is a mixture of stable readings for B: weights ≥ 0, total 64, every moment 64 times B's -/
def IsMix (B : NS α) (m : List (α × Reading)) : Prop :=
  NonNeg F m ∧ tot F m = sixtyfour F ∧
  mixc F (ra0 F) m = F.mul (sixtyfour F) B.mA0 ∧ mixc F (ra1 F) m = F.mul (sixtyfour F) B.mA1 ∧
  mixc F (rb0 F) m = F.mul (sixtyfour F) B.mB0 ∧ mixc F (rb1 F) m = F.mul (sixtyfour F) B.mB1 ∧
  mixc F (c00 F) m = F.mul (sixtyfour F) B.e00 ∧ mixc F (c01 F) m = F.mul (sixtyfour F) B.e01 ∧
  mixc F (c10 F) m = F.mul (sixtyfour F) B.e10 ∧ mixc F (c11 F) m = F.mul (sixtyfour F) B.e11

/-! ### small facts of the order -/

theorem add_nonneg {x y : α} (hx : F.le F.zero x) (hy : F.le F.zero y) : F.le F.zero (F.add x y) := by
  have h := F.add_le_add hx hy
  rw [F.add_zero] at h
  exact h

theorem four_mul_nonneg {x : α} (h : F.le F.zero x) : F.le F.zero (F.mul (four F) x) := F.mul_nonneg (zero_le_four F) h

theorem two_mul_nonneg {x : α} (h : F.le F.zero x) : F.le F.zero (F.mul (two F) x) := F.mul_nonneg (zero_le_two F) h

theorem nonneg_of_eq {x z : α} (e : x = z) (h : F.le F.zero z) : F.le F.zero x := by
  rw [e]
  exact h

theorem sub_nonneg {a b : α} (h : F.le a b) : F.le F.zero (F.add b (F.neg a)) := by
  have h2 := F.add_le_add h (F.le_refl (F.neg a))
  rw [F.add_neg] at h2
  exact h2

theorem nonneg_lower {g U : α} (h : F.le (F.neg g) U) : F.le F.zero (F.add U g) := by
  have h2 := F.add_le_add h (F.le_refl g)
  rw [F.add_comm (F.neg g) g, F.add_neg] at h2
  exact h2

theorem nonneg_add_of_neg_le {x T : α} (h : F.le (F.neg x) T) : F.le F.zero (F.add x T) := by
  have h2 := F.add_le_add (F.le_refl x) h
  rw [F.add_neg] at h2
  exact h2

theorem le_of_sum {x y z : α} (e : F.add x y = z) (hz : F.le F.zero z) : F.le (F.neg x) y := by
  have h := F.add_le_add (F.le_refl (F.neg x)) hz
  rw [← e, F.add_zero (F.neg x), ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg, ZNet.zero_add F] at h
  exact h

theorem zero_of_sum {x y : α} (hx : F.le F.zero x) (hy : F.le F.zero y) (h : F.add x y = F.zero) :
    x = F.zero ∧ y = F.zero := by
  have h1 : F.le x F.zero := by
    have h3 := F.add_le_add (F.le_refl x) hy
    rw [F.add_zero x, h] at h3
    exact h3
  have h2 : F.le y F.zero := by
    have h3 := F.add_le_add hx (F.le_refl y)
    rw [ZNet.zero_add F y, h] at h3
    exact h3
  exact ⟨F.le_antisymm h1 hx, F.le_antisymm h2 hy⟩

theorem inv_nonneg (I : QZ12.Inv F) {x : α} (hx : F.le F.zero x) (hn : x ≠ F.zero) : F.le F.zero (I.inv x) := by
  cases F.le_total F.zero (I.inv x) with
  | inl h => exact h
  | inr h =>
    have h1 := F.mul_le_mul_left hx h
    rw [I.mul_inv hn, F.mul_zero] at h1
    have e : F.one = F.zero := F.le_antisymm h1 (zero_le_one F)
    have e2 : I.inv x = F.zero := by rw [← F.mul_one (I.inv x), e, F.mul_zero]
    rw [e2]
    exact F.le_refl _

/-! ### a value between all lower and all upper bounds (by the order's totality; no choice) -/

def AllBelow (x : α) : List α → Prop
  | [] => True
  | a :: l => F.le a x ∧ AllBelow x l

def AllAbove (x : α) : List α → Prop
  | [] => True
  | a :: l => F.le x a ∧ AllAbove x l

def SepL : List α → List α → Prop
  | [], _ => True
  | a :: L, Us => AllAbove F a Us ∧ SepL L Us

theorem below_mono {x y : α} (hxy : F.le x y) : ∀ L : List α, AllBelow F x L → AllBelow F y L
  | [], _ => trivial
  | _ :: l, h => ⟨F.le_trans h.1 hxy, below_mono hxy l h.2⟩

theorem sep_exists (Us : List α) : ∀ (a : α) (L : List α), SepL F (a :: L) Us →
    ∃ m, AllBelow F m (a :: L) ∧ AllAbove F m Us
  | a, [], h => ⟨a, ⟨F.le_refl a, trivial⟩, h.1⟩
  | a, b :: L, h => by
      obtain ⟨m, hb, hu⟩ := sep_exists Us b L h.2
      cases F.le_total a m with
      | inl hl => exact ⟨m, ⟨hl, hb⟩, hu⟩
      | inr hr => exact ⟨a, ⟨F.le_refl a, below_mono F hr (b :: L) hb⟩, h.1⟩

/-! ### the glued mixture -/

/-- R(0; a0,a1,b0): the triangle (A0, A1, B0) -/
def r0 (B : NS α) (U T0 : α) (a0 a1 b : Bool) : α := Rg F B.mA0 B.mA1 B.mB0 B.e00 B.e10 U T0 (sg F a0) (sg F a1) (sg F b)
/-- R(1; a0,a1,b1): the triangle (A0, A1, B1) -/
def r1 (B : NS α) (U T1 : α) (a0 a1 b : Bool) : α := Rg F B.mA0 B.mA1 B.mB1 B.e01 B.e11 U T1 (sg F a0) (sg F a1) (sg F b)
/-- rA(a0,a1): the chord, shared by both triangles -/
def rA (B : NS α) (U : α) (a0 a1 : Bool) : α := Ag F B.mA0 B.mA1 U (sg F a0) (sg F a1)

/-- the weight of a reading: R0 · R1 / rA (B0 and B1 independent given A0, A1) -/
def Wt (I : QZ12.Inv F) (B : NS α) (U T0 T1 : α) (a0 a1 b0 b1 : Bool) : α :=
  F.mul (F.mul (r0 F B U T0 a0 a1 b0) (r1 F B U T1 a0 a1 b1)) (I.inv (rA F B U a0 a1))

def wl (I : QZ12.Inv F) (B : NS α) (U T0 T1 : α) : List (α × Reading) := --@@WLIST@@

theorem sum0 (B : NS α) (U T0 : α) (a0 a1 : Bool) :
    F.add (r0 F B U T0 a0 a1 true) (r0 F B U T0 a0 a1 false) = F.mul (two F) (rA F B U a0 a1) :=
  sumb (QZ15.ofCR F) B.mA0 B.mA1 B.mB0 B.e00 B.e10 U T0 (sg F a0) (sg F a1)

theorem sum1 (B : NS α) (U T1 : α) (a0 a1 : Bool) :
    F.add (r1 F B U T1 a0 a1 true) (r1 F B U T1 a0 a1 false) = F.mul (two F) (rA F B U a0 a1) :=
  sumb (QZ15.ofCR F) B.mA0 B.mA1 B.mB1 B.e01 B.e11 U T1 (sg F a0) (sg F a1)

theorem rA_nonneg (B : NS α) (U T0 : α) (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (a0 a1 : Bool) :
    F.le F.zero (rA F B U a0 a1) := by
  have h := F.add_le_add (hr0 a0 a1 true) (hr0 a0 a1 false)
  rw [sum0 F B U T0 a0 a1, F.add_zero] at h
  have e : F.mul (two F) (rA F B U a0 a1) = F.add (rA F B U a0 a1) (rA F B U a0 a1) := two_x (QZ15.ofCR F) _
  rw [e] at h
  have h0 : F.add F.zero F.zero = F.zero := F.add_zero _
  exact F.le_of_double (by rw [h0]; exact h)

/-- where the chord has weight 0, so has each triangle's entry -/
theorem r0_zero (B : NS α) (U T0 : α) (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (a0 a1 b : Bool)
    (h0 : rA F B U a0 a1 = F.zero) : r0 F B U T0 a0 a1 b = F.zero := by
  have hs := sum0 F B U T0 a0 a1
  rw [h0, F.mul_zero] at hs
  have hz := zero_of_sum F (hr0 a0 a1 true) (hr0 a0 a1 false) hs
  cases b with
  | true => exact hz.1
  | false => exact hz.2

theorem r1_zero (B : NS α) (U T1 : α) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b)) (a0 a1 b : Bool)
    (h0 : rA F B U a0 a1 = F.zero) : r1 F B U T1 a0 a1 b = F.zero := by
  have hs := sum1 F B U T1 a0 a1
  rw [h0, F.mul_zero] at hs
  have hz := zero_of_sum F (hr1 a0 a1 true) (hr1 a0 a1 false) hs
  cases b with
  | true => exact hz.1
  | false => exact hz.2

/-- summing the weights over b1 gives back 2·R(0; a0,a1,b0) -/
theorem margb1 (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α) (U T0 T1 : α)
    (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b))
    (a0 a1 b0 : Bool) :
    F.add (Wt F I B U T0 T1 a0 a1 b0 true) (Wt F I B U T0 T1 a0 a1 b0 false) = F.mul (two F) (r0 F B U T0 a0 a1 b0) := by
  have e : F.add (Wt F I B U T0 T1 a0 a1 b0 true) (Wt F I B U T0 T1 a0 a1 b0 false) =
      F.mul (F.mul (r0 F B U T0 a0 a1 b0) (F.add (r1 F B U T1 a0 a1 true) (r1 F B U T1 a0 a1 false))) (I.inv (rA F B U a0 a1)) :=
    fac1 (QZ15.ofCR F) _ _ _ _
  rw [e, sum1 F B U T1 a0 a1]
  cases dz (rA F B U a0 a1) with
  | inl h0 =>
    rw [r0_zero F B U T0 hr0 a0 a1 b0 h0, h0]
    exact z1 (QZ15.ofCR F) _
  | inr hn =>
    have e2 : F.mul (F.mul (r0 F B U T0 a0 a1 b0) (F.mul (two F) (rA F B U a0 a1))) (I.inv (rA F B U a0 a1)) =
        F.mul (F.mul (two F) (r0 F B U T0 a0 a1 b0)) (F.mul (rA F B U a0 a1) (I.inv (rA F B U a0 a1))) :=
      assoc1 (QZ15.ofCR F) _ _ _
    rw [e2, I.mul_inv hn, F.mul_one]

/-- summing the weights over b0 gives back 2·R(1; a0,a1,b1) -/
theorem margb0 (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α) (U T0 T1 : α)
    (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b))
    (a0 a1 b1 : Bool) :
    F.add (Wt F I B U T0 T1 a0 a1 true b1) (Wt F I B U T0 T1 a0 a1 false b1) = F.mul (two F) (r1 F B U T1 a0 a1 b1) := by
  have e : F.add (Wt F I B U T0 T1 a0 a1 true b1) (Wt F I B U T0 T1 a0 a1 false b1) =
      F.mul (F.mul (F.add (r0 F B U T0 a0 a1 true) (r0 F B U T0 a0 a1 false)) (r1 F B U T1 a0 a1 b1)) (I.inv (rA F B U a0 a1)) :=
    fac0 (QZ15.ofCR F) _ _ _ _
  rw [e, sum0 F B U T0 a0 a1]
  cases dz (rA F B U a0 a1) with
  | inl h0 =>
    rw [r1_zero F B U T1 hr1 a0 a1 b1 h0, h0]
    exact z0 (QZ15.ofCR F) _
  | inr hn =>
    have e2 : F.mul (F.mul (F.mul (two F) (rA F B U a0 a1)) (r1 F B U T1 a0 a1 b1)) (I.inv (rA F B U a0 a1)) =
        F.mul (F.mul (two F) (r1 F B U T1 a0 a1 b1)) (F.mul (rA F B U a0 a1) (I.inv (rA F B U a0 a1))) :=
      assoc0 (QZ15.ofCR F) _ _ _
    rw [e2, I.mul_inv hn, F.mul_one]

theorem wt_nonneg (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α) (U T0 T1 : α)
    (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b))
    (a0 a1 b0 b1 : Bool) : F.le F.zero (Wt F I B U T0 T1 a0 a1 b0 b1) := by
  cases dz (rA F B U a0 a1) with
  | inl h0 =>
    have e : Wt F I B U T0 T1 a0 a1 b0 b1 = F.zero := by
      show F.mul (F.mul (r0 F B U T0 a0 a1 b0) (r1 F B U T1 a0 a1 b1)) (I.inv (rA F B U a0 a1)) = F.zero
      rw [r0_zero F B U T0 hr0 a0 a1 b0 h0]
      exact zw (QZ15.ofCR F) _ _
    rw [e]
    exact F.le_refl _
  | inr hn =>
    exact F.mul_nonneg (F.mul_nonneg (hr0 a0 a1 b0) (hr1 a0 a1 b1)) (inv_nonneg F I (rA_nonneg F B U T0 hr0 a0 a1) hn)

/-! ### the sixteen weights reproduce the box: total 64, each moment 64 times -/

--@@MOMENTS@@
theorem wl_mix (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α) (U T0 T1 : α)
    (hr0 : ∀ a0 a1 b, F.le F.zero (r0 F B U T0 a0 a1 b)) (hr1 : ∀ a0 a1 b, F.le F.zero (r1 F B U T1 a0 a1 b)) :
    IsMix F B (wl F I B U T0 T1) :=
  And.intro --@@NONNEG@@
    (And.intro (wl_tot F I dz B U T0 T1 hr0 hr1) (And.intro (wl_ra0 F I dz B U T0 T1 hr0 hr1)
    (And.intro (wl_ra1 F I dz B U T0 T1 hr0 hr1) (And.intro (wl_rb0 F I dz B U T0 T1 hr0 hr1)
    (And.intro (wl_rb1 F I dz B U T0 T1 hr0 hr1) (And.intro (wl_c00 F I dz B U T0 T1 hr0 hr1)
    (And.intro (wl_c01 F I dz B U T0 T1 hr0 hr1) (And.intro (wl_c10 F I dz B U T0 T1 hr0 hr1)
    (wl_c11 F I dz B U T0 T1 hr0 hr1)))))))))

/-! ### (⇐) the construction -/

/-- **(⇐)**: positivity and the eight CHSH give a mixture of stable readings — built, not searched -/
theorem mixture_of_pos (I : QZ12.Inv F) (dz : ∀ x : α, x = F.zero ∨ x ≠ F.zero) (B : NS α)
    (hp : Positive F B) (hc : CHSH F (corr B)) : ∃ m, IsMix F B m := by
  have hc' : F.le (F.add (F.add B.e00 B.e01) (F.add B.e10 (F.neg B.e11))) (two F) ∧
      F.le (F.add (F.add B.e00 B.e01) (F.add (F.neg B.e10) B.e11)) (two F) ∧
      F.le (F.add (F.add B.e00 (F.neg B.e01)) (F.add B.e10 B.e11)) (two F) ∧
      F.le (F.add (F.add (F.neg B.e00) B.e01) (F.add B.e10 B.e11)) (two F) ∧
      F.le (F.add (F.add (F.neg B.e00) (F.neg B.e01)) (F.add (F.neg B.e10) B.e11)) (two F) ∧
      F.le (F.add (F.add (F.neg B.e00) (F.neg B.e01)) (F.add B.e10 (F.neg B.e11))) (two F) ∧
      F.le (F.add (F.add (F.neg B.e00) B.e01) (F.add (F.neg B.e10) (F.neg B.e11))) (two F) ∧
      F.le (F.add (F.add B.e00 (F.neg B.e01)) (F.add (F.neg B.e10) (F.neg B.e11))) (two F) := hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hc'
  have k1 := sub_nonneg F c1
  have k2 := sub_nonneg F c2
  have k3 := sub_nonneg F c3
  have k4 := sub_nonneg F c4
  have k5 := sub_nonneg F c5
  have k6 := sub_nonneg F c6
  have k7 := sub_nonneg F c7
  have k8 := sub_nonneg F c8
--@@PROOF@@

/-! ### (⇒) a mixture of stable readings is positive and obeys CHSH -/

def Ax : Bool → Reading → α
  | false => ra0 F
  | true => ra1 F

def By : Bool → Reading → α
  | false => rb0 F
  | true => rb1 F

/-- 4·P(a,b|x,y) of one stable reading -/
def Lq (x y a b : Bool) (r : Reading) : α :=
  F.add (F.add (F.add F.one (F.mul (sg F a) (Ax F x r))) (F.mul (sg F b) (By F y r)))
    (F.mul (F.mul (sg F a) (sg F b)) (F.mul (Ax F x r) (By F y r)))

theorem mixc_Lq (x y a b : Bool) : ∀ m : List (α × Reading),
    mixc F (Lq F x y a b) m = F.add (F.add (F.add (tot F m) (F.mul (sg F a) (mixc F (Ax F x) m)))
      (F.mul (sg F b) (mixc F (By F y) m))) (F.mul (F.mul (sg F a) (sg F b)) (mixc F (fun r => F.mul (Ax F x r) (By F y r)) m))
  | [] => lnil (QZ15.ofCR F) (sg F a) (sg F b)
  | (w, r) :: m => by
      show F.add (F.mul w (Lq F x y a b r)) (mixc F (Lq F x y a b) m) =
        F.add (F.add (F.add (F.add w (tot F m)) (F.mul (sg F a) (F.add (F.mul w (Ax F x r)) (mixc F (Ax F x) m))))
          (F.mul (sg F b) (F.add (F.mul w (By F y r)) (mixc F (By F y) m))))
          (F.mul (F.mul (sg F a) (sg F b)) (F.add (F.mul w (F.mul (Ax F x r) (By F y r))) (mixc F (fun r => F.mul (Ax F x r) (By F y r)) m)))
      rw [mixc_Lq x y a b m]
      exact lstep (QZ15.ofCR F) w (sg F a) (sg F b) (Ax F x r) (By F y r) (tot F m) _ _ _

theorem one_add_sg (s t : Bool) : F.le F.zero (F.add F.one (F.mul (sg F s) (sg F t))) := by
  cases s <;> cases t
  · exact nonneg_of_eq F (oas_FF (QZ15.ofCR F)) (zero_le_two F)
  · exact nonneg_of_eq F (oas_FT (QZ15.ofCR F)) (F.le_refl _)
  · exact nonneg_of_eq F (oas_TF (QZ15.ofCR F)) (F.le_refl _)
  · exact nonneg_of_eq F (oas_TT (QZ15.ofCR F)) (zero_le_two F)

theorem Ax_sg (x : Bool) (r : Reading) : ∃ s, Ax F x r = sg F s := by
  cases x
  · exact ⟨r.a0, rfl⟩
  · exact ⟨r.a1, rfl⟩

theorem By_sg (y : Bool) (r : Reading) : ∃ s, By F y r = sg F s := by
  cases y
  · exact ⟨r.b0, rfl⟩
  · exact ⟨r.b1, rfl⟩

theorem Lq_nonneg (x y a b : Bool) (r : Reading) : F.le F.zero (Lq F x y a b r) := by
  obtain ⟨s, hs⟩ := Ax_sg F x r
  obtain ⟨t, ht⟩ := By_sg F y r
  have e : Lq F x y a b r = F.mul (F.add F.one (F.mul (sg F a) (sg F s))) (F.add F.one (F.mul (sg F b) (sg F t))) := by
    unfold Lq
    rw [hs, ht]
    exact factor (QZ15.ofCR F) _ _ _ _
  rw [e]
  exact F.mul_nonneg (one_add_sg F a s) (one_add_sg F b t)

theorem mixc_nonneg (c : Reading → α) (hc : ∀ r, F.le F.zero (c r)) : ∀ m, NonNeg F m → F.le F.zero (mixc F c m)
  | [], _ => F.le_refl _
  | (w, r) :: m, h => by
      have h2 := F.add_le_add (F.mul_nonneg h.1 (hc r)) (mixc_nonneg c hc m h.2)
      rw [F.add_zero] at h2
      exact h2

theorem nonneg_of_64 {x : α} (h : F.le F.zero (F.mul (sixtyfour F) x)) : F.le F.zero x := by
  have e : F.mul (sixtyfour F) x = F.mul (eight F) (F.mul (eight F) x) := F.mul_assoc _ _ _
  rw [e] at h
  have h1 : F.le (F.mul (eight F) F.zero) (F.mul (eight F) (F.mul (eight F) x)) := by
    rw [F.mul_zero]
    exact h
  have h2 : F.le (F.mul (eight F) F.zero) (F.mul (eight F) x) := by
    rw [F.mul_zero]
    exact le_of_eight F h1
  exact le_of_eight F h2

/-- **(⇒), positivity**: 64·q = Σ w·q(reading) and each q(reading) = (1 + a·A)(1 + b·B) ≥ 0 -/
theorem pos_of_mix (B : NS α) (m : List (α × Reading)) (h : IsMix F B m) : Positive F B := by
  obtain ⟨hnn, ht, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  intro x y a b
  have hA : mixc F (Ax F x) m = F.mul (sixtyfour F) (mA B x) := by
    cases x
    · exact h0
    · exact h1
  have hB : mixc F (By F y) m = F.mul (sixtyfour F) (mB B y) := by
    cases y
    · exact h2
    · exact h3
  have hE : mixc F (fun r => F.mul (Ax F x r) (By F y r)) m = F.mul (sixtyfour F) (eE B x y) := by
    cases x <;> cases y
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  have hL := mixc_nonneg F (Lq F x y a b) (Lq_nonneg F x y a b) m hnn
  rw [mixc_Lq F x y a b m, ht, hA, hB, hE] at hL
  have e : F.add (F.add (F.add (sixtyfour F) (F.mul (sg F a) (F.mul (sixtyfour F) (mA B x))))
      (F.mul (sg F b) (F.mul (sixtyfour F) (mB B y)))) (F.mul (F.mul (sg F a) (sg F b)) (F.mul (sixtyfour F) (eE B x y)))
      = F.mul (sixtyfour F) (qP F B x y a b) :=
    pos64 (QZ15.ofCR F) (sg F a) (sg F b) (mA B x) (mB B y) (eE B x y)
  rw [e] at hL
  exact nonneg_of_64 F hL

/-- **(⇒), CHSH**: the correlator part is 1/64 of a mixture; ZFine's correlator form does the rest -/
theorem chsh_of_mix (B : NS α) (m : List (α × Reading)) (h : IsMix F B m) : CHSH F (corr B) := by
  obtain ⟨hnn, ht, -, -, -, -, h00, h01, h10, h11⟩ := h
  have hl := local_of_mixture F m hnn
  rw [ht] at hl
  have e8 : ∀ z : α, F.mul (sixtyfour F) z = F.mul (eight F) (F.mul (eight F) z) := fun z => F.mul_assoc _ _ _
  have a1 : absSum F (mix F m) = absSum F ⟨F.mul (eight F) (F.mul (eight F) B.e00), F.mul (eight F) (F.mul (eight F) B.e01),
      F.mul (eight F) (F.mul (eight F) B.e10), F.mul (eight F) (F.mul (eight F) B.e11)⟩ := by
    show F.add (F.add (F.abs (d1 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))) (F.abs (d2 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))) (F.add (F.abs (d3 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m))) (F.abs (d4 F (mixc F (c00 F) m) (mixc F (c01 F) m) (mixc F (c10 F) m) (mixc F (c11 F) m)))) = _
    rw [h00, h01, h10, h11, e8 B.e00, e8 B.e01, e8 B.e10, e8 B.e11]
    rfl
  have a2 : absSum F ⟨F.mul (eight F) (F.mul (eight F) B.e00), F.mul (eight F) (F.mul (eight F) B.e01),
      F.mul (eight F) (F.mul (eight F) B.e10), F.mul (eight F) (F.mul (eight F) B.e11)⟩ =
      F.mul (eight F) (absSum F ⟨F.mul (eight F) B.e00, F.mul (eight F) B.e01, F.mul (eight F) B.e10, F.mul (eight F) B.e11⟩) :=
    scale8 F ⟨F.mul (eight F) B.e00, F.mul (eight F) B.e01, F.mul (eight F) B.e10, F.mul (eight F) B.e11⟩
  have a3 : absSum F ⟨F.mul (eight F) B.e00, F.mul (eight F) B.e01, F.mul (eight F) B.e10, F.mul (eight F) B.e11⟩ =
      F.mul (eight F) (absSum F (corr B)) := scale8 F (corr B)
  rw [a1, a2, a3] at hl
  have e4 : F.mul (four F) (sixtyfour F) = F.mul (eight F) (F.mul (eight F) (four F)) := c464 (QZ15.ofCR F)
  rw [e4] at hl
  have hloc : Local F (corr B) := le_of_eight F (le_of_eight F hl)
  exact ((local_iff_chsh F (corr B)).mp hloc).2

/-- the zero test of `QZ12.Inv` as a disjunction -/
theorem zt (I : QZ12.Inv F) (x : α) : x = F.zero ∨ x ≠ F.zero :=
  match I.dec x with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-- **Fine's theorem, with marginals, read in ZTL**: a no-signalling box is a mixture of stable readings if and only
if its sixteen probabilities are ≥ 0 and it obeys the eight CHSH inequalities -/
theorem fine_full (I : QZ12.Inv F) (B : NS α) :
    (∃ m, IsMix F B m) ↔ Positive F B ∧ CHSH F (corr B) :=
  ⟨fun ⟨m, h⟩ => ⟨pos_of_mix F B m h, chsh_of_mix F B m h⟩, fun ⟨hp, hc⟩ => mixture_of_pos F I (zt F I) B hp hc⟩

/-- the hypotheses are met: over the kernel's rationals (`QOF.qOF`, with `QZ13.qInv`) the theorem holds as stated -/
theorem fine_full_Q (B : NS QOF.QC) :
    (∃ m, IsMix QOF.qOF B m) ↔ Positive QOF.qOF B ∧ CHSH QOF.qOF (corr B) :=
  fine_full QOF.qOF QZ13.qInv B

end ZFineFull

#print axioms ZFineFull.fine_full
#print axioms ZFineFull.fine_full_Q
