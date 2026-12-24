import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1.R1.H3: hypothesis H3 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H3.R1.H1.R1
-- Credit: @wojcik-kacper

namespace OMABSDDescent

open WeierstrassCurve

-- ---------------------------------------------------------------------------
-- Section 1: Elliptic curves y^2 = x^3 + a x^2 + b x over Q
-- ---------------------------------------------------------------------------

abbrev EC (a b : ℤ) : WeierstrassCurve.Affine ℚ :=
  ⟨0, (a : ℚ), 0, (b : ℚ), 0⟩

lemma EC_Δ (a b : ℤ) :
    (EC a b).Δ = 16 * (b : ℚ) ^ 2 * ((a : ℚ) ^ 2 - 4 * (b : ℚ)) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma EC_isElliptic (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, EC_Δ]
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ht' : (a : ℚ) ^ 2 - 4 * (b : ℚ) ≠ 0 := by exact_mod_cast ht
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb')) ht'

lemma dual_disc_ne (a b : ℤ) (hb : b ≠ 0) :
    (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) ≠ 0 := by
  have h : (-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b) = 16 * b := by ring
  rw [h]
  exact mul_ne_zero (by norm_num) hb

lemma EC_equation_iff (a b : ℤ) (x y : ℚ) :
    (EC a b).Equation x y ↔ y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x := by
  rw [Affine.equation_iff]
  ring_nf

lemma EC_nonsingular_iff (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) (x y : ℚ) :
    (EC a b).Nonsingular x y ↔ y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x := by
  have : (EC a b).IsElliptic := EC_isElliptic a b hb ht
  rw [← Affine.equation_iff_nonsingular, EC_equation_iff]

lemma EC_negY (a b : ℤ) (x y : ℚ) : (EC a b).negY x y = -y := by
  simp only [Affine.negY]
  ring

lemma EC_ns0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC a b).Nonsingular 0 0 := by
  rw [EC_nonsingular_iff a b hb ht]
  ring

def T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) : (EC a b).Point :=
  Affine.Point.some 0 0 (EC_ns0 a b hb ht)

lemma T0_ne_zero (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    T0 a b hb ht ≠ 0 :=
  Affine.Point.some_ne_zero _

lemma neg_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    -T0 a b hb ht = T0 a b hb ht := by
  simp only [T0, Affine.Point.neg_some, EC_negY, neg_zero]

lemma T0_add_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    T0 a b hb ht + T0 a b hb ht = 0 := by
  let _ := EC_isElliptic a b hb ht
  exact Affine.Point.add_self_of_Y_eq (by rw [EC_negY, neg_zero])

lemma EC_eq_T0_of_X_zero (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x = 0) :
    Affine.Point.some x y h = T0 a b hb ht := by
  subst hx
  have hy2 : y ^ 2 = 0 := by
    rw [EC_nonsingular_iff a b hb ht] at h
    simpa using h
  have hy : y = 0 := (pow_eq_zero_iff (by norm_num)).mp hy2
  subst hy
  rfl

lemma EC_ns_trans (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    (EC a b).Nonsingular ((b : ℚ) / x) (-(b : ℚ) * y / x ^ 2) := by
  rw [EC_nonsingular_iff a b hb ht] at h ⊢
  field_simp
  rw [h]
  ring

lemma T0_add_some (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    T0 a b hb ht + Affine.Point.some x y h =
      Affine.Point.some ((b : ℚ) / x) (-(b : ℚ) * y / x ^ 2) (EC_ns_trans a b hb ht h hx) := by
  let _ := EC_isElliptic a b hb ht
  rw [T0, Affine.Point.add_of_X_ne (Ne.symm hx)]
  have hslope : (EC a b).slope 0 x 0 y = y / x := by
    rw [Affine.slope_of_X_ne (Ne.symm hx)]
    field_simp
    ring
  have hX : (EC a b).addX 0 x ((EC a b).slope 0 x 0 y) = (b : ℚ) / x := by
    rw [hslope, Affine.addX]
    rw [EC_nonsingular_iff a b hb ht] at h
    change (y / x) ^ 2 + 0 * (y / x) - (a : ℚ) - 0 - x = (b : ℚ) / x
    field_simp
    linear_combination h
  have hY : (EC a b).addY 0 x 0 ((EC a b).slope 0 x 0 y) = -(b : ℚ) * y / x ^ 2 := by
    rw [Affine.addY, EC_negY, Affine.negAddY, hX, hslope]
    field_simp
    ring
  exact (Affine.Point.some.injEq ..).mpr ⟨hX, hY⟩

lemma some_add_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    Affine.Point.some x y h + T0 a b hb ht =
      Affine.Point.some ((b : ℚ) / x) (-(b : ℚ) * y / x ^ 2) (EC_ns_trans a b hb ht h hx) := by
  let _ := EC_isElliptic a b hb ht
  rw [add_comm]
  exact T0_add_some a b hb ht h hx

lemma EC_slope_X_ne (a b : ℤ) {x₁ x₂ y₁ y₂ : ℚ} (hx : x₁ ≠ x₂) :
    (EC a b).slope x₁ x₂ y₁ y₂ = (y₁ - y₂) / (x₁ - x₂) :=
  Affine.slope_of_X_ne hx

lemma EC_slope_self (a b : ℤ) {x y : ℚ} (hy : y ≠ 0) :
    (EC a b).slope x x y y = (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y) := by
  have hy' : y ≠ (EC a b).negY x y := by
    rw [EC_negY]; intro h; apply hy; linarith
  rw [Affine.slope_of_Y_ne rfl hy', EC_negY]
  change (3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ) - 0 * y) / (y - -y) = _
  ring

lemma EC_addX_self (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hy : y ≠ 0) :
    (EC a b).addX x x ((EC a b).slope x x y y) = (x ^ 2 - (b : ℚ)) ^ 2 / (4 * y ^ 2) := by
  rw [EC_slope_self a b hy, Affine.addX]
  rw [EC_nonsingular_iff a b hb ht] at h
  change ((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y)) ^ 2 +
      0 * ((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) / (2 * y)) - (a : ℚ) - x - x = _
  field_simp
  rw [h]
  ring

lemma EC_addY_self (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hy : y ≠ 0) :
    (EC a b).addY x x y ((EC a b).slope x x y y) =
      -((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) *
          ((x ^ 2 - (b : ℚ)) ^ 2 / (4 * y ^ 2) - x)) / (2 * y) - y := by
  rw [Affine.addY, EC_negY, Affine.negAddY, EC_addX_self a b hb ht h hy, EC_slope_self a b hy]
  ring

-- ---------------------------------------------------------------------------
-- Section 2: Variable change AddEquiv over Q
-- ---------------------------------------------------------------------------

def vcX (C : VariableChange ℚ) (x : ℚ) : ℚ := (C.u : ℚ) ^ 2 * x + C.r

def vcY (C : VariableChange ℚ) (x y : ℚ) : ℚ :=
  (C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t

lemma vcX_inv (C : VariableChange ℚ) (x : ℚ) : vcX C (vcX C⁻¹ x) = x := by
  simp only [vcX, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

lemma vcY_inv (C : VariableChange ℚ) (x y : ℚ) :
    vcY C (vcX C⁻¹ x) (vcY C⁻¹ x y) = y := by
  simp only [vcX, vcY, VariableChange.inv_def, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

lemma vcX_inv' (C : VariableChange ℚ) (x : ℚ) : vcX C⁻¹ (vcX C x) = x := by
  simpa using vcX_inv C⁻¹ x

lemma vcY_inv' (C : VariableChange ℚ) (x y : ℚ) :
    vcY C⁻¹ (vcX C x) (vcY C x y) = y := by
  simpa using vcY_inv C⁻¹ x y

lemma vcX_inj (C : VariableChange ℚ) {x₁ x₂ : ℚ} : vcX C x₁ = vcX C x₂ ↔ x₁ = x₂ := by
  simp only [vcX, add_left_inj]
  exact mul_right_inj' (pow_ne_zero 2 C.u.ne_zero)

lemma vcY_inj (C : VariableChange ℚ) (x : ℚ) {y₁ y₂ : ℚ} :
    vcY C x y₁ = vcY C x y₂ ↔ y₁ = y₂ := by
  simp only [vcY, add_left_inj]
  exact mul_right_inj' (pow_ne_zero 3 C.u.ne_zero)

lemma vc_equation_iff (C : VariableChange ℚ) (W : Affine ℚ) (x y : ℚ) :
    W.Equation (vcX C x) (vcY C x y) ↔ (C • W).Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  simp only [vcX, vcY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  have hid :
      ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : ℚ) ^ 2 * x + C.r) *
          ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : ℚ) ^ 3 * y + (C.u : ℚ) ^ 2 * C.s * x + C.t) -
        (((C.u : ℚ) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : ℚ) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : ℚ) ^ 2 * x + C.r) + W.a₆) =
      (C.u : ℚ) ^ 6 *
        (y ^ 2 + (C.u : ℚ)⁻¹ * (W.a₁ + 2 * C.s) * x * y +
          (C.u : ℚ)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) * y -
          (x ^ 3 + (C.u : ℚ)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) * x ^ 2 +
            (C.u : ℚ)⁻¹ ^ 4 *
              (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ - (C.t + C.r * C.s) * W.a₁ +
                3 * C.r ^ 2 - 2 * C.s * C.t) * x +
            (C.u : ℚ)⁻¹ ^ 6 *
              (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 - C.t * W.a₃ -
                C.t ^ 2 - C.r * C.t * W.a₁))) := by
    field_simp
    ring
  rw [hid]
  exact mul_eq_zero_iff_left (pow_ne_zero 6 hu)

lemma vc_nonsingular_iff (C : VariableChange ℚ) (W : Affine ℚ) [W.IsElliptic] (x y : ℚ) :
    W.Nonsingular (vcX C x) (vcY C x y) ↔ (C • W).Nonsingular x y := by
  rw [← Affine.equation_iff_nonsingular, ← Affine.equation_iff_nonsingular, vc_equation_iff]

lemma vc_negY (C : VariableChange ℚ) (W : Affine ℚ) (x y : ℚ) :
    vcY C x ((C • W).negY x y) = W.negY (vcX C x) (vcY C x y) := by
  simp only [vcX, vcY, Affine.negY, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

lemma vc_slope (C : VariableChange ℚ) (W : Affine ℚ) {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : (C • W).Equation x₁ y₁) (h₂ : (C • W).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).negY x₂ y₂)) :
    W.slope (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) (vcY C x₂ y₂) =
      (C.u : ℚ) * (C • W).slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy_eq : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy_eq
    have hy' : vcY C x₁ y₁ ≠ W.negY (vcX C x₁) (vcY C x₁ y₁) := by
      intro h; apply hy; rw [← vc_negY] at h; exact (vcY_inj C x₁).mp h
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy]
    set D : ℚ := y₁ - (C • W).negY x₁ y₁
    have hD : D ≠ 0 := sub_ne_zero.mpr hy
    have hD' : vcY C x₁ y₁ - W.negY (vcX C x₁) (vcY C x₁ y₁) = (C.u : ℚ) ^ 3 * D := by
      rw [← vc_negY]
      dsimp only [D, vcY]
      ring
    rw [hD', div_eq_iff (mul_ne_zero (pow_ne_zero 3 hu) hD)]
    have hmul : (C.u : ℚ) * ((3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) / D) *
        ((C.u : ℚ) ^ 3 * D) =
        (C.u : ℚ) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) := by
      field_simp
    rw [add_mul, hmul]
    dsimp only [D, vcX, vcY, Affine.negY]
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hx' : vcX C x₁ ≠ vcX C x₂ := fun h => hx ((vcX_inj C).mp h)
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hdx' : vcX C x₁ - vcX C x₂ = (C.u : ℚ) ^ 2 * (x₁ - x₂) := by
      simp only [vcX]; ring
    have hdy' : vcY C x₁ y₁ - vcY C x₂ y₂ =
        (C.u : ℚ) ^ 3 * (y₁ - y₂) + (C.u : ℚ) ^ 2 * C.s * (x₁ - x₂) := by
      simp only [vcY]; ring
    rw [hdy', hdx']
    field_simp

lemma vc_addX (C : VariableChange ℚ) (W : Affine ℚ) (x₁ x₂ ℓ : ℚ) :
    W.addX (vcX C x₁) (vcX C x₂) ((C.u : ℚ) * ℓ + C.s) = vcX C ((C • W).addX x₁ x₂ ℓ) := by
  simp only [vcX, Affine.addX, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

lemma vc_addY (C : VariableChange ℚ) (W : Affine ℚ) (x₁ x₂ y₁ ℓ : ℚ) :
    W.addY (vcX C x₁) (vcX C x₂) (vcY C x₁ y₁) ((C.u : ℚ) * ℓ + C.s) =
      vcY C ((C • W).addX x₁ x₂ ℓ) ((C • W).addY x₁ x₂ y₁ ℓ) := by
  rw [Affine.addY, Affine.addY, vc_negY, vc_addX]
  congr 1
  simp only [vcX, vcY, Affine.negAddY, Affine.addX, variableChange_a₁, variableChange_a₂,
    Units.val_inv_eq_inv_val]
  have hu : (C.u : ℚ) ≠ 0 := C.u.ne_zero
  field_simp
  ring

def vcToFun (C : VariableChange ℚ) {W₁ W₂ : Affine ℚ} [W₂.IsElliptic] (hW : C • W₂ = W₁) :
    W₁.Point → W₂.Point
  | .zero => .zero
  | .some x y h =>
    .some (vcX C x) (vcY C x y) ((vc_nonsingular_iff C W₂ x y).mpr (hW.symm ▸ h))

lemma vcToFun_add (C : VariableChange ℚ) {W₁ W₂ : Affine ℚ} [W₂.IsElliptic] (hW : C • W₂ = W₁)
    (P Q : W₁.Point) :
    vcToFun C hW (P + Q) = vcToFun C hW P + vcToFun C hW Q := by
  subst hW
  cases P with
  | zero => exact (zero_add _).symm
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact (add_zero _).symm
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W₂).negY x₂ y₂
      · obtain ⟨rfl, hy⟩ := hxy
        have hy' : vcY C x₁ y₁ = W₂.negY (vcX C x₁) (vcY C x₁ y₂) := by
          rw [hy, vc_negY]
        rw [Affine.Point.add_of_Y_eq rfl hy]
        change Affine.Point.zero = _
        rw [← Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq rfl hy').symm
      · have hxy' : ¬(vcX C x₁ = vcX C x₂ ∧ vcY C x₁ y₁ = W₂.negY (vcX C x₂) (vcY C x₂ y₂)) := by
          rintro ⟨hx', hy'⟩
          have hx := (vcX_inj C).mp hx'
          subst hx
          apply hxy
          rw [← vc_negY] at hy'
          exact ⟨rfl, (vcY_inj C x₁).mp hy'⟩
        rw [Affine.Point.add_some hxy]
        simp only [vcToFun]
        rw [Affine.Point.add_some hxy']
        have hs := vc_slope C W₂ h₁.1 h₂.1 hxy
        exact (Affine.Point.some.injEq ..).mpr
          ⟨by rw [hs, vc_addX], by rw [hs, vc_addY]⟩

def vcAddEquiv (C : VariableChange ℚ) {W₁ W₂ : Affine ℚ} [W₁.IsElliptic] [W₂.IsElliptic]
    (hW : C • W₂ = W₁) : W₁.Point ≃+ W₂.Point where
  toFun := vcToFun C hW
  invFun := vcToFun C⁻¹ (inv_smul_eq_iff.mpr hW.symm)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [vcToFun]
      exact (Affine.Point.some.injEq ..).mpr ⟨vcX_inv' C x, vcY_inv' C x y⟩
  right_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [vcToFun]
      exact (Affine.Point.some.injEq ..).mpr ⟨vcX_inv C x, vcY_inv C x y⟩
  map_add' := vcToFun_add C hW

-- ---------------------------------------------------------------------------
-- Section 3: Symmetric 2-isogeny phi : EC a b ->+ EC (-2*a) (a^2 - 4*b)
-- ---------------------------------------------------------------------------

def phiX (x y : ℚ) : ℚ := y ^ 2 / x ^ 2

def phiY (b : ℤ) (x y : ℚ) : ℚ := y * (x ^ 2 - (b : ℚ)) / x ^ 2

lemma phiX_eq (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    phiX x y = x + (a : ℚ) + (b : ℚ) / x := by
  rw [EC_nonsingular_iff a b hb ht] at h
  simp only [phiX]
  field_simp
  linarith

lemma phi_ns (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    (EC (-2 * a) (a ^ 2 - 4 * b)).Nonsingular (phiX x y) (phiY b x y) := by
  rw [EC_nonsingular_iff (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)]
  have hx' := phiX_eq a b hb ht h hx
  rw [EC_nonsingular_iff a b hb ht] at h
  rw [hx', phiY]
  push_cast
  field_simp
  rw [h]
  ring

def phiFun (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC a b).Point → (EC (-2 * a) (a ^ 2 - 4 * b)).Point
  | .zero => 0
  | .some x y h =>
    if hx : x = 0 then 0
    else Affine.Point.some (phiX x y) (phiY b x y) (phi_ns a b hb ht h hx)

lemma phiFun_zero (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    phiFun a b hb ht 0 = 0 := rfl

lemma phiFun_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    phiFun a b hb ht (T0 a b hb ht) = 0 := by
  dsimp only [phiFun, T0]
  rw [dif_pos rfl]

lemma phiFun_some_ne (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    phiFun a b hb ht (Affine.Point.some x y h) =
      Affine.Point.some (phiX x y) (phiY b x y) (phi_ns a b hb ht h hx) := by
  dsimp only [phiFun]
  rw [dif_neg hx]

lemma phiFun_neg (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC a b).Point) :
    phiFun a b hb ht (-P) = -phiFun a b hb ht P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · rw [EC_eq_T0_of_X_zero a b hb ht h hx, neg_T0, phiFun_T0, Affine.Point.neg_zero]
    · rw [Affine.Point.neg_some, phiFun_some_ne a b hb ht _ hx,
        phiFun_some_ne a b hb ht h hx, Affine.Point.neg_some]
      exact (Affine.Point.some.injEq ..).mpr
        ⟨by simp [phiX], by simp [phiY]; ring⟩

lemma phiFun_T0_add (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC a b).Point) :
    phiFun a b hb ht (T0 a b hb ht + P) = phiFun a b hb ht P := by
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  cases P with
  | zero =>
    change phiFun a b hb ht (T0 a b hb ht + 0) = phiFun a b hb ht 0
    rw [add_zero, phiFun_T0, phiFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · rw [EC_eq_T0_of_X_zero a b hb ht h hx, T0_add_T0, phiFun_zero, phiFun_T0]
    · rw [T0_add_some a b hb ht h hx,
        phiFun_some_ne a b hb ht _ (div_ne_zero hb' hx),
        phiFun_some_ne a b hb ht h hx]
      refine (Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
      · simp only [phiX]
        field_simp
      · simp only [phiY]
        field_simp
        ring

lemma phiFun_add_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC a b).Point) :
    phiFun a b hb ht (P + T0 a b hb ht) = phiFun a b hb ht P := by
  let _ := EC_isElliptic a b hb ht
  rw [add_comm, phiFun_T0_add]

lemma phiFun_eq_zero_iff (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC a b).Point) :
    phiFun a b hb ht P = 0 ↔ P = 0 ∨ P = T0 a b hb ht := by
  constructor
  · intro hP
    cases P with
    | zero => left; rfl
    | some x y h =>
      by_cases hx : x = 0
      · right; exact EC_eq_T0_of_X_zero a b hb ht h hx
      · rw [phiFun_some_ne a b hb ht h hx] at hP
        exact absurd hP (Affine.Point.some_ne_zero _)
  · rintro (rfl | rfl)
    · exact phiFun_zero a b hb ht
    · exact phiFun_T0 a b hb ht

lemma phiFun_eq_iff (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P Q : (EC a b).Point) :
    phiFun a b hb ht P = phiFun a b hb ht Q ↔ Q = P ∨ Q = P + T0 a b hb ht := by
  let _ := EC_isElliptic a b hb ht
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  constructor
  · intro hPQ
    cases P with
    | zero =>
      change phiFun a b hb ht 0 = phiFun a b hb ht Q at hPQ
      rw [phiFun_zero, eq_comm, phiFun_eq_zero_iff] at hPQ
      change Q = 0 ∨ Q = 0 + T0 a b hb ht
      rwa [zero_add]
    | some x₁ y₁ h₁ =>
      by_cases hx₁ : x₁ = 0
      · have hP := EC_eq_T0_of_X_zero a b hb ht h₁ hx₁
        rw [hP, phiFun_T0, eq_comm, phiFun_eq_zero_iff] at hPQ
        rw [hP, T0_add_T0]
        exact hPQ.symm
      · cases Q with
        | zero =>
          change phiFun a b hb ht (Affine.Point.some x₁ y₁ h₁) = phiFun a b hb ht 0 at hPQ
          rw [phiFun_zero, phiFun_some_ne a b hb ht h₁ hx₁] at hPQ
          exact absurd hPQ (Affine.Point.some_ne_zero _)
        | some x₂ y₂ h₂ =>
          by_cases hx₂ : x₂ = 0
          · rw [EC_eq_T0_of_X_zero a b hb ht h₂ hx₂, phiFun_T0,
              phiFun_some_ne a b hb ht h₁ hx₁] at hPQ
            exact absurd hPQ (Affine.Point.some_ne_zero _)
          · rw [phiFun_some_ne a b hb ht h₁ hx₁, phiFun_some_ne a b hb ht h₂ hx₂] at hPQ
            obtain ⟨hX, hY⟩ := (Affine.Point.some.injEq ..).mp hPQ
            have hX' : x₁ + (a : ℚ) + (b : ℚ) / x₁ = x₂ + (a : ℚ) + (b : ℚ) / x₂ := by
              rwa [phiX_eq a b hb ht h₁ hx₁, phiX_eq a b hb ht h₂ hx₂] at hX
            have hfac : (x₁ - x₂) * (x₁ * x₂ - (b : ℚ)) = 0 := by
              have : (x₁ - x₂) * (x₁ * x₂ - (b : ℚ)) =
                  x₁ * x₂ * ((x₁ + (a : ℚ) + (b : ℚ) / x₁) - (x₂ + (a : ℚ) + (b : ℚ) / x₂)) := by
                field_simp; ring
              rw [this, hX', sub_self, mul_zero]
            rcases mul_eq_zero.mp hfac with hx12 | hprod
            · have hx_eq : x₁ = x₂ := sub_eq_zero.mp hx12
              subst hx_eq
              have hy2 : y₁ ^ 2 = y₂ ^ 2 := by
                have e1 := (EC_nonsingular_iff a b hb ht x₁ y₁).mp h₁
                have e2 := (EC_nonsingular_iff a b hb ht x₁ y₂).mp h₂
                linarith
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy_eq | hy_neg
              · left; subst hy_eq; rfl
              · have hY' : y₁ * (x₁ ^ 2 - (b : ℚ)) = 0 := by
                  simp only [phiY, hy_neg] at hY
                  have hmul := congrArg (· * x₁ ^ 2) hY
                  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx₁),
                    div_mul_cancel₀ _ (pow_ne_zero 2 hx₁)] at hmul
                  rw [hy_neg]
                  linear_combination hmul / 2
                rcases mul_eq_zero.mp hY' with hy0 | hb_eq
                · left
                  have hy12 : y₁ = y₂ := by linarith
                  subst hy12; rfl
                · right
                  rw [some_add_T0 a b hb ht h₁ hx₁]
                  have hx2_eq : x₁ = (b : ℚ) / x₁ := by
                    field_simp; linarith
                  have hy2_eq : y₂ = -(b : ℚ) * y₁ / x₁ ^ 2 := by
                    field_simp
                    have hbx : (b : ℚ) = x₁ ^ 2 := by linarith
                    rw [hbx]
                    have hy12 : y₂ = -y₁ := by linarith
                    rw [hy12]; ring
                  exact (Affine.Point.some.injEq ..).mpr ⟨hx2_eq, hy2_eq⟩
            · have hx2_eq : x₂ = (b : ℚ) / x₁ := by
                field_simp; linarith
              have hfacY : (x₁ ^ 2 - (b : ℚ)) * ((b : ℚ) * y₁ + x₁ ^ 2 * y₂) = 0 := by
                simp only [phiY, hx2_eq] at hY
                field_simp at hY
                have hdiff : ((b : ℚ) * y₁ + x₁ ^ 2 * y₂) * (x₁ ^ 2 - (b : ℚ)) = 0 := by
                  linear_combination hY
                linarith
              rcases mul_eq_zero.mp hfacY with hb_eq | hy_eq
              · have hx_eq : x₂ = x₁ := by rw [hx2_eq]; field_simp; linarith
                subst hx_eq
                have hy2 : y₁ ^ 2 = y₂ ^ 2 := by
                  have e1 := (EC_nonsingular_iff a b hb ht x₂ y₁).mp h₁
                  have e2 := (EC_nonsingular_iff a b hb ht x₂ y₂).mp h₂
                  linarith
                rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy_eq' | hy_neg
                · left; subst hy_eq'; rfl
                · right
                  rw [some_add_T0 a b hb ht h₁ hx₁]
                  have hx2' : x₂ = (b : ℚ) / x₂ := by field_simp; linarith
                  have hy2' : y₂ = -(b : ℚ) * y₁ / x₂ ^ 2 := by
                    field_simp
                    have hbx : (b : ℚ) = x₂ ^ 2 := by linarith
                    rw [hbx]
                    have hy12 : y₂ = -y₁ := by linarith
                    rw [hy12]; ring
                  exact (Affine.Point.some.injEq ..).mpr ⟨hx2', hy2'⟩
              · right
                rw [some_add_T0 a b hb ht h₁ hx₁]
                have hy2_eq : y₂ = -(b : ℚ) * y₁ / x₁ ^ 2 := by
                  field_simp; linarith
                exact (Affine.Point.some.injEq ..).mpr ⟨hx2_eq, hy2_eq⟩
  · rintro (rfl | rfl)
    · rfl
    · exact (phiFun_add_T0 a b hb ht P).symm

-- Reduction helper for even powers of y given y^2 = P.
private lemma y_pow_red {y P : ℚ} (h : y ^ 2 = P) :
    y ^ 4 = P ^ 2 ∧ y ^ 6 = P ^ 3 ∧ y ^ 8 = P ^ 4 ∧
    y ^ 10 = P ^ 5 ∧ y ^ 12 = P ^ 6 ∧ y ^ 14 = P ^ 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, h]
  · rw [show y ^ 6 = (y ^ 2) ^ 3 by ring, h]
  · rw [show y ^ 8 = (y ^ 2) ^ 4 by ring, h]
  · rw [show y ^ 10 = (y ^ 2) ^ 5 by ring, h]
  · rw [show y ^ 12 = (y ^ 2) ^ 6 by ring, h]
  · rw [show y ^ 14 = (y ^ 2) ^ 7 by ring, h]

private lemma y_odd_red {y P : ℚ} (h : y ^ 2 = P) :
    y ^ 3 = y * P ∧ y ^ 5 = y * P ^ 2 ∧ y ^ 7 = y * P ^ 3 ∧
    y ^ 9 = y * P ^ 4 ∧ y ^ 11 = y * P ^ 5 ∧ y ^ 13 = y * P ^ 6 := by
  have he := y_pow_red h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show y ^ 3 = y * y ^ 2 by ring, h]
  · rw [show y ^ 5 = y * y ^ 4 by ring, he.1]
  · rw [show y ^ 7 = y * y ^ 6 by ring, he.2.1]
  · rw [show y ^ 9 = y * y ^ 8 by ring, he.2.2.1]
  · rw [show y ^ 11 = y * y ^ 10 by ring, he.2.2.2.1]
  · rw [show y ^ 13 = y * y ^ 12 by ring, he.2.2.2.2.1]

lemma phi_add_self_coords (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxb : x ^ 2 - (b : ℚ) ≠ 0) :
    let t : ℤ := a ^ 2 - 4 * b
    let x' := phiX x y
    let y' := phiY b x y
    let ℓ := (EC a b).slope x x y y
    let x₃ := (EC a b).addX x x ℓ
    let y₃ := (EC a b).addY x x y ℓ
    let ℓ' := (EC (-2 * a) t).slope x' x' y' y'
    phiX x₃ y₃ = (EC (-2 * a) t).addX x' x' ℓ' ∧
    phiY b x₃ y₃ = (EC (-2 * a) t).addY x' x' y' ℓ' := by
  intro t x' y' ℓ x₃ y₃ ℓ'
  have ht' : (-2 * a) ^ 2 - 4 * t ≠ 0 := dual_disc_ne a b hb
  have hy' : y' ≠ 0 := div_ne_zero (mul_ne_zero hy hxb) (pow_ne_zero 2 hx)
  have hx₃_eq : x₃ = (x ^ 2 - (b : ℚ)) ^ 2 / (4 * y ^ 2) :=
    EC_addX_self a b hb ht h hy
  have hx₃_ne : x₃ ≠ 0 := by
    rw [hx₃_eq]; exact div_ne_zero (pow_ne_zero 2 hxb) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
  have hns₃ : (EC a b).Nonsingular x₃ y₃ :=
    Affine.nonsingular_add h h (by rw [EC_negY]; rintro ⟨_, hh⟩; apply hy; linarith)
  have hns' : (EC (-2 * a) t).Nonsingular x' y' := phi_ns a b hb ht h hx
  have hx'₃_eq : (EC (-2 * a) t).addX x' x' ℓ' = (x' ^ 2 - (t : ℚ)) ^ 2 / (4 * y' ^ 2) :=
    EC_addX_self (-2 * a) t ht ht' hns' hy'
  have heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x :=
    (EC_nonsingular_iff a b hb ht x y).mp h
  have hev := y_pow_red heq
  have hX : phiX x₃ y₃ = (EC (-2 * a) t).addX x' x' ℓ' := by
    rw [phiX_eq a b hb ht hns₃ hx₃_ne, hx₃_eq, hx'₃_eq]
    dsimp only [x', y', phiX, phiY, t]
    push_cast
    field_simp
    ring_nf
    simp only [heq, hev.1, hev.2.2.1]
    ring
  have hY : phiY b x₃ y₃ = (EC (-2 * a) t).addY x' x' y' ℓ' := by
    apply mul_left_cancel₀ hy
    have hy₃_eq : y₃ =
        -((3 * x ^ 2 + 2 * (a : ℚ) * x + (b : ℚ)) * (x₃ - x)) / (2 * y) - y := by
      dsimp only [y₃, ℓ]
      rw [Affine.addY, EC_negY, Affine.negAddY, EC_slope_self a b hy]
      dsimp only [x₃, ℓ]
      rw [EC_slope_self a b hy]
      ring
    have hy'₃_eq : (EC (-2 * a) t).addY x' x' y' ℓ' =
        -((3 * x' ^ 2 + 2 * ((-2 * a : ℤ) : ℚ) * x' + (t : ℚ)) *
            ((EC (-2 * a) t).addX x' x' ℓ' - x')) / (2 * y') - y' := by
      dsimp only [ℓ']
      rw [EC_addY_self (-2 * a) t ht ht' hns' hy', hx'₃_eq]
    rw [phiY, hy₃_eq, hx₃_eq, hy'₃_eq, hx'₃_eq]
    dsimp only [x', y', phiX, phiY, t]
    push_cast
    field_simp
    ring_nf
    simp only [heq, hev.1, hev.2.1, hev.2.2.1, hev.2.2.2.1, hev.2.2.2.2.1]
    ring
  exact ⟨hX, hY⟩

lemma phiFun_add_self (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC a b).Point) :
    phiFun a b hb ht (P + P) = phiFun a b hb ht P + phiFun a b hb ht P := by
  let _ := EC_isElliptic a b hb ht
  let _ := EC_isElliptic (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)
  cases P with
  | zero =>
    change phiFun a b hb ht (0 + 0) = phiFun a b hb ht 0 + phiFun a b hb ht 0
    simp [phiFun_zero]
  | some x y h =>
    by_cases hx : x = 0
    · rw [EC_eq_T0_of_X_zero a b hb ht h hx, T0_add_T0, phiFun_zero, phiFun_T0, add_zero]
    · by_cases hy : y = 0
      · have h2 : Affine.Point.some x y h + Affine.Point.some x y h = 0 :=
          Affine.Point.add_self_of_Y_eq (by rw [EC_negY, hy, neg_zero])
        rw [h2, phiFun_zero, phiFun_some_ne a b hb ht h hx]
        symm
        exact Affine.Point.add_self_of_Y_eq (by rw [EC_negY]; simp [phiY, hy])
      · have hny : y ≠ (EC a b).negY x y := by rw [EC_negY]; intro hh; apply hy; linarith
        by_cases hxb : x ^ 2 - (b : ℚ) = 0
        · have hX0 : (EC a b).addX x x ((EC a b).slope x x y y) = 0 := by
            rw [EC_addX_self a b hb ht h hy, hxb]; simp
          have h2 : Affine.Point.some x y h + Affine.Point.some x y h = T0 a b hb ht := by
            rw [Affine.Point.add_self_of_Y_ne hny]
            exact EC_eq_T0_of_X_zero a b hb ht _ hX0
          rw [h2, phiFun_T0, phiFun_some_ne a b hb ht h hx]
          symm
          exact Affine.Point.add_self_of_Y_eq (by rw [EC_negY]; simp [phiY, hxb])
        · have hny' : phiY b x y ≠ (EC (-2 * a) (a ^ 2 - 4 * b)).negY (phiX x y) (phiY b x y) := by
            rw [EC_negY]
            have : phiY b x y ≠ 0 := div_ne_zero (mul_ne_zero hy hxb) (pow_ne_zero 2 hx)
            intro hh; apply this; linarith
          have hX3 : (EC a b).addX x x ((EC a b).slope x x y y) ≠ 0 := by
            rw [EC_addX_self a b hb ht h hy]
            exact div_ne_zero (pow_ne_zero 2 hxb) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
          rw [Affine.Point.add_self_of_Y_ne hny, phiFun_some_ne a b hb ht _ hX3,
            phiFun_some_ne a b hb ht h hx, Affine.Point.add_self_of_Y_ne hny']
          exact (Affine.Point.some.injEq ..).mpr (phi_add_self_coords a b hb ht h hx hy hxb)

lemma phi_add_chord_coords (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x₁ y₁ x₂ y₂ : ℚ}
    (h₁ : (EC a b).Nonsingular x₁ y₁) (h₂ : (EC a b).Nonsingular x₂ y₂)
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx12 : x₁ ≠ x₂)
    (hx'12 : phiX x₁ y₁ ≠ phiX x₂ y₂)
    (hx₃ : (EC a b).addX x₁ x₂ ((EC a b).slope x₁ x₂ y₁ y₂) ≠ 0) :
    let t : ℤ := a ^ 2 - 4 * b
    let x'₁ := phiX x₁ y₁; let y'₁ := phiY b x₁ y₁
    let x'₂ := phiX x₂ y₂; let y'₂ := phiY b x₂ y₂
    let ℓ := (EC a b).slope x₁ x₂ y₁ y₂
    let x₃ := (EC a b).addX x₁ x₂ ℓ
    let y₃ := (EC a b).addY x₁ x₂ y₁ ℓ
    let ℓ' := (EC (-2 * a) t).slope x'₁ x'₂ y'₁ y'₂
    phiX x₃ y₃ = (EC (-2 * a) t).addX x'₁ x'₂ ℓ' ∧
    phiY b x₃ y₃ = (EC (-2 * a) t).addY x'₁ x'₂ y'₁ ℓ' := by
  intro t x'₁ y'₁ x'₂ y'₂ ℓ x₃ y₃ ℓ'
  have hxb : x₁ * x₂ - (b : ℚ) ≠ 0 := by
    intro h0
    apply hx'12
    rw [phiX_eq a b hb ht h₁ hx₁, phiX_eq a b hb ht h₂ hx₂]
    field_simp
    have : x₁ * x₂ = (b : ℚ) := by linarith
    linear_combination (x₁ - x₂) * this
  have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁ :=
    (EC_nonsingular_iff a b hb ht x₁ y₁).mp h₁
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂ :=
    (EC_nonsingular_iff a b hb ht x₂ y₂).mp h₂
  have hns₃ : (EC a b).Nonsingular x₃ y₃ :=
    Affine.nonsingular_add h₁ h₂ (fun hh => hx12 hh.1)
  have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := EC_slope_X_ne a b hx12
  have hℓ' : ℓ' = (y'₁ - y'₂) / (x'₁ - x'₂) := EC_slope_X_ne (-2 * a) t hx'12
  have hx'₁ : x'₁ = x₁ + (a : ℚ) + (b : ℚ) / x₁ := phiX_eq a b hb ht h₁ hx₁
  have hx'₂ : x'₂ = x₂ + (a : ℚ) + (b : ℚ) / x₂ := phiX_eq a b hb ht h₂ hx₂
  have hdx' : x'₁ - x'₂ = (x₁ - x₂) * (x₁ * x₂ - (b : ℚ)) / (x₁ * x₂) := by
    rw [hx'₁, hx'₂]; field_simp; ring
  have hc : x₁ * x₂ * x₃ = (y₁ - ℓ * x₁) ^ 2 := by
    dsimp only [x₃]
    rw [Affine.addX, hℓ]
    change x₁ * x₂ * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 + 0 * ((y₁ - y₂) / (x₁ - x₂)) - (a : ℚ) - x₁ - x₂) = _
    field_simp
    ring_nf
    rw [heq₁, heq₂]
    ring
  have hx₃_eq : x₃ = (x₁ * y₂ - x₂ * y₁) ^ 2 / (x₁ * x₂ * (x₁ - x₂) ^ 2) := by
    have : y₁ - ℓ * x₁ = (x₁ * y₂ - x₂ * y₁) / (x₁ - x₂) := by rw [hℓ]; field_simp; ring
    rw [this] at hc
    field_simp at hc ⊢
    linarith
  have hinv_x₃ : x₃⁻¹ = (x₁ * y₂ + x₂ * y₁) ^ 2 / (x₁ * x₂ * (x₁ * x₂ - (b : ℚ)) ^ 2) := by
    apply (eq_inv_of_mul_eq_one_right ?_).symm
    rw [hx₃_eq]
    field_simp
    have hdiff : (x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ + x₂ * y₁) =
        x₁ * x₂ * (x₂ - x₁) * (x₁ * x₂ - (b : ℚ)) := by
      calc (x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ + x₂ * y₁)
          = x₁ ^ 2 * y₂ ^ 2 - x₂ ^ 2 * y₁ ^ 2 := by ring
        _ = x₁ ^ 2 * (x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂) -
              x₂ ^ 2 * (x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁) := by rw [heq₁, heq₂]
        _ = x₁ * x₂ * (x₂ - x₁) * (x₁ * x₂ - (b : ℚ)) := by ring
    have hsq : ((x₁ * y₂ - x₂ * y₁) * (x₁ * y₂ + x₂ * y₁)) ^ 2 =
        (x₁ * x₂ * (x₂ - x₁) * (x₁ * x₂ - (b : ℚ))) ^ 2 := by rw [hdiff]
    linear_combination hsq
  have hX : phiX x₃ y₃ = (EC (-2 * a) t).addX x'₁ x'₂ ℓ' := by
    rw [phiX_eq a b hb ht hns₃ hx₃, div_eq_mul_inv (b : ℚ) x₃, hinv_x₃, hx₃_eq,
      Affine.addX, hℓ', hdx', hx'₁, hx'₂]
    dsimp only [y'₁, y'₂, phiY]
    change _ = _ + 0 * _ - ((-2 * a : ℤ) : ℚ) - _ - _
    push_cast
    field_simp
    ring_nf
    rw [heq₁, heq₂]
    ring
  have hY : phiY b x₃ y₃ = (EC (-2 * a) t).addY x'₁ x'₂ y'₁ ℓ' := by
    have hphiY_inv : phiY b x₃ y₃ = y₃ * (1 - (b : ℚ) * x₃⁻¹ ^ 2) := by
      rw [phiY, div_eq_mul_inv, inv_pow]
      have hxx : x₃ ^ 2 * x₃⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx₃, one_pow]
      linear_combination y₃ * hxx
    have hy₃_eq : y₃ = -((y₁ - y₂) / (x₁ - x₂) * (x₃ - x₁) + y₁) := by
      dsimp only [y₃, x₃]; rw [Affine.addY, EC_negY, Affine.negAddY, hℓ]
    have hx'₃_eq : (EC (-2 * a) t).addX x'₁ x'₂ ℓ' =
        x₃ + (a : ℚ) + (b : ℚ) * x₃⁻¹ := by
      rw [← hX, phiX_eq a b hb ht hns₃ hx₃, div_eq_mul_inv]
    have hy'₃_eq : (EC (-2 * a) t).addY x'₁ x'₂ y'₁ ℓ' =
        -(ℓ' * ((x₃ + (a : ℚ) + (b : ℚ) * x₃⁻¹) - x'₁) + y'₁) := by
      rw [Affine.addY, EC_negY, Affine.negAddY, hx'₃_eq]
    rw [hphiY_inv, hy₃_eq, hy'₃_eq, hℓ', hdx', hx'₁, hinv_x₃, hx₃_eq]
    dsimp only [y'₁, y'₂, phiY]
    have he1 := y_pow_red heq₁
    have he2 := y_pow_red heq₂
    have ho1 := y_odd_red heq₁
    have ho2 := y_odd_red heq₂
    field_simp
    ring_nf
    simp only [heq₁, heq₂, he1.1, he1.2.1, he2.1, he2.2.1,
      ho1.1, ho1.2.1, ho1.2.2.1, ho2.1, ho2.2.1, ho2.2.2.1]
    ring
  exact ⟨hX, hY⟩

lemma phiFun_add (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P Q : (EC a b).Point) :
    phiFun a b hb ht (P + Q) = phiFun a b hb ht P + phiFun a b hb ht Q := by
  let _ := EC_isElliptic a b hb ht
  let _ := EC_isElliptic (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)
  cases P with
  | zero =>
    change phiFun a b hb ht (0 + Q) = phiFun a b hb ht 0 + phiFun a b hb ht Q
    rw [zero_add, phiFun_zero, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change phiFun a b hb ht (Affine.Point.some x₁ y₁ h₁ + 0) =
        phiFun a b hb ht (Affine.Point.some x₁ y₁ h₁) + phiFun a b hb ht 0
      rw [add_zero, phiFun_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : x₁ = 0
      · rw [EC_eq_T0_of_X_zero a b hb ht h₁ hx₁, phiFun_T0_add, phiFun_T0, zero_add]
      · by_cases hx₂ : x₂ = 0
        · rw [EC_eq_T0_of_X_zero a b hb ht h₂ hx₂, phiFun_add_T0, phiFun_T0, add_zero]
        · rw [phiFun_some_ne a b hb ht h₁ hx₁, phiFun_some_ne a b hb ht h₂ hx₂]
          by_cases hx' : phiX x₁ y₁ = phiX x₂ y₂
          · have hcase := (Affine.Point.X_eq_iff (h₁ := phi_ns a b hb ht h₁ hx₁)
              (h₂ := phi_ns a b hb ht h₂ hx₂)).mp hx'
            rcases hcase with hEq | hNeg
            · have hPQ := (phiFun_eq_iff a b hb ht (Affine.Point.some x₁ y₁ h₁)
                (Affine.Point.some x₂ y₂ h₂)).mp (by
                  rwa [phiFun_some_ne a b hb ht h₁ hx₁, phiFun_some_ne a b hb ht h₂ hx₂])
              rw [← hEq]
              rcases hPQ with hQ | hQ
              · rw [hQ]
                simpa [phiFun_some_ne a b hb ht h₁ hx₁] using
                  phiFun_add_self a b hb ht (Affine.Point.some x₁ y₁ h₁)
              · have hrew : Affine.Point.some x₁ y₁ h₁ +
                    (Affine.Point.some x₁ y₁ h₁ + T0 a b hb ht) =
                    (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₁ y₁ h₁) + T0 a b hb ht := by
                  abel
                rw [hQ, hrew, phiFun_add_T0]
                simpa [phiFun_some_ne a b hb ht h₁ hx₁] using
                  phiFun_add_self a b hb ht (Affine.Point.some x₁ y₁ h₁)
            · have hPQ := (phiFun_eq_iff a b hb ht (Affine.Point.some x₁ y₁ h₁)
                (-Affine.Point.some x₂ y₂ h₂)).mp (by
                  rw [phiFun_some_ne a b hb ht h₁ hx₁, phiFun_neg,
                    phiFun_some_ne a b hb ht h₂ hx₂, hNeg])
              rw [hNeg, neg_add_cancel]
              rcases hPQ with hQ | hQ
              · have h0 : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = 0 := by
                  have h2 : Affine.Point.some x₂ y₂ h₂ = -Affine.Point.some x₁ y₁ h₁ := by
                    calc Affine.Point.some x₂ y₂ h₂
                        = -(-Affine.Point.some x₂ y₂ h₂) := (neg_neg _).symm
                      _ = -Affine.Point.some x₁ y₁ h₁ := by rw [hQ]
                  rw [h2, add_neg_cancel]
                rw [h0, phiFun_zero]
              · have h0 : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ =
                    T0 a b hb ht := by
                  have h2 : Affine.Point.some x₂ y₂ h₂ =
                      -(Affine.Point.some x₁ y₁ h₁ + T0 a b hb ht) := by
                    calc Affine.Point.some x₂ y₂ h₂
                        = -(-Affine.Point.some x₂ y₂ h₂) := (neg_neg _).symm
                      _ = -(Affine.Point.some x₁ y₁ h₁ + T0 a b hb ht) := by rw [hQ]
                  rw [h2, neg_add, neg_T0, ← add_assoc, add_neg_cancel, zero_add]
                rw [h0, phiFun_T0]
          · have hx12 : x₁ ≠ x₂ := by
              intro heq
              subst heq
              have hy2 : y₁ ^ 2 = y₂ ^ 2 := by
                have e1 := (EC_nonsingular_iff a b hb ht x₁ y₁).mp h₁
                have e2 := (EC_nonsingular_iff a b hb ht x₁ y₂).mp h₂
                linarith
              apply hx'
              simp only [phiX, hy2]
            have hx₃ : (EC a b).addX x₁ x₂ ((EC a b).slope x₁ x₂ y₁ y₂) ≠ 0 := by
              intro h0
              have hsum : Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ =
                  T0 a b hb ht := by
                rw [Affine.Point.add_of_X_ne hx12]
                exact EC_eq_T0_of_X_zero a b hb ht _ h0
              have hQ : Affine.Point.some x₂ y₂ h₂ =
                  T0 a b hb ht + -Affine.Point.some x₁ y₁ h₁ := by
                calc Affine.Point.some x₂ y₂ h₂
                    = (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂) +
                        -Affine.Point.some x₁ y₁ h₁ := by abel
                  _ = T0 a b hb ht + -Affine.Point.some x₁ y₁ h₁ := by rw [hsum]
              have hφ : phiFun a b hb ht (Affine.Point.some x₂ y₂ h₂) =
                  -phiFun a b hb ht (Affine.Point.some x₁ y₁ h₁) := by
                rw [hQ, phiFun_T0_add, phiFun_neg]
              rw [phiFun_some_ne a b hb ht h₂ hx₂, phiFun_some_ne a b hb ht h₁ hx₁,
                Affine.Point.neg_some] at hφ
              exact hx' ((Affine.Point.some.injEq ..).mp hφ).1.symm
            rw [Affine.Point.add_of_X_ne hx12, phiFun_some_ne a b hb ht _ hx₃,
              Affine.Point.add_of_X_ne hx']
            exact (Affine.Point.some.injEq ..).mpr
              (phi_add_chord_coords a b hb ht h₁ h₂ hx₁ hx₂ hx12 hx' hx₃)

def phiHom (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC a b).Point →+ (EC (-2 * a) (a ^ 2 - 4 * b)).Point where
  toFun := phiFun a b hb ht
  map_zero' := phiFun_zero a b hb ht
  map_add' := phiFun_add a b hb ht

lemma phiHom_ker_card (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (phiHom a b hb ht).ker = 2 := by
  let e : Bool ≃ (phiHom a b hb ht).ker := {
    toFun := fun c =>
      if c then ⟨T0 a b hb ht, phiFun_T0 a b hb ht⟩
      else ⟨0, phiFun_zero a b hb ht⟩
    invFun := fun P =>
      @decide (P.1 = T0 a b hb ht) (Classical.propDecidable _)
    left_inv := fun c => by
      cases c <;> simp [Ne.symm (T0_ne_zero a b hb ht)]
    right_inv := fun ⟨P, hP⟩ => by
      have h := (phiFun_eq_zero_iff a b hb ht P).mp hP
      rcases h with rfl | rfl
      · simp [Ne.symm (T0_ne_zero a b hb ht)]
      · simp
  }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

-- ---------------------------------------------------------------------------
-- Section 4: Descent homomorphism alpha and quartic index bound
-- ---------------------------------------------------------------------------

def sqSubgroup : Subgroup ℚˣ := (powMonoidHom 2 : ℚˣ →* ℚˣ).range

def QModSq := Additive (ℚˣ ⧸ sqSubgroup)

instance : AddCommGroup QModSq := by
  dsimp only [QModSq]; infer_instance

def qClass (x : ℚ) (hx : x ≠ 0) : QModSq :=
  Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx))

lemma qClass_congr {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) :
    qClass x hx = qClass y hy := by
  subst h; rfl

lemma qClass_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    qClass (x * y) (mul_ne_zero hx hy) = qClass x hx + qClass y hy := by
  dsimp only [qClass]
  have h : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
    Units.ext rfl
  rw [h, QuotientGroup.mk_mul]
  rfl

lemma qClass_sq {x : ℚ} (hx : x ≠ 0) :
    qClass (x ^ 2) (pow_ne_zero 2 hx) = 0 := by
  dsimp only [qClass]
  change Additive.ofMul (QuotientGroup.mk (Units.mk0 (x ^ 2) (pow_ne_zero 2 hx))) =
    Additive.ofMul (1 : ℚˣ ⧸ sqSubgroup)
  congr 1
  rw [QuotientGroup.eq_one_iff]
  exact ⟨Units.mk0 x hx, by ext; simp [powMonoidHom]⟩

lemma qClass_add_self {x : ℚ} (hx : x ≠ 0) : qClass x hx + qClass x hx = 0 := by
  rw [← qClass_mul hx hx]
  have : x * x = x ^ 2 := (sq x).symm
  convert qClass_sq hx using 2

lemma qClass_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    qClass (x / y) (div_ne_zero hx hy) = qClass x hx + qClass y hy := by
  have heq : x / y * y ^ 2 = x * y := by field_simp
  have h1 := qClass_mul (div_ne_zero hx hy) (pow_ne_zero 2 hy)
  rw [qClass_sq hy, add_zero] at h1
  rw [← h1]
  simpa only [heq] using qClass_mul hx hy

lemma qClass_mul_sq {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    qClass (x * y ^ 2) (mul_ne_zero hx (pow_ne_zero 2 hy)) = qClass x hx := by
  rw [qClass_mul hx (pow_ne_zero 2 hy), qClass_sq hy, add_zero]

lemma qClass_eq_zero_iff {x : ℚ} (hx : x ≠ 0) :
    qClass x hx = 0 ↔ ∃ w : ℚ, w ≠ 0 ∧ x = w ^ 2 := by
  change Additive.ofMul (QuotientGroup.mk (Units.mk0 x hx)) =
    Additive.ofMul (1 : ℚˣ ⧸ sqSubgroup) ↔ _
  rw [Additive.ofMul.injective.eq_iff, QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w.val, w.ne_zero, ?_⟩
    have := congrArg Units.val hw
    simpa [powMonoidHom] using this.symm
  · rintro ⟨w, hw, rfl⟩
    exact ⟨Units.mk0 w hw, by ext; simp [powMonoidHom]⟩

noncomputable def alphaFun (a b : ℤ) (hb : b ≠ 0) : (EC a b).Point → QModSq
  | .zero => 0
  | .some x _ _ =>
    if hx : x = 0 then qClass (b : ℚ) (Int.cast_ne_zero.mpr hb)
    else qClass x hx

lemma alphaFun_zero (a b : ℤ) (hb : b ≠ 0) : alphaFun a b hb 0 = 0 := rfl

lemma alphaFun_T0 (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    alphaFun a b hb (T0 a b hb ht) = qClass (b : ℚ) (Int.cast_ne_zero.mpr hb) := by
  dsimp only [alphaFun, T0]
  rw [dif_pos rfl]

lemma alphaFun_some_ne (a b : ℤ) (hb : b ≠ 0)
    {x y : ℚ} (h : (EC a b).Nonsingular x y) (hx : x ≠ 0) :
    alphaFun a b hb (Affine.Point.some x y h) = qClass x hx := by
  dsimp only [alphaFun]
  rw [dif_neg hx]

lemma alphaFun_add (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P Q : (EC a b).Point) :
    alphaFun a b hb (P + Q) = alphaFun a b hb P + alphaFun a b hb Q := by
  let _ := EC_isElliptic a b hb ht
  have hb' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  cases P with
  | zero =>
    change alphaFun a b hb (0 + Q) = alphaFun a b hb 0 + alphaFun a b hb Q
    rw [zero_add, alphaFun_zero, zero_add]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change alphaFun a b hb (Affine.Point.some x₁ y₁ h₁ + 0) =
        alphaFun a b hb (Affine.Point.some x₁ y₁ h₁) + alphaFun a b hb 0
      rw [add_zero, alphaFun_zero, add_zero]
    | some x₂ y₂ h₂ =>
      by_cases hx₁ : x₁ = 0
      · rw [EC_eq_T0_of_X_zero a b hb ht h₁ hx₁, alphaFun_T0]
        by_cases hx₂ : x₂ = 0
        · rw [EC_eq_T0_of_X_zero a b hb ht h₂ hx₂, T0_add_T0, alphaFun_zero, alphaFun_T0,
            qClass_add_self]
        · rw [T0_add_some a b hb ht h₂ hx₂,
            alphaFun_some_ne a b hb _ (div_ne_zero hb' hx₂),
            alphaFun_some_ne a b hb h₂ hx₂, qClass_div hb' hx₂]
      · by_cases hx₂ : x₂ = 0
        · rw [EC_eq_T0_of_X_zero a b hb ht h₂ hx₂, some_add_T0 a b hb ht h₁ hx₁,
            alphaFun_some_ne a b hb _ (div_ne_zero hb' hx₁),
            alphaFun_some_ne a b hb h₁ hx₁, alphaFun_T0, qClass_div hb' hx₁, add_comm]
        · rw [alphaFun_some_ne a b hb h₁ hx₁, alphaFun_some_ne a b hb h₂ hx₂]
          by_cases hxy : x₁ = x₂ ∧ y₁ = (EC a b).negY x₂ y₂
          · obtain ⟨rfl, hy⟩ := hxy
            rw [Affine.Point.add_of_Y_eq rfl hy, alphaFun_zero, qClass_add_self]
          · have hadd := Affine.Point.add_some (h₁ := h₁) (h₂ := h₂) hxy
            rw [hadd]
            let ℓ := (EC a b).slope x₁ x₂ y₁ y₂
            let x₃ := (EC a b).addX x₁ x₂ ℓ
            let c := y₁ - ℓ * x₁
            have heq₁ : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁ :=
              (EC_nonsingular_iff a b hb ht x₁ y₁).mp h₁
            have heq₂ : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂ ^ 2 + (b : ℚ) * x₂ :=
              (EC_nonsingular_iff a b hb ht x₂ y₂).mp h₂
            have hc : x₁ * x₂ * x₃ = c ^ 2 := by
              by_cases hx12 : x₁ = x₂
              · subst hx12
                have hy : y₁ ≠ (EC a b).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
                have hy_eq : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
                subst hy_eq
                have hy0 : y₁ ≠ 0 := by rw [EC_negY] at hy; intro hh; apply hy; linarith
                have hℓ : ℓ = (3 * x₁ ^ 2 + 2 * (a : ℚ) * x₁ + (b : ℚ)) / (2 * y₁) :=
                  EC_slope_self a b hy0
                have hc_eq : c = x₁ * ((b : ℚ) - x₁ ^ 2) / (2 * y₁) := by
                  dsimp only [c]; rw [hℓ]; field_simp; rw [heq₁]; ring
                rw [show x₃ = (x₁ ^ 2 - (b : ℚ)) ^ 2 / (4 * y₁ ^ 2) from
                  EC_addX_self a b hb ht h₁ hy0, hc_eq]
                field_simp; ring
              · have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := EC_slope_X_ne a b hx12
                dsimp only [x₃, c]
                rw [Affine.addX, hℓ]
                change x₁ * x₂ * (((y₁ - y₂) / (x₁ - x₂)) ^ 2 +
                  0 * ((y₁ - y₂) / (x₁ - x₂)) - (a : ℚ) - x₁ - x₂) = _
                field_simp
                ring_nf
                rw [heq₁, heq₂]
                ring
            by_cases hx₃ : x₃ = 0
            · dsimp only [alphaFun]
              rw [dif_pos hx₃]
              have hc0 : c = 0 := eq_zero_of_pow_eq_zero (n := 2) (by rw [← hc, hx₃, mul_zero])
              have hprod : x₁ * x₂ = (b : ℚ) := by
                by_cases hx12 : x₁ = x₂
                · subst hx12
                  have hy : y₁ ≠ (EC a b).negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
                  have hy_eq : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy
                  subst hy_eq
                  have hy0 : y₁ ≠ 0 := by rw [EC_negY] at hy; intro hh; apply hy; linarith
                  have hx3' : (x₁ ^ 2 - (b : ℚ)) ^ 2 / (4 * y₁ ^ 2) = 0 := by
                    rw [← EC_addX_self a b hb ht h₁ hy0]; exact hx₃
                  have hxb : x₁ ^ 2 - (b : ℚ) = 0 := by
                    have := (div_eq_zero_iff.mp hx3').resolve_right
                      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
                    exact (pow_eq_zero_iff (by norm_num)).mp this
                  linarith
                · have hy1 : y₁ = ℓ * x₁ := sub_eq_zero.mp hc0
                  have hy2 : y₂ = ℓ * x₂ := by
                    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := EC_slope_X_ne a b hx12
                    have : y₁ - y₂ = ℓ * (x₁ - x₂) := by rw [hℓ]; field_simp
                    linarith
                  rw [hy1] at heq₁
                  rw [hy2] at heq₂
                  have hd1 : ℓ ^ 2 * x₁ = x₁ ^ 2 + (a : ℚ) * x₁ + (b : ℚ) := by
                    have : x₁ * (ℓ ^ 2 * x₁ - (x₁ ^ 2 + (a : ℚ) * x₁ + (b : ℚ))) = 0 := by
                      linear_combination heq₁
                    linarith [(mul_eq_zero.mp this).resolve_left hx₁]
                  have hd2 : ℓ ^ 2 * x₂ = x₂ ^ 2 + (a : ℚ) * x₂ + (b : ℚ) := by
                    have : x₂ * (ℓ ^ 2 * x₂ - (x₂ ^ 2 + (a : ℚ) * x₂ + (b : ℚ))) = 0 := by
                      linear_combination heq₂
                    linarith [(mul_eq_zero.mp this).resolve_left hx₂]
                  have hℓ2 : ℓ ^ 2 = x₁ + x₂ + (a : ℚ) := by
                    have : (x₁ - x₂) * (ℓ ^ 2 - (x₁ + x₂ + (a : ℚ))) = 0 := by linarith
                    linarith [(mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hx12)]
                  linear_combination hd1 - x₁ * hℓ2
              rw [← qClass_mul hx₁ hx₂]
              congr 1
              exact hprod.symm
            · rw [alphaFun_some_ne a b hb _ hx₃]
              have hcne : c ≠ 0 := by
                intro h0; rw [h0, zero_pow (by norm_num)] at hc
                exact mul_ne_zero (mul_ne_zero hx₁ hx₂) hx₃ hc
              have hx3_sq : x₃ = x₁ * x₂ * (c / (x₁ * x₂)) ^ 2 := by
                field_simp; linarith
              rw [← qClass_mul hx₁ hx₂, ← qClass_mul_sq (mul_ne_zero hx₁ hx₂)
                (div_ne_zero hcne (mul_ne_zero hx₁ hx₂))]
              congr 1

noncomputable def alphaHom (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC a b).Point →+ QModSq where
  toFun := alphaFun a b hb
  map_zero' := alphaFun_zero a b hb
  map_add' := alphaFun_add a b hb ht

lemma phiHom_range_eq_alphaHom_ker (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (phiHom a b hb ht).range =
      (alphaHom (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)).ker := by
  let t : ℤ := a ^ 2 - 4 * b
  have ht' : (-2 * a) ^ 2 - 4 * t ≠ 0 := dual_disc_ne a b hb
  ext P'
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, phiHom, alphaHom,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · rintro ⟨P, rfl⟩
    cases P with
    | zero => exact alphaFun_zero _ _ _
    | some x y h =>
      by_cases hx : x = 0
      · rw [EC_eq_T0_of_X_zero a b hb ht h hx, phiFun_T0, alphaFun_zero]
      · rw [phiFun_some_ne a b hb ht h hx]
        by_cases hy : y = 0
        · have hx'0 : phiX x y = 0 := by simp [phiX, hy]
          dsimp only [alphaFun]
          rw [dif_pos hx'0, qClass_eq_zero_iff]
          have heq : x ^ 2 + (a : ℚ) * x + (b : ℚ) = 0 := by
            have := (EC_nonsingular_iff a b hb ht x y).mp h
            rw [hy] at this
            have hfac : x * (x ^ 2 + (a : ℚ) * x + (b : ℚ)) = 0 := by linarith
            exact (mul_eq_zero.mp hfac).resolve_left hx
          refine ⟨2 * x + (a : ℚ), ?_, ?_⟩
          · intro h0
            have : (t : ℚ) = 0 := by
              dsimp only [t]; push_cast
              linear_combination (2 * x + (a : ℚ)) * h0 - 4 * heq
            exact Int.cast_ne_zero.mpr ht this
          · push_cast; linear_combination -4 * heq
        · have hx'ne : phiX x y ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
          rw [alphaFun_some_ne _ _ _ _ hx'ne, qClass_eq_zero_iff]
          exact ⟨y / x, div_ne_zero hy hx, by simp [phiX]; ring⟩
  · intro hα
    cases P' with
    | zero => exact ⟨0, phiFun_zero a b hb ht⟩
    | some x' y' h' =>
      by_cases hx' : x' = 0
      · have hT := EC_eq_T0_of_X_zero (-2 * a) t ht ht' h' hx'
        rw [hT, alphaFun_T0, qClass_eq_zero_iff] at hα
        obtain ⟨s, _, hs⟩ := hα
        let x₁ : ℚ := (-(a : ℚ) + s) / 2
        have hx₁_ne : x₁ ≠ 0 := by
          intro h0
          have : (b : ℚ) = 0 := by
            have htQ : (t : ℚ) = (a : ℚ) ^ 2 - 4 * (b : ℚ) := by dsimp only [t]; push_cast; rfl
            rw [htQ] at hs
            have h1 : s = (a : ℚ) := by dsimp only [x₁] at h0; linarith
            rw [h1] at hs; linarith
          exact Int.cast_ne_zero.mpr hb this
        have hns₁ : (EC a b).Nonsingular x₁ 0 := by
          rw [EC_nonsingular_iff a b hb ht]
          dsimp only [x₁]; push_cast at hs
          have hsq : s ^ 2 = (a : ℚ) ^ 2 - 4 * (b : ℚ) := hs.symm
          ring_nf
          linarith [congrArg (· * (-(a : ℚ) + s)) hsq]
        refine ⟨Affine.Point.some x₁ 0 hns₁, ?_⟩
        rw [hT, phiFun_some_ne a b hb ht hns₁ hx₁_ne]
        exact EC_eq_T0_of_X_zero (-2 * a) t ht ht' _ (by simp [phiX])
      · rw [alphaFun_some_ne _ _ _ h' hx', qClass_eq_zero_iff] at hα
        obtain ⟨w, hw, hx'_eq⟩ := hα
        let x₁ : ℚ := (w ^ 2 - (a : ℚ) + y' / w) / 2
        let x₂ : ℚ := (w ^ 2 - (a : ℚ) - y' / w) / 2
        let y₁ : ℚ := w * x₁
        have heq' : y' ^ 2 = x' ^ 3 + ((-2 * a : ℤ) : ℚ) * x' ^ 2 + (t : ℚ) * x' :=
          (EC_nonsingular_iff (-2 * a) t ht ht' x' y').mp h'
        have hprod : x₁ * x₂ = (b : ℚ) := by
          dsimp only [x₁, x₂]
          rw [hx'_eq] at heq'; dsimp only [t] at heq'; push_cast at heq'
          field_simp
          linarith
        have hx₁_ne : x₁ ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hprod
          exact Int.cast_ne_zero.mpr hb hprod.symm
        have hns₁ : (EC a b).Nonsingular x₁ y₁ := by
          rw [EC_nonsingular_iff a b hb ht]
          have hsum : x₁ + x₂ = w ^ 2 - (a : ℚ) := by dsimp only [x₁, x₂]; ring
          calc y₁ ^ 2 = w ^ 2 * x₁ ^ 2 := by dsimp only [y₁]; ring
            _ = (x₁ + x₂ + (a : ℚ)) * x₁ ^ 2 := by rw [hsum]; ring
            _ = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (x₁ * x₂) * x₁ := by ring
            _ = x₁ ^ 3 + (a : ℚ) * x₁ ^ 2 + (b : ℚ) * x₁ := by rw [hprod]
        refine ⟨Affine.Point.some x₁ y₁ hns₁, ?_⟩
        rw [phiFun_some_ne a b hb ht hns₁ hx₁_ne]
        refine (Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
        · rw [phiX, hx'_eq]; dsimp only [y₁]; field_simp
        · rw [phiY]; dsimp only [y₁]
          have hdiff : x₁ - x₂ = y' / w := by dsimp only [x₁, x₂]; ring
          calc w * x₁ * (x₁ ^ 2 - (b : ℚ)) / x₁ ^ 2
              = w * x₁ * (x₁ ^ 2 - x₁ * x₂) / x₁ ^ 2 := by rw [hprod]
            _ = w * (x₁ - x₂) := by field_simp
            _ = y' := by rw [hdiff]; field_simp

-- ---------------------------------------------------------------------------
-- Section 5: Squarefree decomposition and quartic bound
-- ---------------------------------------------------------------------------

lemma exists_sqfree_rat {x : ℚ} (hx : x ≠ 0) :
    ∃ (d u : ℤ) (v : ℕ), d ≠ 0 ∧ Squarefree d.natAbs ∧ 0 < v ∧
      Nat.Coprime u.natAbs v ∧ x = (d : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 := by
  have hnum_ne : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hden_pos : 0 < x.den := x.pos
  let n : ℕ := x.num.natAbs * x.den
  have hn_pos : 0 < n := Nat.mul_pos (Int.natAbs_pos.mpr hnum_ne) hden_pos
  obtain ⟨d₀, m, hm, hd₀_sf⟩ := Nat.sq_mul_squarefree n
  have hg_pos : 0 < Nat.gcd m x.den := Nat.gcd_pos_of_pos_right m hden_pos
  let u : ℤ := (m / Nat.gcd m x.den : ℕ)
  let v : ℕ := x.den / Nat.gcd m x.den
  have hv_pos : 0 < v :=
    Nat.div_pos (Nat.le_of_dvd hden_pos (Nat.gcd_dvd_right m x.den)) hg_pos
  have hcop : Nat.Coprime u.natAbs v := by
    simpa only [u, Int.natAbs_natCast, v] using Nat.coprime_div_gcd_div_gcd hg_pos
  let d : ℤ := if x.num < 0 then -(d₀ : ℤ) else (d₀ : ℤ)
  have hd₀_ne : d₀ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact hn_pos.ne' hm.symm
  have hd_ne : d ≠ 0 := by
    dsimp only [d]; split_ifs <;> omega
  have hd_sf : Squarefree d.natAbs := by
    dsimp only [d]; split_ifs <;> simpa using hd₀_sf
  have hratio : (u : ℚ) / (v : ℚ) = (m : ℚ) / (x.den : ℚ) := by
    set g := Nat.gcd m x.den
    have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hm_eq : (m : ℚ) = (g : ℚ) * ((m / g : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left m x.den)).symm
    have hden_eq : (x.den : ℚ) = (g : ℚ) * ((x.den / g : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right m x.den)).symm
    change ((m / g : ℕ) : ℚ) / ((x.den / g : ℕ) : ℚ) = (m : ℚ) / (x.den : ℚ)
    rw [hm_eq, hden_eq]
    field_simp
  have hx_eq : x = (d : ℚ) * ((u : ℚ) / (v : ℚ)) ^ 2 := by
    rw [hratio]
    have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
    have hmQ : (m : ℚ) ^ 2 * (d₀ : ℚ) = (x.num.natAbs : ℚ) * (x.den : ℚ) := by
      exact_mod_cast hm
    have hd_num : (d : ℚ) * (m : ℚ) ^ 2 = (x.num : ℚ) * (x.den : ℚ) := by
      dsimp only [d]
      split_ifs with hlt
      · have hnat : (x.num.natAbs : ℤ) = -x.num := Int.ofNat_natAbs_of_nonpos hlt.le
        have hnatQ : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
          rw [show (x.num.natAbs : ℚ) = ((x.num.natAbs : ℤ) : ℚ) by simp, hnat]; push_cast; ring
        push_cast
        linear_combination -hmQ - (x.den : ℚ) * hnatQ
      · have hnat : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (not_lt.mp hlt)
        have hnatQ : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
          rw [show (x.num.natAbs : ℚ) = ((x.num.natAbs : ℤ) : ℚ) by simp, hnat]
        linear_combination hmQ + (x.den : ℚ) * hnatQ
    conv_lhs => rw [← Rat.num_div_den x]
    field_simp
    linear_combination -hd_num
  exact ⟨d, u, v, hd_ne, hd_sf, hv_pos, hcop, hx_eq⟩

lemma rat_int_of_sq_eq_int {q : ℚ} {N : ℤ} (h : q ^ 2 = (N : ℚ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hd : q.den = 1 := by
    have h1 : (q.num : ℚ) ^ 2 = (N : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [← Rat.num_div_den q] at h
      have hne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      field_simp at h
      linarith
    have h2 : q.num ^ 2 = N * (q.den : ℤ) ^ 2 := by exact_mod_cast h1
    have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
      have h3 : (q.den : ℤ) ∣ q.num ^ 2 := ⟨N * (q.den : ℤ), by linarith⟩
      have h4 := Int.natAbs_dvd_natAbs.mpr h3
      simpa only [Int.natAbs_natCast, Int.natAbs_pow] using h4
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
    exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hd]
  simp

lemma sqfree_prime_dvd_b (a b d u : ℤ) (v : ℕ) (z : ℤ)
    (hb : b ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0) (hd_sf : Squarefree d.natAbs)
    (hcop : Nat.Coprime u.natAbs v)
    (hz : z ^ 2 = d * u ^ 2 * (d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 4)) :
    ∀ p ∈ d.natAbs.primeFactors, p ∈ b.natAbs.primeFactors := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_d : p ∣ d.natAbs := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.mem_primeFactors]
  refine ⟨hp_prime, ?_, Int.natAbs_ne_zero.mpr hb⟩
  have hp_ndvd_d2 : ¬ p ^ 2 ∣ d.natAbs := by
    intro h2
    exact hp_prime.not_isUnit (hd_sf p (by simpa [sq] using h2))
  obtain ⟨d₀, hd₀⟩ := Int.natCast_dvd.mpr hp_dvd_d
  have hp_ndvd_d₀ : ¬ p ∣ d₀.natAbs := by
    intro h
    apply hp_ndvd_d2
    have hd2 : ((p : ℤ) ^ 2) ∣ d := by
      rw [hd₀]; obtain ⟨c, hc⟩ := Int.natCast_dvd.mpr h; exact ⟨c, by rw [hc]; ring⟩
    have h4 := Int.natAbs_dvd_natAbs.mpr hd2
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h4
  have hf_d : d.natAbs.factorization p = 1 := by
    have hd₀_ne : d₀.natAbs ≠ 0 := fun h0 => hp_ndvd_d₀ (by simp [h0])
    have hd_nat : d.natAbs = p * d₀.natAbs := by
      have := congrArg Int.natAbs hd₀; simpa [Int.natAbs_mul] using this
    rw [hd_nat, Nat.factorization_mul hp_prime.ne_zero hd₀_ne, Finsupp.add_apply,
      hp_prime.factorization_self, Nat.factorization_eq_zero_of_not_dvd hp_ndvd_d₀, add_zero]
  let K : ℤ := d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 4
  have hK_eq : z ^ 2 = d * u ^ 2 * K := hz
  -- First show p ∤ v
  have hp_ndvd_v : ¬ p ∣ v := by
    intro hp_dvd_v
    have hp_ndvd_u : ¬ p ∣ u.natAbs :=
      fun hpu => hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hp_dvd_v)
    obtain ⟨v₀, hv₀⟩ := hp_dvd_v
    let K₀ : ℤ :=
      d₀ ^ 2 * u ^ 4 + a * (p : ℤ) * d₀ * u ^ 2 * (v₀ : ℤ) ^ 2 + b * (p : ℤ) ^ 2 * (v₀ : ℤ) ^ 4
    have hK_fac : K = (p : ℤ) ^ 2 * K₀ := by
      dsimp only [K, K₀]; rw [hd₀, hv₀]; push_cast; ring
    have hp_ndvd_K₀ : ¬ p ∣ K₀.natAbs := by
      intro h
      have hK₀_dvd : (p : ℤ) ∣ K₀ := Int.natCast_dvd.mpr h
      have hrem : (p : ℤ) ∣
          a * (p : ℤ) * d₀ * u ^ 2 * (v₀ : ℤ) ^ 2 + b * (p : ℤ) ^ 2 * (v₀ : ℤ) ^ 4 :=
        ⟨a * d₀ * u ^ 2 * (v₀ : ℤ) ^ 2 + b * (p : ℤ) * (v₀ : ℤ) ^ 4, by ring⟩
      have h1 : (p : ℤ) ∣ d₀ ^ 2 * u ^ 4 := by
        have : d₀ ^ 2 * u ^ 4 = K₀ -
            (a * (p : ℤ) * d₀ * u ^ 2 * (v₀ : ℤ) ^ 2 + b * (p : ℤ) ^ 2 * (v₀ : ℤ) ^ 4) := by
          dsimp only [K₀]; ring
        rw [this]; exact dvd_sub hK₀_dvd hrem
      have h2 : p ∣ d₀.natAbs ^ 2 * u.natAbs ^ 4 := by
        have := Int.natAbs_dvd_natAbs.mpr h1
        simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] using this
      rcases hp_prime.dvd_mul.mp h2 with hd' | hu'
      · exact hp_ndvd_d₀ (hp_prime.dvd_of_dvd_pow hd')
      · exact hp_ndvd_u (hp_prime.dvd_of_dvd_pow hu')
    have hK₀_ne : K₀ ≠ 0 := fun h0 => hp_ndvd_K₀ (by simp [h0])
    have hnat : z.natAbs ^ 2 = d.natAbs * u.natAbs ^ 2 * p ^ 2 * K₀.natAbs := by
      have h1 : z ^ 2 = d * u ^ 2 * (p : ℤ) ^ 2 * K₀ := by rw [hK_eq, hK_fac]; ring
      have h2 := congrArg Int.natAbs h1
      simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using h2
    have hfac := congrArg (fun n : ℕ => n.factorization p) hnat
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_mul (mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr hd)
        (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hu))) (pow_ne_zero 2 hp_prime.ne_zero))
        (Int.natAbs_ne_zero.mpr hK₀_ne),
      Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hd)
        (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hu))) (pow_ne_zero 2 hp_prime.ne_zero),
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hd)
        (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hu)),
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      hf_d, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_u,
      hp_prime.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_K₀] at hfac
    omega
  -- Now show p ∣ b
  by_contra hp_ndvd_b
  have hp_ndvd_K : ¬ p ∣ K.natAbs := by
    intro h
    have hK_dvd : (p : ℤ) ∣ K := Int.natCast_dvd.mpr h
    have hd_dvd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr hp_dvd_d
    have hrem : (p : ℤ) ∣ d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 := by
      have : d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 =
          d * (d * u ^ 4 + a * u ^ 2 * (v : ℤ) ^ 2) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hd_dvd _
    have hbv : (p : ℤ) ∣ b * (v : ℤ) ^ 4 := by
      have : b * (v : ℤ) ^ 4 = K - (d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2) := by
        dsimp only [K]; ring
      rw [this]; exact dvd_sub hK_dvd hrem
    have hbv' : p ∣ b.natAbs * v ^ 4 := by
      have := Int.natAbs_dvd_natAbs.mpr hbv
      simpa only [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_pow] using this
    rcases hp_prime.dvd_mul.mp hbv' with hpb | hpv4
    · exact hp_ndvd_b hpb
    · exact hp_ndvd_v (hp_prime.dvd_of_dvd_pow hpv4)
  have hK_ne : K ≠ 0 := fun h0 => hp_ndvd_K (by simp [h0])
  have hnat : z.natAbs ^ 2 = d.natAbs * u.natAbs ^ 2 * K.natAbs := by
    have := congrArg Int.natAbs hK_eq
    simpa only [Int.natAbs_pow, Int.natAbs_mul] using this
  have hfac := congrArg (fun n : ℕ => n.factorization p) hnat
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul (mul_ne_zero (Int.natAbs_ne_zero.mpr hd)
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hu))) (Int.natAbs_ne_zero.mpr hK_ne),
    Nat.factorization_mul (Int.natAbs_ne_zero.mpr hd)
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hu)),
    Finsupp.add_apply, Finsupp.add_apply,
    hf_d, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hp_ndvd_K] at hfac
  omega

lemma alphaHom_range_card_le (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (alphaHom a b hb ht).range ≤
      Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
        let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
        let d := if s.1 then -m else m
        ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
          w ^ 2 = d * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / d) * v ^ 4} := by
  let S := {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
    let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
    let d := if s.1 then -m else m
    ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
      w ^ 2 = d * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / d) * v ^ 4}
  let valQ : Bool × ↥(b.natAbs.primeFactors.powerset) → ℚ := fun s =>
    let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
    if s.1 then -m else m
  have valQ_ne : ∀ s, valQ s ≠ 0 := by
    intro s
    dsimp only [valQ]
    have hm : (∏ p ∈ s.2.val, (p : ℚ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp' := Finset.mem_powerset.mp s.2.property hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp').ne_zero
    split_ifs
    · exact neg_ne_zero.mpr hm
    · exact hm
  have hcover : ∀ q : (alphaHom a b hb ht).range, ∃ s : S,
      qClass (valQ s.1) (valQ_ne s.1) = q.1 := by
    rintro ⟨_, ⟨P, rfl⟩⟩
    change ∃ s : S, qClass (valQ s.1) (valQ_ne s.1) = alphaFun a b hb P
    cases P with
    | zero =>
      let s₀ : Bool × ↥(b.natAbs.primeFactors.powerset) :=
        (false, ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
      have hsol : ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
          w ^ 2 = valQ s₀ * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / valQ s₀) * v ^ 4 :=
        ⟨1, 0, 1, Or.inl one_ne_zero, by simp [valQ, s₀]⟩
      refine ⟨⟨s₀, hsol⟩, ?_⟩
      change qClass 1 one_ne_zero = 0
      simpa using qClass_sq one_ne_zero
    | some x y h =>
      by_cases hx : x = 0
      · have hT := EC_eq_T0_of_X_zero a b hb ht h hx
        rw [hT, alphaFun_T0]
        obtain ⟨d₀, k, hk, hd₀_sf⟩ := Nat.sq_mul_squarefree b.natAbs
        have hd₀_dvd : d₀ ∣ b.natAbs := ⟨k ^ 2, by linarith⟩
        have hsub : d₀.primeFactors ∈ b.natAbs.primeFactors.powerset := by
          rw [Finset.mem_powerset]
          intro p hp
          rw [Nat.mem_primeFactors] at hp ⊢
          exact ⟨hp.1, hp.2.1.trans hd₀_dvd, Int.natAbs_ne_zero.mpr hb⟩
        let s₀ : Bool × ↥(b.natAbs.primeFactors.powerset) := (decide (b < 0), ⟨d₀.primeFactors, hsub⟩)
        have hprod : (∏ p ∈ d₀.primeFactors, (p : ℚ)) = (d₀ : ℚ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd₀_sf]
        let d : ℚ := valQ s₀
        have hd_eq : (b : ℚ) = d * (k : ℚ) ^ 2 := by
          dsimp only [d, valQ, s₀]
          rw [hprod]
          have hbk : (k : ℚ) ^ 2 * (d₀ : ℚ) = (b.natAbs : ℚ) := by exact_mod_cast hk
          by_cases hlt : b < 0
          · simp only [hlt, decide_true, ↓reduceIte]
            have hb_nat : (b.natAbs : ℚ) = -(b : ℚ) := by
              have : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hlt.le
              rw [show (b.natAbs : ℚ) = ((b.natAbs : ℤ) : ℚ) by simp, this]; push_cast; ring
            linarith
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hb_nat : (b.natAbs : ℚ) = (b : ℚ) := by
              have : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (not_lt.mp hlt)
              rw [show (b.natAbs : ℚ) = ((b.natAbs : ℤ) : ℚ) by simp, this]
            linarith
        have hk_ne : (k : ℚ) ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num), mul_zero] at hd_eq
          exact Int.cast_ne_zero.mpr hb hd_eq
        have hd_ne : d ≠ 0 := valQ_ne s₀
        have hsol : ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
            w ^ 2 = d * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / d) * v ^ 4 := by
          refine ⟨0, 1, (k : ℚ), Or.inr one_ne_zero, ?_⟩
          rw [hd_eq]; field_simp; ring
        refine ⟨⟨s₀, hsol⟩, ?_⟩
        rw [qClass_congr (Int.cast_ne_zero.mpr hb) (mul_ne_zero hd_ne (pow_ne_zero 2 hk_ne)) hd_eq,
          qClass_mul_sq hd_ne hk_ne]
      · rw [alphaFun_some_ne a b hb h hx]
        obtain ⟨d, u, v, hd_ne, hd_sf, hv_pos, hcop, hx_eq⟩ := exists_sqfree_rat hx
        have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
        have hu_ne : u ≠ 0 := by
          intro h0; subst h0; simp at hx_eq; exact hx hx_eq
        have heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x :=
          (EC_nonsingular_iff a b hb ht x y).mp h
        have hqsq : (y * (v : ℚ) ^ 3) ^ 2 =
            ((d * u ^ 2 * (d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 4) : ℤ) : ℚ) := by
          rw [hx_eq] at heq
          push_cast
          field_simp at heq ⊢
          linarith
        obtain ⟨z, hzQ⟩ := rat_int_of_sq_eq_int hqsq
        have hz_int : z ^ 2 =
            d * u ^ 2 * (d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 4) := by
          have : (z : ℚ) ^ 2 =
              ((d * u ^ 2 * (d ^ 2 * u ^ 4 + a * d * u ^ 2 * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 4) : ℤ) : ℚ) := by
            rw [hzQ, hqsq]
          exact_mod_cast this
        have hsub : d.natAbs.primeFactors ∈ b.natAbs.primeFactors.powerset := by
          rw [Finset.mem_powerset]
          exact sqfree_prime_dvd_b a b d u v z hb hd_ne hu_ne hd_sf hcop hz_int
        let s₀ : Bool × ↥(b.natAbs.primeFactors.powerset) :=
          (decide (d < 0), ⟨d.natAbs.primeFactors, hsub⟩)
        have hprod : (∏ p ∈ d.natAbs.primeFactors, (p : ℚ)) = (d.natAbs : ℚ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sf]
        have hval : valQ s₀ = (d : ℚ) := by
          dsimp only [valQ, s₀]
          rw [hprod]
          by_cases hlt : d < 0
          · simp only [hlt, decide_true, ↓reduceIte]
            have : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hlt.le
            rw [show (d.natAbs : ℚ) = ((d.natAbs : ℤ) : ℚ) by simp, this]; push_cast; ring
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (not_lt.mp hlt)
            rw [show (d.natAbs : ℚ) = ((d.natAbs : ℤ) : ℚ) by simp, this]
        have hdQ_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
        have huQ_ne : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
        have hsol : ∃ u' v' w : ℚ, (u' ≠ 0 ∨ v' ≠ 0) ∧
            w ^ 2 = valQ s₀ * u' ^ 4 + (a : ℚ) * u' ^ 2 * v' ^ 2 +
              ((b : ℚ) / valQ s₀) * v' ^ 4 := by
          rw [hval]
          refine ⟨(u : ℚ), (v : ℚ), (z : ℚ) / ((d : ℚ) * (u : ℚ)), Or.inl huQ_ne, ?_⟩
          have hzQ' : (z : ℚ) ^ 2 =
              (d : ℚ) * (u : ℚ) ^ 2 *
                ((d : ℚ) ^ 2 * (u : ℚ) ^ 4 + (a : ℚ) * (d : ℚ) * (u : ℚ) ^ 2 * (v : ℚ) ^ 2 +
                  (b : ℚ) * (v : ℚ) ^ 4) := by
            exact_mod_cast hz_int
          field_simp
          rw [hzQ']
          ring
        refine ⟨⟨s₀, hsol⟩, ?_⟩
        rw [qClass_congr (valQ_ne s₀) hdQ_ne hval,
          qClass_congr hx (mul_ne_zero hdQ_ne (pow_ne_zero 2 (div_ne_zero huQ_ne hv_ne))) hx_eq,
          qClass_mul_sq hdQ_ne (div_ne_zero huQ_ne hv_ne)]
  choose f hf using hcover
  have hfinj : Function.Injective f := by
    intro q₁ q₂ h
    apply Subtype.ext
    rw [← hf q₁, ← hf q₂, h]
  exact Nat.card_le_card_of_injective f hfinj

lemma phiHom_range_index_le (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (phiHom a b hb ht).range.index ≤
      Nat.card {s : Bool × ↥(Nat.primeFactors (a ^ 2 - 4 * b : ℤ).natAbs).powerset //
        let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
        let d := if s.1 then -m else m
        ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
          w ^ 2 = d * u ^ 4 + ((-2 * a : ℤ) : ℚ) * u ^ 2 * v ^ 2 +
            (((a ^ 2 - 4 * b : ℤ) : ℚ) / d) * v ^ 4} := by
  let t : ℤ := a ^ 2 - 4 * b
  have ht' : (-2 * a) ^ 2 - 4 * t ≠ 0 := dual_disc_ne a b hb
  rw [AddSubgroup.index_eq_card, phiHom_range_eq_alphaHom_ker a b hb ht]
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (alphaHom (-2 * a) t ht ht')).toEquiv]
  exact alphaHom_range_card_le (-2 * a) t ht ht'

-- ---------------------------------------------------------------------------
-- Section 6: Dual isogeny psi : EC (-2*a) t ->+ EC a b and final theorem
-- ---------------------------------------------------------------------------

def scaleVC : VariableChange ℚ := ⟨Units.mk0 2 two_ne_zero, 0, 0, 0⟩

lemma scaleVC_smul (a b : ℤ) : scaleVC • EC (4 * a) (16 * b) = EC a b := by
  rw [variableChange_def]
  ext <;> simp [scaleVC] <;> ring

lemma ec_dual_eq (a b : ℤ) :
    EC (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) = EC (4 * a) (16 * b) := by
  ext <;> simp <;> ring

lemma psi_ns (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x' y' : ℚ} (h' : (EC (-2 * a) (a ^ 2 - 4 * b)).Nonsingular x' y') (hx' : x' ≠ 0) :
    (EC a b).Nonsingular (phiX x' y' / 4) (phiY (a ^ 2 - 4 * b) x' y' / 8) := by
  rw [EC_nonsingular_iff a b hb ht]
  have h1 := phi_ns (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb) h' hx'
  rw [EC_nonsingular_iff (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))
    (dual_disc_ne a b hb) (by
      have : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
        16 * (a ^ 2 - 4 * b) := by ring
      rw [this]; exact mul_ne_zero (by norm_num) ht)] at h1
  push_cast at h1
  field_simp
  linarith

def psiFun (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC (-2 * a) (a ^ 2 - 4 * b)).Point → (EC a b).Point
  | .zero => 0
  | .some x' y' h' =>
    if hx' : x' = 0 then 0
    else Affine.Point.some (phiX x' y' / 4) (phiY (a ^ 2 - 4 * b) x' y' / 8)
      (psi_ns a b hb ht h' hx')

lemma psiFun_zero (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    psiFun a b hb ht 0 = 0 := rfl

lemma psiFun_some_ne (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    {x' y' : ℚ} (h' : (EC (-2 * a) (a ^ 2 - 4 * b)).Nonsingular x' y') (hx' : x' ≠ 0) :
    psiFun a b hb ht (Affine.Point.some x' y' h') =
      Affine.Point.some (phiX x' y' / 4) (phiY (a ^ 2 - 4 * b) x' y' / 8)
        (psi_ns a b hb ht h' hx') := by
  dsimp only [psiFun]
  rw [dif_neg hx']

def dualScaleEquiv (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b))).Point ≃+ (EC a b).Point := by
  let _ := EC_isElliptic a b hb ht
  have ht' := dual_disc_ne a b hb
  have ht'' : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) ≠ 0 := by
    have : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) =
      16 * (a ^ 2 - 4 * b) := by ring
    rw [this]; exact mul_ne_zero (by norm_num) ht
  let _ := EC_isElliptic (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) ht' ht''
  have hsmul : scaleVC⁻¹ • EC a b =
      EC (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * (a ^ 2 - 4 * b)) := by
    rw [ec_dual_eq, inv_smul_eq_iff, scaleVC_smul]
  exact vcAddEquiv scaleVC⁻¹ hsmul

lemma dualScaleEquiv_comp_phi (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0)
    (P : (EC (-2 * a) (a ^ 2 - 4 * b)).Point) :
    dualScaleEquiv a b hb ht (phiHom (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb) P) =
      psiFun a b hb ht P := by
  cases P with
  | zero => rfl
  | some x' y' h' =>
    by_cases hx' : x' = 0
    · dsimp only [phiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, phiFun, psiFun]
      rw [dif_pos hx', dif_pos hx']
      rfl
    · dsimp only [phiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, phiFun, psiFun,
        dualScaleEquiv, vcAddEquiv, vcToFun]
      rw [dif_neg hx', dif_neg hx']
      refine (Affine.Point.some.injEq ..).mpr ⟨?_, ?_⟩
      · simp only [vcX, scaleVC, VariableChange.inv_def, Units.val_inv_eq_inv_val]
        norm_num; ring
      · simp only [vcY, scaleVC, VariableChange.inv_def, Units.val_inv_eq_inv_val]
        norm_num; ring

def psiHom (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (EC (-2 * a) (a ^ 2 - 4 * b)).Point →+ (EC a b).Point where
  toFun := psiFun a b hb ht
  map_zero' := psiFun_zero a b hb ht
  map_add' P Q := by
    rw [← dualScaleEquiv_comp_phi, ← dualScaleEquiv_comp_phi, ← dualScaleEquiv_comp_phi,
      map_add, map_add]

lemma psiHom_ker_card (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    Nat.card (psiHom a b hb ht).ker = 2 := by
  have hker : (psiHom a b hb ht).ker =
      (phiHom (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)).ker := by
    ext P
    simp only [AddMonoidHom.mem_ker, psiHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← dualScaleEquiv_comp_phi, map_eq_zero_iff _ (dualScaleEquiv a b hb ht).injective]
  rw [hker]
  exact phiHom_ker_card (-2 * a) (a ^ 2 - 4 * b) ht (dual_disc_ne a b hb)

lemma psiHom_range_eq_alphaHom_ker (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (psiHom a b hb ht).range = (alphaHom a b hb ht).ker := by
  let t : ℤ := a ^ 2 - 4 * b
  have ht' : (-2 * a) ^ 2 - 4 * t ≠ 0 := dual_disc_ne a b hb
  have ht'' : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * t) ≠ 0 := by
    have : (-2 * (-2 * a)) ^ 2 - 4 * ((-2 * a) ^ 2 - 4 * t) = 16 * t := by ring
    rw [this]; exact mul_ne_zero (by norm_num) ht
  let e := dualScaleEquiv a b hb ht
  have heq : ∀ P : (EC a b).Point,
      alphaHom a b hb ht P = 0 ↔
        alphaHom (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * t) ht' ht'' (e.symm P) = 0 := by
    intro P
    have he_inv : ∀ x y : ℚ,
        vcX scaleVC x = 4 * x ∧ vcY scaleVC x y = 8 * y := fun x y => by
      simp [vcX, vcY, scaleVC]; norm_num
    cases P with
    | zero =>
      change alphaHom a b hb ht 0 = 0 ↔
        alphaHom (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * t) ht' ht'' (e.symm 0) = 0
      simp only [map_zero]
    | some x y h =>
      have hns_img : (EC (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * t)).Nonsingular (4 * x) (8 * y) := by
        have : (EC (4 * a) (16 * b)).IsElliptic := by
          rw [← ec_dual_eq]; exact EC_isElliptic _ _ ht' ht''
        rw [ec_dual_eq]
        have h1 : (scaleVC • EC (4 * a) (16 * b)).Nonsingular x y := by
          rw [scaleVC_smul]; exact h
        have h2 := (vc_nonsingular_iff scaleVC (EC (4 * a) (16 * b)) x y).mpr h1
        rwa [(he_inv x y).1, (he_inv x y).2] at h2
      have hsymm : e.symm (Affine.Point.some x y h) =
          Affine.Point.some (4 * x) (8 * y) hns_img := by
        dsimp only [e, dualScaleEquiv, vcAddEquiv, AddEquiv.symm, vcToFun]
        refine (Affine.Point.some.injEq ..).mpr ?_
        simp only [inv_inv]
        exact he_inv x y
      rw [hsymm]
      by_cases hx : x = 0
      · subst hx
        have h40 : (4 : ℚ) * 0 = 0 := by norm_num
        change alphaFun a b hb (Affine.Point.some 0 y h) = 0 ↔
          alphaFun (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * t) ht'
            (Affine.Point.some (4 * 0) (8 * y) hns_img) = 0
        rw [EC_eq_T0_of_X_zero a b hb ht h rfl,
          EC_eq_T0_of_X_zero (-2 * (-2 * a)) ((-2 * a) ^ 2 - 4 * t) ht' ht'' hns_img h40,
          alphaFun_T0, alphaFun_T0]
        have hb_eq : (((-2 * a) ^ 2 - 4 * t : ℤ) : ℚ) = (b : ℚ) * (4 : ℚ) ^ 2 := by
          dsimp only [t]; push_cast; ring
        have : qClass (((-2 * a) ^ 2 - 4 * t : ℤ) : ℚ) (Int.cast_ne_zero.mpr ht') =
            qClass (b : ℚ) (Int.cast_ne_zero.mpr hb) := by
          simpa only [hb_eq] using qClass_mul_sq (Int.cast_ne_zero.mpr hb) (by norm_num : (4 : ℚ) ≠ 0)
        rw [this]
      · have h4x : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx
        simp only [alphaHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, alphaFun_some_ne _ _ _ _ hx,
          alphaFun_some_ne _ _ _ _ h4x]
        have h4sq : 4 * x = x * (2 : ℚ) ^ 2 := by ring
        have : qClass (4 * x) h4x = qClass x hx := by
          simpa only [h4sq] using qClass_mul_sq hx (by norm_num : (2 : ℚ) ≠ 0)
        rw [this]
  ext P
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, heq P,
    ← AddMonoidHom.mem_ker, ← phiHom_range_eq_alphaHom_ker (-2 * a) t ht ht',
    AddMonoidHom.mem_range]
  constructor
  · rintro ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply]
    exact dualScaleEquiv_comp_phi a b hb ht Q
  · rintro ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    change psiFun a b hb ht Q = P
    rw [← dualScaleEquiv_comp_phi a b hb ht Q, hQ]
    exact e.apply_symm_apply P

lemma psiHom_range_index_le (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (psiHom a b hb ht).range.index ≤
      Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
        let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
        let d := if s.1 then -m else m
        ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧
          w ^ 2 = d * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / d) * v ^ 4} := by
  rw [AddSubgroup.index_eq_card, psiHom_range_eq_alphaHom_ker a b hb ht]
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (alphaHom a b hb ht)).toEquiv]
  exact alphaHom_range_card_le a b hb ht

lemma psiHom_comp_phiHom (a b : ℤ) (hb : b ≠ 0) (ht : a ^ 2 - 4 * b ≠ 0) :
    (psiHom a b hb ht).comp (phiHom a b hb ht) = nsmulAddMonoidHom 2 := by
  let _ := EC_isElliptic a b hb ht
  let t : ℤ := a ^ 2 - 4 * b
  have ht' : (-2 * a) ^ 2 - 4 * t ≠ 0 := dual_disc_ne a b hb
  ext P
  change psiFun a b hb ht (phiFun a b hb ht P) = (2 : ℕ) • P
  rw [two_nsmul]
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x = 0
    · rw [EC_eq_T0_of_X_zero a b hb ht h hx, phiFun_T0, psiFun_zero, T0_add_T0]
    · rw [phiFun_some_ne a b hb ht h hx]
      by_cases hy : y = 0
      · have h2 : Affine.Point.some x y h + Affine.Point.some x y h = 0 :=
          Affine.Point.add_self_of_Y_eq (by rw [EC_negY, hy, neg_zero])
        rw [h2, EC_eq_T0_of_X_zero (-2 * a) t ht ht' _ (by simp [phiX, hy])]
        dsimp only [psiFun, T0]
        rw [dif_pos rfl]
      · have hx' : phiX x y ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        have hny : y ≠ (EC a b).negY x y := by rw [EC_negY]; intro hh; apply hy; linarith
        rw [psiFun_some_ne a b hb ht _ hx', Affine.Point.add_self_of_Y_ne hny]
        have heq : y ^ 2 = x ^ 3 + (a : ℚ) * x ^ 2 + (b : ℚ) * x :=
          (EC_nonsingular_iff a b hb ht x y).mp h
        have hX : phiX (phiX x y) (phiY b x y) / 4 =
            (EC a b).addX x x ((EC a b).slope x x y y) := by
          rw [EC_addX_self a b hb ht h hy]
          dsimp only [phiX, phiY]
          field_simp
        have hY : phiY t (phiX x y) (phiY b x y) / 8 =
            (EC a b).addY x x y ((EC a b).slope x x y y) := by
          rw [EC_addY_self a b hb ht h hy]
          dsimp only [phiX, phiY, t]
          push_cast
          have hev := y_pow_red heq
          field_simp
          ring_nf
          simp only [heq, hev.1]
          ring
        exact (Affine.Point.some.injEq ..).mpr ⟨hX, hY⟩

theorem descent_H3 :
    let C := fun a b : ℤ => Nat.card {s : Bool × ↥(b.natAbs.primeFactors.powerset) //
      let m : ℚ := ∏ p ∈ s.2.val, (p : ℚ)
      let d := if s.1 then -m else m
      ∃ u v w : ℚ, (u ≠ 0 ∨ v ≠ 0) ∧ w ^ 2 = d * u ^ 4 + (a : ℚ) * u ^ 2 * v ^ 2 + ((b : ℚ) / d) * v ^ 4}
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (a b : ℤ),
      b ≠ 0 → a ^ 2 - 4 * b ≠ 0 →
      (∃ v : WeierstrassCurve.VariableChange ℚ, v • E = (⟨0, (a : ℚ), 0, (b : ℚ), 0⟩ : WeierstrassCurve ℚ)) →
      let t : ℤ := a ^ 2 - 4 * b
      let E' : WeierstrassCurve.Affine ℚ := ⟨0, (-2 * (a : ℚ)), 0, (t : ℚ), 0⟩
      ∃ (φ : E.Point →+ E'.Point) (ψ : E'.Point →+ E.Point),
        ψ.comp φ = nsmulAddMonoidHom 2 ∧ Nat.card φ.ker = 2 ∧ Nat.card ψ.ker = 2 ∧
        φ.range.index ≤ C (-2 * a) t ∧ ψ.range.index ≤ C a b := by
  intro C E _ a b hb ht ⟨v, hv⟩ t E'
  let _ := EC_isElliptic a b hb ht
  have heqE' : E' = EC (-2 * a) t := by
    ext <;> simp [E']
  let e : E.Point ≃+ (EC a b).Point := (vcAddEquiv v hv).symm
  let φ₀ : (EC a b).Point →+ (EC (-2 * a) t).Point := phiHom a b hb ht
  let ψ₀ : (EC (-2 * a) t).Point →+ (EC a b).Point := psiHom a b hb ht
  have hgoal :
      ∃ (φ : E.Point →+ (EC (-2 * a) t).Point) (ψ : (EC (-2 * a) t).Point →+ E.Point),
        ψ.comp φ = nsmulAddMonoidHom 2 ∧ Nat.card φ.ker = 2 ∧ Nat.card ψ.ker = 2 ∧
        φ.range.index ≤ C (-2 * a) t ∧ ψ.range.index ≤ C a b := by
    refine ⟨φ₀.comp e.toAddMonoidHom, e.symm.toAddMonoidHom.comp ψ₀, ?_, ?_, ?_, ?_, ?_⟩
    · ext P
      change e.symm (ψ₀ (φ₀ (e P))) = (2 : ℕ) • P
      have h2 := DFunLike.congr_fun (psiHom_comp_phiHom a b hb ht) (e P)
      change ψ₀ (φ₀ (e P)) = (2 : ℕ) • e P at h2
      rw [h2, map_nsmul, e.symm_apply_apply]
    · have hker : Nat.card (φ₀.comp e.toAddMonoidHom).ker = Nat.card φ₀.ker :=
        Nat.card_congr {
          toFun := fun x => ⟨e x.1, x.2⟩
          invFun := fun y => ⟨e.symm y.1, by
            change φ₀ (e (e.symm y.1)) = 0
            rw [e.apply_symm_apply]; exact y.2⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
        }
      rw [hker]
      exact phiHom_ker_card a b hb ht
    · have hker : (e.symm.toAddMonoidHom.comp ψ₀).ker = ψ₀.ker := by
        ext P
        simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe]
        exact map_eq_zero_iff e.symm e.symm.injective
      rw [hker]
      exact psiHom_ker_card a b hb ht
    · have hrange : (φ₀.comp e.toAddMonoidHom).range = φ₀.range := by
        ext Q
        simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_coe]
        exact ⟨fun ⟨P, hP⟩ => ⟨e P, hP⟩, fun ⟨P', hP'⟩ => ⟨e.symm P', by rwa [e.apply_symm_apply]⟩⟩
      rw [hrange]
      simpa only [C] using phiHom_range_index_le a b hb ht
    · have hidx : (e.symm.toAddMonoidHom.comp ψ₀).range.index = ψ₀.range.index := by
        rw [AddSubgroup.index_eq_card, AddSubgroup.index_eq_card]
        refine Nat.card_congr {
            toFun := QuotientAddGroup.lift _
              ((QuotientAddGroup.mk' ψ₀.range).comp e.toAddMonoidHom) (by
                intro P hP
                rw [AddMonoidHom.mem_ker]
                obtain ⟨Q, rfl⟩ := hP
                change QuotientAddGroup.mk (e (e.symm (ψ₀ Q))) = 0
                rw [e.apply_symm_apply, QuotientAddGroup.eq_zero_iff]
                exact ⟨Q, rfl⟩)
            invFun := QuotientAddGroup.lift ψ₀.range
              ((QuotientAddGroup.mk' (e.symm.toAddMonoidHom.comp ψ₀).range).comp
                e.symm.toAddMonoidHom) (by
                intro P hP
                rw [AddMonoidHom.mem_ker]
                obtain ⟨Q, rfl⟩ := hP
                change QuotientAddGroup.mk (e.symm (ψ₀ Q)) = 0
                rw [QuotientAddGroup.eq_zero_iff]
                exact ⟨Q, rfl⟩)
            left_inv := fun q => by
              refine QuotientAddGroup.induction_on q fun P => ?_
              change QuotientAddGroup.mk (e.symm (e P)) = QuotientAddGroup.mk P
              rw [e.symm_apply_apply]
            right_inv := fun q => by
              refine QuotientAddGroup.induction_on q fun P => ?_
              change QuotientAddGroup.mk (e (e.symm P)) = QuotientAddGroup.mk P
              rw [e.apply_symm_apply]
        }
      rw [hidx]
      simpa only [C] using psiHom_range_index_le a b hb ht
  exact heqE'.symm ▸ hgoal

end OMABSDDescent

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R1_H1_R1.H3 := by
  exact OMABSDDescent.descent_H3
