import OMAStatements.S_mo_256685

namespace EtaQuotientAlgebra

private theorem alpha_normal_form (C D : ℂ) (hC : C ≠ 0) (hD : D ≠ 0)
    (h : (C / D + (C / D)⁻¹) ^ 2 ≠ 4) :
    (C / D + (C / D)⁻¹ + 1) / ((C / D + (C / D)⁻¹) ^ 2 - 4) =
      (C * D * (C ^ 2 + C * D + D ^ 2)) / (C ^ 2 - D ^ 2) ^ 2 := by
  let x := C / D + (C / D)⁻¹
  have numerator : x + 1 = (C ^ 2 + C * D + D ^ 2) / (C * D) := by
    dsimp [x]
    rw [inv_div]
    field_simp
    ring
  have denominator : x ^ 2 - 4 = (C ^ 2 - D ^ 2) ^ 2 / (C * D) ^ 2 := by
    dsimp [x]
    rw [inv_div]
    field_simp
    ring
  have noCancel : C ^ 2 - D ^ 2 ≠ 0 := by
    intro eq
    apply h
    change x ^ 2 = 4
    apply sub_eq_zero.mp
    rw [denominator, eq]
    simp
  change (x + 1) / (x ^ 2 - 4) = _
  rw [numerator, denominator]
  field_simp

private theorem beta_normal_form (P Q ζ : ℂ) (hQ : Q ≠ 0) (hζ : ζ ≠ 0)
    (h : (-1 - (P / Q) ^ 2) ^ 2 ≠ 4) :
    (-1 - (P / Q) ^ 2 + 1) / (ζ * ((-1 - (P / Q) ^ 2) ^ 2 - 4)) =
      -(P ^ 2 * Q ^ 2) / (ζ * ((P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2))) := by
  let x := -1 - (P / Q) ^ 2
  have numerator : x + 1 = -(P ^ 2) / Q ^ 2 := by
    dsimp [x]
    field_simp
    ring
  have denominator : x ^ 2 - 4 = ((P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2)) / Q ^ 4 := by
    dsimp [x]
    field_simp
    ring
  have noCancel : (P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2) ≠ 0 := by
    intro eq
    apply h
    change x ^ 2 = 4
    apply sub_eq_zero.mp
    rw [denominator, eq]
    simp
  change (x + 1) / (ζ * (x ^ 2 - 4)) = _
  rw [numerator, denominator]
  field_simp

theorem alpha_from_polynomial (A B C D ζ : ℂ) (hB : B ≠ 0) (hC : C ≠ 0)
    (hD : D ≠ 0) (hζ : ζ ≠ 0) (h : (C / D + (C / D)⁻¹) ^ 2 ≠ 4)
    (identity : A ^ 8 * (C ^ 2 - D ^ 2) ^ 2 +
      16 * ζ * B ^ 8 * C * D * (C ^ 2 + C * D + D ^ 2) = 0) :
    -(1 / (16 * ζ)) * (A / B) ^ 8 =
      (C / D + (C / D)⁻¹ + 1) / ((C / D + (C / D)⁻¹) ^ 2 - 4) := by
  rw [alpha_normal_form C D hC hD h, div_pow]
  have noCancel : C ^ 2 - D ^ 2 ≠ 0 := by
    intro eq
    have denominator : (C / D + (C / D)⁻¹) ^ 2 - 4 = (C ^ 2 - D ^ 2) ^ 2 / (C * D) ^ 2 := by
      rw [inv_div]
      field_simp
      ring
    apply h
    apply sub_eq_zero.mp
    rw [denominator, eq]
    simp
  field_simp
  linear_combination -identity

theorem beta_from_polynomial (A B P Q ζ : ℂ) (hB : B ≠ 0) (hQ : Q ≠ 0) (hζ : ζ ≠ 0)
    (h : (-1 - (P / Q) ^ 2) ^ 2 ≠ 4)
    (identity : A ^ 8 * (P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2) -
      16 * B ^ 8 * P ^ 2 * Q ^ 2 = 0) :
    -(1 / (16 * ζ)) * (A / B) ^ 8 =
      (-1 - (P / Q) ^ 2 + 1) / (ζ * ((-1 - (P / Q) ^ 2) ^ 2 - 4)) := by
  rw [beta_normal_form P Q ζ hQ hζ h, div_pow]
  have noCancel : (P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2) ≠ 0 := by
    intro eq
    have denominator : (-1 - (P / Q) ^ 2) ^ 2 - 4 =
        ((P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2)) / Q ^ 4 := by
      field_simp
      ring
    apply h
    apply sub_eq_zero.mp
    rw [denominator, eq]
    simp
  have leftDenominator : 16 * ζ * B ^ 8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hζ) (pow_ne_zero _ hB)
  calc
    -(1 / (16 * ζ)) * (A ^ 8 / B ^ 8) = -(A ^ 8) / (16 * ζ * B ^ 8) := by
      field_simp
    _ = _ := (div_eq_div_iff leftDenominator (mul_ne_zero hζ noCancel)).2 (by
      linear_combination -ζ * identity)

end EtaQuotientAlgebra

namespace OMA.R_mo_256685_R1

open ModularForm OMA.S_mo_256685

/-- The first equality reduces to a homogeneous polynomial identity in
the shifted eta functions, with no division by a meromorphic function. -/
def H1 : Prop :=
  ∀ τ : ℂ, 0 < τ.im →
    let C := eta ((τ + 2) / 6) * eta ((τ - 3) / 6)
    let D := eta (τ / 6) * eta ((τ - 1) / 6)
    eta τ ^ 8 * (C ^ 2 - D ^ 2) ^ 2 +
      16 * zeta3 * eta (2 * τ) ^ 8 * C * D * (C ^ 2 + C * D + D ^ 2) = 0

/-- After setting τ = 3w, the second equality reduces to a sum of
holomorphic eta products of level 18 and weight 18. -/
def H2 : Prop :=
  ∀ τ : ℂ, 0 < τ.im →
    let P := eta (2 * τ / 3) * eta τ ^ 4 * eta (6 * τ)
    let Q := eta (τ / 3) ^ 2 * eta (2 * τ) ^ 2 * eta (3 * τ) ^ 2
    let multiplier := eta (τ / 3) * eta τ ^ 2 * eta (3 * τ)
    multiplier * (eta τ ^ 8 * (P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2) -
      16 * eta (2 * τ) ^ 8 * P ^ 2 * Q ^ 2) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_256685.main := by
  intro first second τ hτ hα hβ
  let A := eta τ
  let B := eta (2 * τ)
  let C := eta ((τ + 2) / 6) * eta ((τ - 3) / 6)
  let D := eta (τ / 6) * eta ((τ - 1) / 6)
  let P := eta (2 * τ / 3) * eta τ ^ 4 * eta (6 * τ)
  let Q := eta (τ / 3) ^ 2 * eta (2 * τ) ^ 2 * eta (3 * τ) ^ 2
  let M := eta (τ / 3) * eta τ ^ 2 * eta (3 * τ)
  have nonzeroEta {z : ℂ} (h : 0 < z.im) : eta z ≠ 0 := eta_ne_zero h
  have hB : B ≠ 0 := nonzeroEta (by simp [Complex.mul_im]; linarith)
  have hC : C ≠ 0 := mul_ne_zero (nonzeroEta (by norm_num [Complex.div_im]; linarith))
    (nonzeroEta (by norm_num [Complex.div_im]; linarith))
  have hD : D ≠ 0 := mul_ne_zero (nonzeroEta (by norm_num [Complex.div_im]; linarith))
    (nonzeroEta (by norm_num [Complex.div_im]; linarith))
  have third : eta (τ / 3) ≠ 0 := nonzeroEta (by norm_num [Complex.div_im]; linarith)
  have triple : eta (3 * τ) ≠ 0 := nonzeroEta (by simp [Complex.mul_im]; linarith)
  have hQ : Q ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ third) (pow_ne_zero _ hB))
    (pow_ne_zero _ triple)
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero third (pow_ne_zero _ (nonzeroEta hτ))) triple
  have hζ : zeta3 ≠ 0 := Complex.exp_ne_zero _
  have identity₁ : A ^ 8 * (C ^ 2 - D ^ 2) ^ 2 +
      16 * zeta3 * B ^ 8 * C * D * (C ^ 2 + C * D + D ^ 2) = 0 := first τ hτ
  have withMultiplier : M * (A ^ 8 * (P ^ 2 - Q ^ 2) * (P ^ 2 + 3 * Q ^ 2) -
      16 * B ^ 8 * P ^ 2 * Q ^ 2) = 0 := second τ hτ
  have identity₂ := (mul_eq_zero.mp withMultiplier).resolve_left hM
  have eq₁ : -(1 / (16 * zeta3)) * (A / B) ^ 8 =
      (alpha τ + 1) / (alpha τ ^ 2 - 4) :=
    EtaQuotientAlgebra.alpha_from_polynomial A B C D zeta3 hB hC hD hζ hα identity₁
  have eq₂ : -(1 / (16 * zeta3)) * (A / B) ^ 8 =
      (beta τ + 1) / (zeta3 * (beta τ ^ 2 - 4)) :=
    EtaQuotientAlgebra.beta_from_polynomial A B P Q zeta3 hB hQ hζ hβ identity₂
  exact ⟨eq₁, eq₁.symm.trans eq₂⟩

end OMA.R_mo_256685_R1
