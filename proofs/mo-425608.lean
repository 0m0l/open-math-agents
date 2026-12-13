import OMAStatements.S_mo_425608
import Mathlib

/-!
Pointwise, with w = f ^ (p - 2), s = H ^ σ, the difference of the two sides is
w * (η⁻¹ * (b - 2 η f a / H) ^ 2 + 4 η a ^ 2 f (s - f) / H ^ 2) ≥ 0 (Cauchy-Schwarz
for the inner product, f ≤ s); then integrate the pointwise bound.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_425608.main := by
  intro M E _ _ _ μ H f gradH gradf p σ η hp _ _ hη hH hf0 hfH A B R hA hB hR
  have hpt : ∀ x, R x ≤ 4 * η * A x + η⁻¹ * B x := by
    intro x
    show 4 / H x * f x ^ (p - 1) * inner ℝ (gradf x) (gradH x) ≤
      4 * η * (f x ^ (p - 1) / H x ^ (2 - σ) * ‖gradH x‖ ^ 2) +
        η⁻¹ * (f x ^ (p - 2) * ‖gradf x‖ ^ 2)
    have hh := hH x
    have hφ0 := hf0 x
    have hφs := hfH x
    have hin : inner ℝ (gradf x) (gradH x) ≤ ‖gradf x‖ * ‖gradH x‖ := real_inner_le_norm _ _
    have e2 : H x ^ (2 - σ) = H x ^ 2 / H x ^ σ := by
      rw [Real.rpow_sub hh, Real.rpow_two]
    rcases hφ0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by linarith)]
      have n1 : 0 ≤ (0:ℝ) ^ (p - 2) * ‖gradf x‖ ^ 2 :=
        mul_nonneg (Real.rpow_nonneg le_rfl _) (sq_nonneg _)
      have n2 : 0 ≤ η⁻¹ * ((0:ℝ) ^ (p - 2) * ‖gradf x‖ ^ 2) :=
        mul_nonneg (inv_nonneg.mpr hη.le) n1
      have z1 : 4 / H x * 0 * inner ℝ (gradf x) (gradH x) = 0 := by ring
      have z2 : 4 * η * (0 / H x ^ (2 - σ) * ‖gradH x‖ ^ 2) = 0 := by ring
      linarith
    · have e1 : f x ^ (p - 1) = f x ^ (p - 2) * f x := by
        rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
      have hw : 0 < f x ^ (p - 2) := Real.rpow_pos_of_pos hpos _
      rw [e1, e2, div_div_eq_mul_div]
      set w := f x ^ (p - 2)
      set s := H x ^ σ
      set a := ‖gradH x‖
      set b := ‖gradf x‖
      set t := inner ℝ (gradf x) (gradH x)
      set h := H x
      set φ := f x
      have k1 : 4 / h * (w * φ) * t ≤ 4 / h * (w * φ) * (b * a) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
      have iden : 4 * η * (w * φ * s / h ^ 2 * a ^ 2) + η⁻¹ * (w * b ^ 2)
          - 4 / h * (w * φ) * (b * a)
          = w * (η⁻¹ * (b - 2 * η * φ / h * a) ^ 2 + 4 * η * a ^ 2 * φ * (s - φ) / h ^ 2) := by
        linear_combination (4 * w * φ * a * b / h - 4 * w * η * φ ^ 2 * a ^ 2 / h ^ 2) *
          (mul_inv_cancel₀ hη.ne')
      have nn : 0 ≤ w * (η⁻¹ * (b - 2 * η * φ / h * a) ^ 2
          + 4 * η * a ^ 2 * φ * (s - φ) / h ^ 2) :=
        mul_nonneg hw.le (add_nonneg (mul_nonneg (inv_nonneg.mpr hη.le) (sq_nonneg _))
          (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            hpos.le) (sub_nonneg.mpr hφs)) (sq_nonneg _)))
      linarith
  have hA' := hA.const_mul (4 * η)
  have hB' := hB.const_mul η⁻¹
  calc ∫ x, R x ∂μ ≤ ∫ x, (4 * η * A x + η⁻¹ * B x) ∂μ := integral_mono hR (hA'.add hB') hpt
    _ = 4 * η * (∫ x, A x ∂μ) + η⁻¹ * (∫ x, B x ∂μ) := by
      rw [integral_add hA' hB', integral_const_mul, integral_const_mul]
