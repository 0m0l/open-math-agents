import OMAStatements.S_mo_80562
import Mathlib

/-!
The integrand has norm one, so every integral is bounded in norm by the total mass `η.real univ`
(this holds also when `η` is infinite, since then the real mass is `0`). But `log (1 / x)` is
unbounded on `(0, 1/2]`: at `x = exp (-(M + 1))` it equals `M + 1`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_80562.main := by
  rintro ⟨η, hη⟩
  have hbound : ∀ x : ℝ,
      ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂η‖ ≤ η.real Set.univ := by
    intro x
    calc ‖∫ t : ℝ, Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) ∂η‖
        ≤ ∫ t : ℝ, ‖Complex.exp (Complex.I * ((t * x : ℝ) : ℂ))‖ ∂η :=
          norm_integral_le_integral_norm _
      _ = ∫ _t : ℝ, (1 : ℝ) ∂η := by
          congr 1
          funext t
          exact Complex.norm_exp_I_mul_ofReal (t * x)
      _ = η.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_one]
  have hM : 0 ≤ η.real Set.univ := measureReal_nonneg
  set M : ℝ := η.real Set.univ with hMdef
  have h2 : (2 : ℝ) ≤ Real.exp (M + 1) := by
    have := Real.add_one_le_exp (M + 1)
    linarith
  have hxpos : 0 < Real.exp (-(M + 1)) := Real.exp_pos _
  have hxle : Real.exp (-(M + 1)) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    calc (Real.exp (M + 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have hlog : Real.log (1 / |Real.exp (-(M + 1))|) = M + 1 := by
    rw [abs_of_pos hxpos, one_div, Real.log_inv, Real.log_exp, neg_neg]
  have key := hbound (Real.exp (-(M + 1)))
  rw [hη _ hxpos hxle, hlog, Complex.norm_real, Real.norm_eq_abs] at key
  have := le_abs_self (M + 1)
  linarith
