import OMAStatements.S_mo_255393
import Mathlib

/-!
The exponential has modulus one, so the norm of the integrand is (t^2)⁻¹ = t^(-2) for
t > 0. If the integrand were integrable on (0, 1), so would be its norm, hence
t ↦ t^(-2) on (0, 1), which fails since -2 ≤ -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have h1 : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t^(-2:ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_of_nonneg ht.le, Real.rpow_neg ht.le, Real.rpow_two, one_div]
  refine ⟨h1, fun hI => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2:ℝ)) (Set.Ioo (0:ℝ) 1) :=
    MeasureTheory.IntegrableOn.congr_fun (MeasureTheory.Integrable.norm hI)
      (fun t ht => h1 t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  norm_num at h2
