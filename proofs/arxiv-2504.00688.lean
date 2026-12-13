import OMAStatements.S_arxiv_2504_00688
open OMA.S_arxiv_2504_00688

open MeasureTheory
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00688.main := by
  intro Ω V _ _ _ μ τ hτ ρ₀ ρ₁ v₀ v₁ hEnergy hIncrement
  rw [← integral_add hEnergy hIncrement]
  apply integral_congr_ae
  filter_upwards [] with x
  have hnorm :
      ‖v₁ x - v₀ x‖ ^ 2 =
        ‖v₁ x‖ ^ 2 - 2 * ⟪v₀ x, v₁ x⟫_ℝ + ‖v₀ x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (v₁ x - v₀ x), inner_sub_left,
      inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (v₁ x) (v₀ x)]
    ring
  simp only [step, kinetic, smul_eq_mul, inner_add_left, real_inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, hnorm]
  field_simp [ne_of_gt hτ]
  ring
