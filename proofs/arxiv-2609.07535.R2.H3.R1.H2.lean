import OMAReductions.R_arxiv_2609_07535_R2_H3_R1
import Mathlib
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_arxiv_2609_07535_R2_H3_R1.H2 := by
  intro x y o a b c d f g E T hx orth gap hdf hbg hcg hf
  have aux : ‖T‖^2 = x^2*‖d‖^2 + 2*x*⟪d,f⟫ + ‖f‖^2 := by
    unfold T
    rw [norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hx]
    ring
  have dist : ⟪E,g⟫ = x^2*⟪a,g⟫ + (2*x)*⟪b,g⟫ + ⟪c,g⟫ := by
    unfold E
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [norm_add_sq_real, real_inner_smul_right, orth, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_pow, aux, norm_add_sq_real E g, dist]
  linarith only [mul_le_mul_of_nonneg_left gap (sq_nonneg x),
    mul_le_mul_of_nonneg_left hdf hx, mul_le_mul_of_nonneg_left hbg hx, hcg, hf]
