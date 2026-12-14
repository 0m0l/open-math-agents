import OMAStatements.S_arxiv_2511_14757
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y p
  have h1s : 0 < 1 - s := by linarith
  set K : ℝ := 2 * η * (1 - s) with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hfun : (fun z => Real.log (p z)) =
      fun z => Real.log c + (-(‖z - y‖ ^ 2)) * K⁻¹ := by
    funext z
    simp only [p]
    rw [Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp, div_eq_mul_inv]
  have hF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => Real.log c + (-(‖z - y‖ ^ 2)) * K⁻¹)
      (((-1 / K) * 2) • innerSL ℝ (x - y)) x := by
    have h := ((hasFDerivAt_id x).sub_const y).norm_sq
    have h2 := HasFDerivAt.const_add (Real.log c) (HasFDerivAt.mul_const (HasFDerivAt.neg h) K⁻¹)
    refine (show HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log c + (-(‖z - y‖ ^ 2)) * K⁻¹) _ x from h2).congr_fderiv ?_
    ext v
    simp
    ring
  have hG : HasGradientAt (fun z => Real.log (p z)) (((-1 / K) * 2) • (x - y)) x := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt]
    refine hF.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
  rw [hG.gradient, smul_smul, hK]
  have : η * (-1 / (2 * η * (1 - s)) * 2) = -(1 - s)⁻¹ := by field_simp
  rw [this, neg_smul, ← smul_neg, neg_sub]
