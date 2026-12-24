import OMAStatements.S_mo_402240
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_402240 in
theorem OMA.hh_det (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    LinearMap.det (householder u) = -1 := by
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (householder u) =
      1 + Matrix.replicateCol (Fin 1) (fun i => -2 * u i) * Matrix.replicateRow (Fin 1) (fun i => u i) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [householder, Matrix.one_apply, EuclideanSpace.inner_single_right, Matrix.mul_apply]
    ring
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, hm]
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow _ _).trans ?_
  have h2 : ∑ i, u i * u i = 1 := by
    have := EuclideanSpace.norm_eq u
    rw [hu] at this
    have h3 := congrArg (· ^ 2) this
    simp only [one_pow] at h3
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h3
    rw [h3]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [dotProduct]
  have : ∑ i, u i * (-2 * u i) = -2 * ∑ i, u i * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h2]; norm_num

open OMA.S_mo_402240 in
theorem OMA.solution : type_of% @OMA.S_mo_402240.main := by
  intro n u hu
  have hi : ∀ v, inner ℝ u (householder u v) = - inner ℝ u v := by
    intro v
    simp only [householder, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
    ring
  refine ⟨?_, ?_, ?_, OMA.hh_det n u hu⟩
  · ext1 v
    simp [householder, inner_neg_left]
  · intro v
    have h : ‖householder u v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [householder, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, hu,
        real_inner_comm]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  · ext1 v
    have := hi v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have e : householder u (householder u v) =
        householder u v - (2 * inner ℝ u (householder u v)) • u := rfl
    rw [e, this]
    have e2 : householder u v = v - (2 * inner ℝ u v) • u := rfl
    rw [e2, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
