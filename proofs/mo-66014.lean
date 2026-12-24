import OMAStatements.S_mo_66014
import Mathlib

open OMA.S_mo_66014 in
theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT hT1 hf
  intro S
  set est := interpolate (fun i => f (coordinateBasis d i)) with hest
  have hSdef : S = (1 / 2 : ℝ) • (est + est.adjoint) := rfl
  have hS : S.adjoint = S := by
    rw [hSdef]; simp [map_add, map_smul, add_comm]
  set E := est - T with hE
  refine ⟨hS, ?_⟩
  have hEi : ∀ i, ‖E ((EuclideanSpace.basisFun (Fin d) ℝ) i)‖ ≤ ε := by
    intro i
    have h1 : est ((EuclideanSpace.basisFun (Fin d) ℝ) i) = f ((EuclideanSpace.basisFun (Fin d) ℝ) i) := by
      simp [hest, interpolate, coordinateBasis]
    have := hf ((EuclideanSpace.basisFun (Fin d) ℝ) i)
    simp only [hE, ContinuousLinearMap.sub_apply, h1]
    rw [norm_sub_rev]
    simpa using this
  have hEn : ‖E‖ ≤ Real.sqrt d * ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : v = ∑ i, v i • (EuclideanSpace.basisFun (Fin d) ℝ) i := by
      ext k; simp [Pi.single_apply]
    have h2 : ‖E v‖ ≤ ∑ i, |v i| * ε := by
      calc ‖E v‖ = ‖∑ i, v i • E ((EuclideanSpace.basisFun (Fin d) ℝ) i)‖ := by
            conv_lhs => rw [hv]
            simp [map_sum]
        _ ≤ ∑ i, ‖v i • E ((EuclideanSpace.basisFun (Fin d) ℝ) i)‖ := norm_sum_le _ _
        _ ≤ ∑ i, |v i| * ε := by
            apply Finset.sum_le_sum; intro i _
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hEi i) (abs_nonneg _)
    have h3 : (∑ i, |v i|) ≤ Real.sqrt d * ‖v‖ := by
      have h4 : (∑ i, |v i|) ^ 2 ≤ (Finset.univ : Finset (Fin d)).card * ∑ i, |v i| ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have h5 : ∑ i, |v i| ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      rw [h5] at h4
      simp only [Finset.card_univ, Fintype.card_fin] at h4
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact h4
    rw [← Finset.sum_mul] at h2
    calc ‖E v‖ ≤ (∑ i, |v i|) * ε := h2
      _ ≤ (Real.sqrt d * ‖v‖) * ε := mul_le_mul_of_nonneg_right h3 hε
      _ = Real.sqrt d * ε * ‖v‖ := by ring
  have hEa : ‖E.adjoint‖ = ‖E‖ := ContinuousLinearMap.adjoint.norm_map E
  have hdiff : S - T = (1 / 2 : ℝ) • (E + E.adjoint) := by
    have : E.adjoint = est.adjoint - T := by
      simp only [hE, map_sub, hT]
    rw [this, hSdef, hE]
    module
  rw [hdiff, norm_smul]
  have := norm_add_le E E.adjoint
  rw [hEa] at this
  have h6 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [h6]
  linarith
