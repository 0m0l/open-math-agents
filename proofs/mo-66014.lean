import OMAStatements.S_mo_66014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT _ hf S
  let ob := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i, OMA.S_mo_66014.coordinateBasis d i = ob i := fun i => by
    simp [OMA.S_mo_66014.coordinateBasis, ob]
  let E := OMA.S_mo_66014.interpolate (fun i => f (OMA.S_mo_66014.coordinateBasis d i))
  have hEb : ∀ i, E (ob i) = f (ob i) := by
    intro i
    rw [← hb]
    simp [E, OMA.S_mo_66014.interpolate, Module.Basis.constr_basis]
  let D := E - T
  have hDb : ∀ i, ‖D (ob i)‖ ≤ ε := by
    intro i
    have h1 := hf (ob i)
    rw [ob.orthonormal.1 i, mul_one, norm_sub_rev] at h1
    simpa [D, hEb] using h1
  have hD : ‖D‖ ≤ Real.sqrt d * ε := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hv : v = ∑ i, v i • ob i := by
      conv_lhs => rw [← ob.sum_repr v]
      rfl
    have hDv : D v = ∑ i, v i • D (ob i) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [map_smul]
    have h2 : ‖D v‖ ≤ ∑ i, |v i| * ε := by
      rw [hDv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hDb i) (abs_nonneg _)
    have h3 : ∑ i, |v i| ≤ Real.sqrt d * ‖v‖ := by
      have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) (fun i => |v i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at this
      rw [EuclideanSpace.norm_eq]
      simpa [Real.norm_eq_abs, sq_abs] using this
    rw [← Finset.sum_mul] at h2
    calc ‖D v‖ ≤ (∑ i, |v i|) * ε := h2
      _ ≤ (Real.sqrt d * ‖v‖) * ε := mul_le_mul_of_nonneg_right h3 hε
      _ = Real.sqrt d * ε * ‖v‖ := by ring
  have hS : S = (1 / 2 : ℝ) • (E + ContinuousLinearMap.adjoint E) := rfl
  have hadj : ContinuousLinearMap.adjoint S = S := by
    rw [hS, map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    simp
  refine ⟨hadj, ?_⟩
  have hST : S - T = (1 / 2 : ℝ) • (D + ContinuousLinearMap.adjoint D) := by
    simp only [hS, D, map_sub, hT]
    module
  rw [hST, norm_smul]
  have hDa : ‖ContinuousLinearMap.adjoint D‖ = ‖D‖ := LinearIsometryEquiv.norm_map _ _
  calc ‖(1 / 2 : ℝ)‖ * ‖D + ContinuousLinearMap.adjoint D‖
      ≤ (1 / 2) * (‖D‖ + ‖ContinuousLinearMap.adjoint D‖) := by
        rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖D‖ := by rw [hDa]; ring
    _ ≤ Real.sqrt d * ε := hD
