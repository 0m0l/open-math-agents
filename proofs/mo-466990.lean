import OMAStatements.S_mo_466990
import Mathlib
-- Credit: @pankajarm
open scoped InnerProductSpace ZeroAtInfty in
theorem OMA.solution : type_of% @OMA.S_mo_466990.main := by
  intro X H _ _ _ _ _ _ feature B hB hfeat test htest
  let Tl : H →ₗ[ℝ] C₀(X, ℝ) :=
    { toFun := test
      map_add' := fun h₁ h₂ => by
        ext x; simp [htest, inner_add_right]
      map_smul' := fun r h => by
        ext x; simp [htest, inner_smul_right] }
  have hTbound : ∀ h, ‖Tl h‖ ≤ B * ‖h‖ := by
    intro h
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    show ‖test h x‖ ≤ B * ‖h‖
    rw [htest]
    calc ‖⟪feature x, h⟫_ℝ‖ ≤ ‖feature x‖ * ‖h‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖h‖ := by gcongr; exact hfeat x
  let T : H →L[ℝ] C₀(X, ℝ) := Tl.mkContinuous B hTbound
  have hT : ∀ h, T h = test h := fun h => rfl
  have hTn : ‖T‖ ≤ B := LinearMap.mkContinuous_norm_le _ hB _
  let ml : StrongDual ℝ C₀(X, ℝ) →ₗ[ℝ] H :=
    { toFun := fun μ => (InnerProductSpace.toDual ℝ H).symm (μ.comp T)
      map_add' := fun μ ν => by simp [ContinuousLinearMap.add_comp]
      map_smul' := fun r μ => by simp [ContinuousLinearMap.smul_comp] }
  have hmb : ∀ μ, ‖ml μ‖ ≤ B * ‖μ‖ := by
    intro μ
    show ‖(InnerProductSpace.toDual ℝ H).symm (μ.comp T)‖ ≤ B * ‖μ‖
    rw [LinearIsometryEquiv.norm_map]
    calc ‖μ.comp T‖ ≤ ‖μ‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖μ‖ * B := by gcongr
      _ = B * ‖μ‖ := mul_comm _ _
  let mean : StrongDual ℝ C₀(X, ℝ) →L[ℝ] H := ⟨ml, AddMonoidHomClass.continuous_of_bound ml B hmb⟩
  have hmean : ∀ μ h, ⟪mean μ, h⟫_ℝ = μ (test h) := by
    intro μ h
    show ⟪(InnerProductSpace.toDual ℝ H).symm (μ.comp T), h⟫_ℝ = μ (test h)
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  refine ⟨mean, hmean, fun μ => ?_, ?_⟩
  · have := hmb μ
    calc ‖mean μ‖ = ‖ml μ‖ := rfl
      _ ≤ B * ‖μ‖ := this
      _ = ‖μ‖ * B := mul_comm _ _
  · apply WeakBilin.continuous_of_continuous_eval
    intro y
    set v := (InnerProductSpace.toDual ℝ H).symm y
    have hy : ∀ z, y z = ⟪v, z⟫_ℝ := by
      intro z
      rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    have : (fun μ : WeakDual ℝ C₀(X, ℝ) => y (mean μ.toStrongDual)) =
        fun μ => μ (test v) := by
      funext μ
      rw [hy, real_inner_comm, hmean]
      rfl
    show Continuous (fun μ : WeakDual ℝ C₀(X, ℝ) => y (mean μ.toStrongDual))
    rw [this]
    exact WeakDual.eval_continuous _
