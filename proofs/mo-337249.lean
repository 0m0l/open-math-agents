import OMAStatements.S_mo_337249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337249.main := by
  intro V _ _ _ B hB ℓ
  refine ⟨hB.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm ℓ), fun v => ?_⟩
  rw [← hB.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
    InnerProductSpace.toDual_symm_apply]
