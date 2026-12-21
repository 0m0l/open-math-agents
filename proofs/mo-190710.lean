import OMAStatements.S_mo_190710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A J K B hAJ hJK
    refine ⟨sup_le hAJ Ideal.mul_le_left, fun x hx => ?_⟩
    rw [Submodule.mem_colon]
    intro k hk
    exact hJK (Ideal.mul_mem_mul hx hk)
  · intro R _ n M D r
    constructor
    · intro hr
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      refine ⟨t • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, mul_comm]
    · rintro ⟨C, hC⟩
      have := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at this
      rw [← this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
