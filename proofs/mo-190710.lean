import OMAStatements.S_mo_190710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  constructor
  · intro R _ A J K B hA hB
    constructor
    · exact sup_le hA Ideal.mul_le_left
    · intro x hx
      rw [Submodule.mem_colon]
      intro y hy
      exact hB (Ideal.mul_mem_mul hx hy)
  · intro R _ n M
    dsimp
    intro r
    constructor
    · intro hr
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨a • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate]
      simp [smul_smul]
    · rintro ⟨C, hC⟩
      apply Ideal.mem_span_singleton.mpr
      refine ⟨C.det, ?_⟩
      have h := congrArg Matrix.det hC
      simpa [Matrix.det_mul, Matrix.det_smul] using h.symm
