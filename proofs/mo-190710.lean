import OMAStatements.S_mo_190710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A J K B hAJ hJK
    refine ⟨sup_le hAJ (Ideal.mul_le_inf.trans inf_le_left), ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro y hy
    have := hJK (Ideal.mul_mem_mul hx hy)
    simpa [smul_eq_mul] using this
  · intro R _ n M D r
    refine ⟨?_, ?_⟩
    · intro hr
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨s • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hs]
    · rintro ⟨C, hC⟩
      have h := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h
      rw [← h]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
