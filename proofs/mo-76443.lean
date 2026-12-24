import OMAStatements.S_mo_76443
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_76443.main := by
  intro A _ M _ _
  refine ⟨fun I J K => ?_, fun I U V => ?_, fun U => ?_, fun U V W => ?_, fun U V => ?_⟩
  · rw [Ideal.mul_le]
    constructor
    · intro h r hr
      rw [Submodule.mem_colon]
      intro s hs
      exact h r hr s hs
    · intro h r hr s hs
      exact Submodule.mem_colon.mp (h hr) s hs
  · rw [Submodule.smul_le]
    constructor
    · intro h r hr
      rw [Submodule.mem_colon]
      intro s hs
      exact h r hr s hs
    · intro h r hr s hs
      exact Submodule.mem_colon.mp (h hr) s hs
  · intro r _
    rw [Submodule.mem_colon]
    intro s hs
    exact U.smul_mem r hs
  · rw [Ideal.mul_le]
    intro r hr s hs
    rw [Submodule.mem_colon]
    intro u hu
    rw [mul_smul]
    exact Submodule.mem_colon.mp hr _ (Submodule.mem_colon.mp hs u hu)
  · exact (Submodule.annihilator_map_mkQ_eq_colon).symm
