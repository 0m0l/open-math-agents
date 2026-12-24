import OMAStatements.S_mo_132842
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨1, 1, -1, Submonoid.one_mem _, ⟨Submonoid.one_mem _, fun j => ⟨1, by simp⟩⟩,
    ⟨by simp [Matrix.mem_unitaryGroup_iff], fun j => ⟨1, by simp⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
    norm_num at this
  · exact spectrum.one_eq
  · rw [← spectrum.neg_eq, spectrum.one_eq]; simp
  · rw [spectrum.one_eq, ← spectrum.neg_eq, spectrum.one_eq]; simp
    norm_num
