import OMAStatements.S_mo_26250
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_26250.main := by
  intro G A _ _ a t φ h
  rw [h]
  refine ⟨by simp [pow_two], ?_⟩
  have h2 : φ a = (φ a)⁻¹ := by
    have := congrArg φ h
    simpa [map_mul, mul_comm] using this
  rw [pow_two, map_mul]
  nth_rewrite 1 [h2]
  simp
