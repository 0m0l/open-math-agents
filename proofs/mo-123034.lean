import OMAStatements.S_mo_123034
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_123034.main := by
  intro C _ V _ _
  refine ⟨fun c v w => dist v w, fun _ _ _ => rfl, ?_⟩
  intro c u v
  apply le_antisymm
  · exact (dist_pi_le_iff dist_nonneg).2 fun w => by
      rw [Real.dist_eq]; exact abs_dist_sub_le u v w
  · have := dist_le_pi_dist (fun w => dist u w) (fun w => dist v w) v
    simpa [Real.dist_eq] using this
