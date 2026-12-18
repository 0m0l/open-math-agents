import OMAStatements.S_mo_123034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_123034.main := by
  intro Component _ Vertex _ _
  refine ⟨fun c v w => dist v w, fun _ _ _ => rfl, fun c u v => ?_⟩
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).2 fun w => ?_
    rw [Real.dist_eq]; exact abs_dist_sub_le u v w
  · have := dist_le_pi_dist (fun w => dist u w) (fun w => dist v w) v
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using this
