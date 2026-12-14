import OMAReductions.R_OeisA34693_exists_k_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA34693_exists_k_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ k ∈ [1, 2, 4, 6, 12, 18, 24, 30, 42, 52, 60, 78, 86, 126], _).imp fun _ => (·.2)
  interval_cases n <;> norm_num
