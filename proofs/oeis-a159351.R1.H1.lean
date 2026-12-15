import OMAReductions.R_oeis_a159351_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a159351_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ a ∈ [1, 2, 3, 4, 5, 8, 13, 17, 20, 25, 50, 55, 85], _).elim fun a h => ⟨a, 2 * n + 1 - a, h.2⟩
  interval_cases n <;> norm_num
