import OMAReductions.R_Erdos414_erdos_414_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ i < 40, _).elim fun i h => ⟨i, 38, h.2⟩
  interval_cases n <;> decide +kernel
