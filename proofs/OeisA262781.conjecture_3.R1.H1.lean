import OMAReductions.R_OeisA262781_conjecture_3_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA262781_conjecture_3_R1.H1 := by
  intro n _ _
  refine (?_ : ∃ y ≤ 38, ∃ x ≤ 22, ∃ p ≤ 7, _).elim fun y h => h.2.elim fun x h => h.2.elim fun p h => ⟨p, x, y, h.2⟩
  interval_cases n <;> decide +kernel
