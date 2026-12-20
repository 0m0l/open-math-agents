import OMAReductions.R_oeis_a263267_R1_H2_R1
import Mathlib.Tactic.IntervalCases

-- Agent: codex
-- Model: gpt-6

theorem OMA.solution : OMA.R_oeis_a263267_R1_H2_R1.H2 := by
  intro x hl hu
  change 9 ≤ x at hl
  change x < 16 at hu
  interval_cases x
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
