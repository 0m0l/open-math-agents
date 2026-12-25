import OMAReductions.R_oeis_a336744_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Two-digit witnesses for A336744 via PR #292789.
open OMA.S_oeis_a336744 OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H3 := by
  intro b hb
  obtain ⟨j, rfl | rfl⟩ := hb
  · refine cycle_of_digits (2 * (j + 1) ^ 2 + 6) (j ^ 2 + 3 * j + 2) (j ^ 2)
      (j ^ 2 + j) (j ^ 2 + 4 * j + 4) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2)]
  · refine cycle_of_digits (6 * (j + 1) ^ 2 + 30)
      (3 * j ^ 2 + 3 * j + 2) (3 * j ^ 2 + 12 * j + 17)
      (3 * j ^ 2 + 9 * j + 8) (3 * j ^ 2 + 5) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2)]
