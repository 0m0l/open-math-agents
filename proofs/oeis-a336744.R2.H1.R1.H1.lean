import OMAReductions.R_oeis_a336744_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Two-digit witnesses for A336744 via PR #292789.
open OMA.S_oeis_a336744 OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H1 := by
  intro b hb
  let t := b / 17
  rcases hb with h | h
  · have hb' : b = 17 * t + 8 := by unfold t; omega
    rw [hb']
    refine cycle_of_digits _ (2*t+1) (9*t+5) (5*t+3) (3*t+2) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals omega
  · have hb' : b = 17 * t + 15 := by unfold t; omega
    rw [hb']
    refine cycle_of_digits _ (10*t+9) (11*t+10) (13*t+12) (t+1) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals omega
