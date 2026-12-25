import OMAReductions.R_oeis_a336744_R2_H1_R1
import Mathlib

-- Credit: @pankajarm. Two-digit witnesses for A336744 via PR #292789.
open OMA.S_oeis_a336744 OMA.R_oeis_a336744_R2_H1_R1

theorem OMA.solution : OMA.R_oeis_a336744_R2_H1_R1.H2 := by
  intro b hb
  let t := b / 53
  rcases hb with h | h
  · have hb' : b = 53 * t + 24 := by unfold t; omega
    rw [hb']
    refine cycle_of_digits _ (13*t+6) (34*t+16) (25*t+12) (8*t+4) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals omega
  · have hb' : b = 53 * t + 42 := by unfold t; omega
    rw [hb']
    refine cycle_of_digits _ (20*t+16) (36*t+29) (32*t+26) (6*t+5) ?_ ?_ ?_ ?_ ?_ ?_ (by ring) (by ring)
    all_goals omega
