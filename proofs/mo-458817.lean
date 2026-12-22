import OMAStatements.S_mo_458817
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  dsimp only
  simp [integral_const, Measure.real, Real.volume_Ioo]
  intro h
  obtain ⟨δ, hδ, hd⟩ := (Metric.continuousAt_iff.mp h) 1 (by norm_num)
  have hn : δ / 2 ≠ 0 := by positivity
  specialize hd (x := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  norm_num [hn, Real.dist_eq] at hd
