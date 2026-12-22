import OMAReductions.R_mo_258842_R1_H2_R1
import Mathlib

-- Credit: @wqty123

theorem OMA.solution : OMA.R_mo_258842_R1_H2_R1.H1 := by
  intro rel level hempty _ _
  refine ⟨∅, MeasurableSet.empty, ?_⟩
  intro j s hs
  rw [hempty j] at hs
  simp at hs
