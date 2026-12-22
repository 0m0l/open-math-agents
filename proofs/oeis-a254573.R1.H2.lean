import OMAReductions.R_oeis_a254573_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a254573_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel
