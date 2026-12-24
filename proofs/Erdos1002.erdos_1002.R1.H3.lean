import OMAReductions.R_Erdos1002_erdos_1002_R1
import Mathlib

open ProbabilityTheory

theorem OMA.solution : OMA.R_Erdos1002_erdos_1002_R1.H3 := by
  delta OMA.R_Erdos1002_erdos_1002_R1.H3
  intro γ g
  have e : g = cdf _ := (funext (cdf_eq_real _)).symm
  rw [e]
  exact ⟨(cdf _).mono, tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
