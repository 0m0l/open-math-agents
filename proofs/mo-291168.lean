import OMAStatements.S_mo_291168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291168.main := by
  intro μ S hS hv hμ hat
  have hms : μ.MutuallySingular MeasureTheory.volume := ⟨Sᶜ, hS.compl, hμ, by rwa [compl_compl]⟩
  refine ⟨hms, ⟨hat⟩, ?_⟩
  intro ν hle hac
  have h1 : ν Sᶜ = 0 := le_antisymm (hμ ▸ hle Sᶜ) zero_le
  have h2 : ν S = 0 := hac hv
  rw [← MeasureTheory.Measure.measure_univ_eq_zero, ← MeasureTheory.measure_add_measure_compl hS, h1, h2, add_zero]
