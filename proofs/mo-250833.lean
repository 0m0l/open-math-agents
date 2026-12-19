import OMAStatements.S_mo_250833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250833.main := by
  intro Ω ι τ E _ _ _ X hX
  refine ⟨OMA.S_mo_250833.natural X, fun t => rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i, u, -, B, hB, rfl⟩
    exact hX i u hB
  · intro s t hst
    apply MeasurableSpace.generateFrom_mono
    rintro _ ⟨i, u, hu, B, hB, rfl⟩
    exact ⟨i, u, hu.trans hst, B, hB, rfl⟩
  · intro i t B hB
    exact MeasurableSpace.measurableSet_generateFrom ⟨i, t, le_rfl, B, hB, rfl⟩
  · intro G hG hGX t
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i, u, hu, B, hB, rfl⟩
    exact hG hu _ (hGX i u hB)
