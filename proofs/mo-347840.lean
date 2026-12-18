import OMAStatements.S_mo_347840
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  refine ⟨ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, ?_, ContinuousMap.id ℝ, ?_⟩
  · intro h
    exact not_isOpen_singleton (0:ℝ) (isOpen_discrete _)
  · intro h
    exact not_isOpen_singleton (0:ℝ) (isOpen_discrete _)
  · intro X _ _ _ K hK
    simpa [ContinuousMap.comp_id] using hK
