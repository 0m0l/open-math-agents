import OMAStatements.S_mse_1141526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1141526.main := by
  intro G _ _
  refine ⟨Empty, inferInstance,
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl },
    ⟨inferInstance, fun x => x.elim⟩, fun g x => x.elim, fun x => x.elim,
    ∅, isCompact_empty, fun x => x.elim⟩
