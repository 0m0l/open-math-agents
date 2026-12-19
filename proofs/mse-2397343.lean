import OMAStatements.S_mse_2397343
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2397343.main) := fun h => by
  have := (h 6 {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {0, 4, 5}, {1, 2, 4}} (by decide)).2
    ⟨![0, 1, 1, 1, 0, 2], by decide⟩
  revert this
  unfold OMA.S_mse_2397343.BooleanSatisfiable
  decide

