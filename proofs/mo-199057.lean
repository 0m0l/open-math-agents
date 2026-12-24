import OMAStatements.S_mo_199057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199057.main := by
  intro A _ _ _ h1 h2
  refine ⟨fun I => ?_⟩
  exact Ideal.FG.of_FG_map_of_faithfullyFlat (S := AdicCompletion (IsLocalRing.maximalIdeal A) A) (IsNoetherian.noetherian _)
