import OMAStatements.S_mo_321119
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_321119.main := by
  intro k S A Q _ _ _ _ _ _ _ f g hf hg hfg
  refine ⟨LinearMap.dualMap_injective_of_surjective hg,
    LinearMap.dualMap_surjective_of_injective hf, ?_⟩
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    hfg]
