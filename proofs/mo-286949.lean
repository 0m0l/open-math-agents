import OMAStatements.S_mo_286949
import Mathlib
-- Credit: @pankajarm

open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_286949.main := by
  refine ⟨?_, ?_⟩
  · intro X _ U ι V
    exact inf_iSup_eq U V
  · intro X Y _ _ f hf
    refine ⟨Opens.comap ⟨f, hf⟩, map_bot _, map_top _, fun U V => map_inf _ U V, ?_⟩
    intro ι V
    exact map_iSup _ V
