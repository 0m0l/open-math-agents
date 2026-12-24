import OMAStatements.S_mo_137801
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_137801.main := by
  intro X _ s t
  exact ⟨le_min (dimH_mono Set.inter_subset_left) (dimH_mono Set.inter_subset_right), dimH_union s t⟩
