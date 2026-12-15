import OMAStatements.S_mo_489291
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_489291 in
theorem OMA.solution : type_of% @OMA.S_mo_489291.main := by
  intro α f
  refine ⟨fun x => le_refl (f x), fun x y z h1 h2 => le_trans h1 h2,
    fun x y => le_total (f x) (f y), ?_, fun x y => lt_iff_le_not_ge, ?_⟩
  · exact InvImage.wf f Ordinal.lt_wf
  · constructor
    · intro h x y hxy
      exact h x y (le_of_eq hxy) (le_of_eq hxy.symm)
    · intro h x y h1 h2
      exact h (le_antisymm h1 h2)
