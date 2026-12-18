import OMAStatements.S_mo_345287
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345287.main) := by
  intro h
  have hne : (1 : ℂˣ) ≠ -1 := by
    intro e
    have := congrArg (fun u : ℂˣ => (u : ℂ)) e
    norm_num at this
  have key : OMA.S_mo_345287.ccMap (Finsupp.single 1 1) =
      OMA.S_mo_345287.ccMap (Finsupp.single (-1) 1) := by
    simp [OMA.S_mo_345287.ccMap]
  have := h key
  rw [Finsupp.single_left_inj (by norm_num)] at this
  exact hne this
