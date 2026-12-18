import OMAStatements.S_mo_461506
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_461506.main := by
  intro R M _ _ _ e he
  have hi : IsIdempotentElem e := he
  have hc : IsCompl (LinearMap.range e) (LinearMap.ker e) := LinearMap.IsIdempotentElem.isCompl hi
  refine ⟨hc, hi.one_sub, (LinearMap.IsIdempotentElem.ker_eq_range_one_sub hi).symm,
    (LinearMap.IsIdempotentElem.range_eq_ker_one_sub hi).symm, ?_⟩
  intro x
  obtain ⟨u, hu1, hu2⟩ := Submodule.existsUnique_add_of_isCompl_prod hc x
  exact ⟨u, hu1.symm, fun y hy => hu2 y hy.symm⟩
