import OMAStatements.S_mo_449394

/-!
Source: https://mathoverflow.net/questions/449394
Credit: @Kay0k1

Explicit A1 surface model xy=z squared: the two standard resolution charts cover the surface. Affine chart coordinates only; no SCFT identification or catalogue.
-/

open OMA.S_mo_449394

theorem OMA.solution : type_of% @OMA.S_mo_449394.main := by
  intro x y z h
  by_cases hx : x = 0
  · subst x
    have hz : z = 0 := by simpa using (show z^2 = 0 by rw [← h,zero_mul])
    exact Or.inr ⟨0,by simp [hz],by simp⟩
  · left
    refine ⟨z/x,by field_simp,?_⟩
    field_simp
    linear_combination h
