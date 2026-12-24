import OMAStatements.S_mo_231561
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) / 2, ?_⟩
    field_simp
    linear_combination hu
  · rintro ⟨v, hv⟩
    exact ⟨2 * v + 1, by linear_combination 4 * hv⟩
