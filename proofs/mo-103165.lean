import OMAStatements.S_mo_103165

/-!
Credit: @ECqwq. The weighted inclusion-exclusion theorem is from Mathlib.
-/

open OMA.S_mo_103165

-- convert to Finset.inclusion_exclusion_sum_inf_compl; tatami is the inf of complements by Finset.mem_inf.
theorem OMA.solution : type_of% @OMA.S_mo_103165.main := fun r A _ w => by
  convert Finset.inclusion_exclusion_sum_inf_compl _ (missing r) _
  ext; simp [tatami, missing, Finset.mem_inf]
  rfl
