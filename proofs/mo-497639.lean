import OMAStatements.S_mo_497639

open Matrix OMA.S_mo_497639

-- The integral form with a 1/2 off the diagonal has adjugate entry -1/4 at (0, 0), which is not an integer.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497639.main) := fun h => by
  have ha : IntegralForm !![1, 0, 0; 0, 0, 1/2; 0, 1/2, 0] := by simp [IntegralForm, Fin.forall_fin_succ, eq_comm, IsSymm.ext_iff]
  obtain ⟨z, hz⟩ := (h _ _ ha ha).1.2.1 0
  simp [adjugate_fin_three] at hz
  field_simp at hz
  norm_cast at hz
  omega
