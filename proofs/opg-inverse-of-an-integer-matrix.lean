import OMAStatements.S_opg_inverse_of_an_integer_matrix

-- Reuses the existing two-row parity counterexample.
-- Counterexample d = 2, X = all ones; the type ascription of _ * R = 1 unfolds block for simp.
open Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_inverse_of_an_integer_matrix.main) := fun h => by
  obtain ⟨R, e : of _ * R = 1⟩ := (h 2 _ le_rfl 2 (of 1) (by simp)).2 fun _ _ q => q (.inr 0)
  simp [← ext_iff, mul_apply] at e; omega
