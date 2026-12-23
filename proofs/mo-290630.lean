import OMAStatements.S_mo_290630
open OMA.S_mo_290630

-- Idea: one contextual simp call unfolds A, M and the subtypes into real arithmetic and closes all parts but the
-- additive associativity one, which linarith finishes.
theorem OMA.solution : type_of% @OMA.S_mo_290630.main := by
  refine ⟨?_, ?_, ⟨1, 1, ?_⟩, ?_⟩ <;> simp +contextual [A, M, mul_assoc, ExistsUnique, Subtype.ext_iff, add_comm, ← mul_add, add_nonneg, add_left_comm]
  intros
  constructor <;> intro <;> linarith
