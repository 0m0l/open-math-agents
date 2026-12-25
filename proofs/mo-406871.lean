import OMAStatements.S_mo_406871

/-!
Source: https://mathoverflow.net/questions/406871
Credit: @Kay0k1

Rank-one free coefficient case of the genus comparison, including the point: for any commutative coefficient algebra the tensor comparison is an equivalence with explicit inverse. Ungraded algebra only, not a theorem on arbitrary spaces.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406871.main := by
  intro R S _ _ _
  refine ⟨TensorProduct.lid R S, ?_, ?_⟩
  · intro r s
    rw [TensorProduct.lid_tmul, Algebra.smul_def]
  · intro s
    rfl
