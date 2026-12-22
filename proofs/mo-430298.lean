import OMAStatements.S_mo_430298

open OMA.S_mo_430298

theorem OMA.solution : type_of% @OMA.S_mo_430298.main := by
  intro V _ _ _ K hK r _
  let R := Fin (r : ℕ)
  let assemble (F : Matrix R R (MatrixAffineMaps K hK ℂ)) :
      MatrixAffineMaps K hK (Matrix R R ℂ) := by
    refine ⟨fun n x i j => Matrix.of (fun a b => (F a b).val n x i j), ?_, ?_⟩
    · apply continuous_matrix
      intro i j
      apply continuous_matrix
      intro a b
      exact (F a b).property.1.matrix_elem i j
    · intro k m n A hA x
      funext i j a b
      simpa only [BlockCombine, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply] using
        congrArg (fun M => M i j) ((F a b).property.2 k m n A hA x)
  let coefficients (F : MatrixAffineMaps K hK (Matrix R R ℂ)) :
      Matrix R R (MatrixAffineMaps K hK ℂ) := fun a b => by
    refine ⟨fun n x i j => F.val n x i j a b, ?_, ?_⟩
    · apply continuous_matrix
      intro i j
      exact (F.property.1.matrix_elem i j).matrix_elem a b
    · intro k m n A hA x
      funext i j
      simpa only [BlockCombine, Matrix.sum_apply, Matrix.smul_apply] using
        congrArg (fun M => M i j a b) (F.property.2 k m n A hA x)
  exact ⟨⟨assemble, coefficients, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
