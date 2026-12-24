import OMAStatements.S_mo_283130

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨fun K V W _ _ _ _ _ f n => ⟨fun v v' => by simp, fun vs => ?_⟩, fun K V W _ _ _ _ _ m n b c => ⟨fun A => ?_, fun f => ?_⟩⟩
  · simp
  · exact ⟨(Matrix.toLin b c) A, by simp, fun g hg => by rw [← hg]; simp⟩
  · ext i j
    simp [LinearMap.toMatrix_apply, Module.Dual.transpose_apply]
