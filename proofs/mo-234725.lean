import OMAStatements.S_mo_234725

open CategoryTheory
open OMA.S_mo_234725

theorem OMA.solution : type_of% @OMA.S_mo_234725.main := by
  refine ⟨fun D P => D.compat P, fun D P P' => ?_⟩
  let chain : ∀ Q : D.Par,
      D.geomRes Q ≅ D.satakeG.functor ⋙ D.algRes ⋙ D.satakeL.inverse :=
    fun Q =>
      (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ D.satakeL.unitIso ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Classical.choice (D.compat Q)) _ ≪≫
      (Functor.associator _ _ _)
  exact ⟨chain P ≪≫ (chain P').symm⟩
