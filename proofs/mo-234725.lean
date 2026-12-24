import OMAStatements.S_mo_234725
import Mathlib

-- Problem: mo-234725
-- Upstream: https://mathoverflow.net/questions/234725
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_234725.main := by
  refine ⟨fun D P => D.compat P, fun D P P' => ?_⟩
  let i := (D.compat P).some ≪≫ (D.compat P').some.symm
  have key : ∀ F : D.PervG ⥤ D.PervL,
      F ≅ (F ⋙ D.satakeL.functor) ⋙ D.satakeL.inverse := fun F =>
    F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F D.satakeL.unitIso ≪≫
      (Functor.associator _ _ _).symm
  exact ⟨key _ ≪≫ Functor.isoWhiskerRight i _ ≪≫ (key _).symm⟩
