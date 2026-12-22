import OMAStatements.S_mo_158484
import Mathlib

open CategoryTheory Opposite OMA.S_mo_158484

theorem OMA.solution : type_of% @OMA.S_mo_158484.main := by
  let P : PointSiteᵒᵖ ⥤ Type := (Functor.const _).obj ℕ
  have hP : Presheaf.IsSheaf pointTopology P := by
    rw [isSheaf_iff_isSheaf_of_type]; exact Presieve.isSheaf_bot
  let F : Sheaf pointTopology (Type) := ⟨P, hP⟩
  refine ⟨F, ?_, ?_⟩
  · exact ⟨⟨ℕ, ⟨(sheafificationIso F).symm⟩⟩⟩
  · intro h
    have e : pointFiber.obj F ≅ ℕ :=
      (GrothendieckTopology.pointBotPresheafFiberIso pointObject (Type)).app P
    have := Finite.of_equiv _ e.toEquiv
    exact not_finite ℕ
