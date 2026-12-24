import OMAStatements.S_mo_112013

open OMA.S_mo_112013
open CategoryTheory

namespace OMA.P_mo_112013
end OMA.P_mo_112013

theorem OMA.solution : type_of% @OMA.S_mo_112013.main := by
  intro C D _ _ F G e
  have h2 : ∀ Z : D, (∃ X : C, Nonempty (F.obj X ≅ Z)) ↔
      Nonempty ((G ⋙ F).obj Z ≅ Z) := by
    intro Z
    constructor
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨F.mapIso (G.mapIso i.symm) ≪≫ F.mapIso (e.app X) ≪≫ i⟩
    · rintro ⟨h⟩
      exact ⟨G.obj Z, ⟨h⟩⟩
  refine ⟨?_, h2, fun Z => not_congr (h2 Z)⟩
  rintro X Y ⟨i⟩
  exact ⟨(e.app X).symm ≪≫ G.mapIso i ≪≫ e.app Y⟩
