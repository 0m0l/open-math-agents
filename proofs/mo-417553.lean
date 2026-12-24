import OMAStatements.S_mo_417553
import Mathlib

open CategoryTheory

private lemma factor_iff {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    (P : ObjectProperty B) [P.IsClosedUnderIsomorphisms] :
    Nonempty (Σ H : A ⥤ P.FullSubcategory, H ⋙ P.ι ≅ F) ↔ F.essImage ≤ P := by
  constructor
  · rintro ⟨⟨H,e⟩⟩ X ⟨Y,⟨i⟩⟩
    exact P.prop_of_iso ((e.app Y) ≪≫ i) (H.obj Y).property
  · intro h
    exact ⟨⟨P.lift F (fun X => h _ ⟨X, ⟨Iso.refl _⟩⟩), Iso.refl _⟩⟩

private lemma inclusion_image {C : Type*} [Category C] (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] : P.ι.essImage = P := by
  apply le_antisymm
  · rintro X ⟨Y,⟨e⟩⟩
    exact P.prop_of_iso e Y.property
  · intro X h
    exact ⟨⟨X,h⟩, ⟨Iso.refl _⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_417553.main := by
  intro A B C _ _ _ F G _ _ _ _
  dsimp only
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, fun _ => le_inf_iff⟩
  intro P _
  rw [factor_iff, factor_iff, factor_iff, inclusion_image, sup_le_iff]
