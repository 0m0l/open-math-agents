import OMAStatements.S_mo_285768

open CategoryTheory AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_285768.main := by
  intro X Y S f g _ _ _ _
  have : UniversallyClosed g := UniversallyClosed.of_comp_surjective f g
  exact ⟨⟨⟩, fun _ ↦ (Surjective.surj (f := f)).connectedSpace f.continuous⟩
