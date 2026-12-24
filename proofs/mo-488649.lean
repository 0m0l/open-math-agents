import OMAStatements.S_mo_488649

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488649.main) := by
  intro h
  obtain ⟨e⟩ := (h (X := AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    (HdR := fun _ => Empty → ℂ) (Hsing := fun _ => ℂ)
    (HdRq := fun _ => ℂ) (Hsingq := fun _ => ℂ)).1
  exact zero_ne_one ((e 0).symm.injective (Subsingleton.elim _ _))
