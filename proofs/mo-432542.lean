import OMAStatements.S_mo_432542

open CategoryTheory

/-- The unique map out of `I` in `C` is automatically compatible with any idempotent, and maps in the Karoubi envelope are determined by their underlying maps. -/
theorem OMA.solution : type_of% @OMA.S_mo_432542.main := by
  rintro C _ I ⟨hI⟩
  refine ⟨Limits.IsInitial.ofUniqueHom (fun P => ⟨hI.to P.X, hI.hom_ext _ _⟩) ?_⟩
  intro P m
  ext
  exact hI.hom_ext _ _
