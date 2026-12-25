import OMAStatements.S_mo_176506

theorem OMA.solution : type_of% @OMA.S_mo_176506.main := by
  exact fun A _ _ χ => ⟨Ideal.quotientKerAlgEquivOfSurjective
    fun z => ⟨algebraMap ℂ A z, by simp⟩, fun _ => rfl⟩
