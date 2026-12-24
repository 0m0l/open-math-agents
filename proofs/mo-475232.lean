import OMAStatements.S_mo_475232

theorem OMA.solution : type_of% @OMA.S_mo_475232.main := by
  intro N _
  constructor
  · intro A _ χ
    exact Abelianization.commutator_subset_ker χ
  · intro x
    constructor
    · intro hx A _ χ
      exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hx)
    · intro h
      rw [← Abelianization.ker_of]
      exact MonoidHom.mem_ker.mpr (h (Abelianization N) Abelianization.of)
