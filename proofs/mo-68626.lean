import OMAStatements.S_mo_68626

theorem OMA.solution : type_of% @OMA.S_mo_68626.main := by
  intro R _
  exact ⟨(Localization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial R))
    (LaurentPolynomial R)).toRingEquiv⟩
