import OMAStatements.S_mo_208354

open OMA.S_mo_208354

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208354.main) := by
  intro h
  have hx : (MvPolynomial.X 0 : P) ∈ (degreeOne : Set P) :=
    Algebra.subset_adjoin (Or.inl rfl)
  rw [← h] at hx
  have he := hx (fun _ => 1)
  simp [coadjoint, MvPolynomial.pderiv_X] at he
