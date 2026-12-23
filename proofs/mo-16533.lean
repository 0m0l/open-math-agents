import OMAStatements.S_mo_16533

open OMA.S_mo_16533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16533.main) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, _, hroot, hc⟩ := hN (N + 1) (by omega)
  have h1 : N + 1 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero hc
  have hpos : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  obtain ⟨z, hz⟩ := Complex.exists_root hpos
  exact hroot z hz
