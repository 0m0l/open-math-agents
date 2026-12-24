import OMAStatements.S_mo_486019

open OMA.S_mo_486019

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486019.main) := by
  intro H
  obtain ⟨h, d, e⟩ := H (.X 0) 0 (by simp) fun _ _ => by simp [zeroSet]
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (show h.totalDegree = 0 by simpa using d), Set.ext_iff] at e
  simp [zeroSet] at e
  simpa using (e 1).2 ((e 0).1 rfl)
