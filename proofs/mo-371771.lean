import OMAStatements.S_mo_371771

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ Δ a b c d e f u v w z A B h
  have h1 := h 0 1
  have h2 := h 1 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h1 h2
  have hu : E * u + F * v = L := by
    simp only [u, v, Δ]; field_simp; ring
  have hw : E * w + F * z = M := by
    simp only [w, z, Δ]; field_simp; ring
  congr 1
  linear_combination E * h1 + F * h2 + N * hu - M * hw
