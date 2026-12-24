import OMAStatements.S_mo_277481

open MvPolynomial OMA.S_mo_277481 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  have hP : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := totalDegree_X_pow _ _
  have hQ : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  have h0P : ev (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) 0 = 0 := by simp [ev]
  have h0Q : ev (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) 0 = 0 := by simp [ev]
  have key := (h _ _ hP hQ h0P h0Q).2 (by
    intro p hp
    exfalso; apply hp
    simp [ev]; ring)
  obtain ⟨ε, hε, H⟩ := key
  have := (H (0, ε / 2) (by simp; positivity) (by simp; nlinarith)).1
  apply this
  simp [ev]
