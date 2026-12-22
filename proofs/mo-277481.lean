import OMAStatements.S_mo_277481

open OMA.S_mo_277481

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277481.main) := by
  intro h
  have hP : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := totalDegree_X_pow _ _
  have hQ : (X 0 * X 1 : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) (X_ne_zero _), totalDegree_X, totalDegree_X]
  have h0P : ev (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) 0 = 0 := by simp [ev]
  have h0Q : ev (X 0 * X 1 : MvPolynomial (Fin 2) ℝ) 0 = 0 := by simp [ev]
  have hc := (h _ _ hP hQ h0P h0Q).2 (by
    intro p hp
    exfalso
    apply hp
    simp [ev]
    ring)
  obtain ⟨ε, hε, hc⟩ := hc
  have hp0 : ((0 : ℝ), ε / 2) ≠ 0 := by
    intro h1
    have := congrArg Prod.snd h1
    simp at this
    linarith
  have := (hc ((0 : ℝ), ε / 2) hp0 (by nlinarith)).1
  apply this
  simp [ev]
