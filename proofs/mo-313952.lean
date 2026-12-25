import OMAStatements.S_mo_313952

/-!
Source: https://mathoverflow.net/questions/313952
Credit: @Kay0k1

Irreducibility over the rationals of the explicit discriminant -15 Hilbert class polynomial. Its identification by complex multiplication is input, not derived. No bibliography.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313952.main := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (Polynomial.X^2 + Polynomial.C (191025 : ℚ)*Polynomial.X -
        Polynomial.C 121287375).natDegree = 2 := by compute_degree!
    rw [hd]
    decide
  · intro x hx
    simp [Polynomial.IsRoot] at hx
    have sq : ((2*x+191025)/85995)^2 = 5 := by linarith
    have ns : ¬ IsSquare (5:ℚ) := by norm_num
    exact ns ⟨_, (by rw [← pow_two]; exact sq.symm : (5:ℚ) =
      ((2*x+191025)/85995)*((2*x+191025)/85995))⟩
