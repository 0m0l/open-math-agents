import OMAStatements.S_oeis_a074355


open OMA.S_oeis_a074355

lemma nu0 : nu 1 3 0 = 1 := rfl
lemma nu1 : nu 1 3 1 = 1 := by simp [nu]
lemma nu2 : nu 1 3 2 = Polynomial.C 4 := by
  rw [nu, nu1, nu0]; simp; norm_num
lemma nu3 : nu 1 3 3 = Polynomial.C 7 + Polynomial.C 3 * Polynomial.X := by
  rw [nu, nu2, nu1]; simp [Finset.sum_range_succ]; ring_nf
lemma nu4 : nu 1 3 4 = Polynomial.C 19 + Polynomial.C 15 * Polynomial.X + Polynomial.C 12 * Polynomial.X ^ 2 := by
  rw [nu, nu3, nu2]; simp [Finset.sum_range_succ]; ring_nf

lemma a0 : a 0 = 0 := by simp [a, nu0, Polynomial.coeff_one]
lemma a1 : a 1 = 0 := by simp [a, nu1, Polynomial.coeff_one]
lemma a2 : a 2 = 0 := by simp [a, nu2]
lemma a3 : a 3 = 3 := by simp [a, nu3, Polynomial.coeff_X]
lemma a4 : a 4 = 15 := by simp [a, nu4, Polynomial.coeff_X]


open PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a074355.main) := by
  intro h
  have hd : (1 - 3 * (X : PowerSeries ℤ) - 3 * X ^ 2) ^ 2 =
      C 1 - C 6 * X + C 3 * X ^ 2 +
        C 18 * X ^ 3 + C 9 * X ^ 4 := by
    simp only [map_one, map_ofNat]; ring
  have hr : (9 * X ^ 4 + 3 * X ^ 3 : PowerSeries ℤ) =
      C 9 * X ^ 4 + C 3 * X ^ 3 := by
    simp only [map_ofNat]
  rw [hd, hr] at h
  have e := congrArg (coeff 4) h
  rw [coeff_mul] at e
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow,
    coeff_C, coeff_X, coeff_mk] at e
  simp [Finset.Nat.antidiagonal_succ, a0, a1,
    a2, a3, a4] at e

