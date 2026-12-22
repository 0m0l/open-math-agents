import OMAStatements.S_oeis_a185726

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185726.main) := by
  rintro ⟨F, D, S, hM, hD, hS⟩
  have hQ : (D * S : ℚ[X]) = (1 - X ^ 4) * (1 - X) ^ 4 := by
    apply Polynomial.coe_injective
    have e1 : ((1 - X ^ 4 : ℚ[X]) : PowerSeries ℚ) = 1 - PowerSeries.X ^ 4 := by simp
    have e2 : (((1 - X) ^ 4 : ℚ[X]) : PowerSeries ℚ) = (1 - PowerSeries.X) ^ 4 := by simp
    simp only [OMA.S_oeis_a185726.numerator, OMA.S_oeis_a185726.annihilator, e1, e2] at hD hS
    rw [Polynomial.coe_mul, Polynomial.coe_mul, e1, e2, ← hS, ← hD]
    ring
  have hexp : ((OMA.S_oeis_a185726.annihilator : ℚ[X]) : PowerSeries ℚ) * F =
      F - (4 : ℚ) • (PowerSeries.X ^ 1 * F) + (6 : ℚ) • (PowerSeries.X ^ 2 * F)
        - (4 : ℚ) • (PowerSeries.X ^ 3 * F) + PowerSeries.X ^ 4 * F := by
    simp only [OMA.S_oeis_a185726.annihilator, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, Algebra.smul_def]
    simp [map_ofNat]
    ring
  have hSc : ∀ k < 10, S.coeff k = PowerSeries.coeff k F - 4 * (if 1 ≤ k then PowerSeries.coeff (k-1) F else 0)
      + 6 * (if 2 ≤ k then PowerSeries.coeff (k-2) F else 0)
      - 4 * (if 3 ≤ k then PowerSeries.coeff (k-3) F else 0)
      + (if 4 ≤ k then PowerSeries.coeff (k-4) F else 0) := by
    intro k _
    rw [← Polynomial.coeff_coe, ← hS, hexp]
    simp only [map_add, map_sub, map_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]
  have hQne : ((1 - X ^ 4) * (1 - X) ^ 4 : ℚ[X]) ≠ 0 := by
    intro h
    have := congrArg (eval 2) h
    norm_num at this
  have hQdeg : natDegree ((1 - X ^ 4) * (1 - X) ^ 4 : ℚ[X]) ≤ 8 := by compute_degree
  have hSdeg : S.natDegree ≤ 8 :=
    (natDegree_le_of_dvd ⟨D, by rw [← hQ]; ring⟩ hQne).trans hQdeg
  have hDdeg : D.natDegree ≤ 8 :=
    (natDegree_le_of_dvd ⟨S, by rw [← hQ]⟩ hQne).trans hQdeg
  have hM' : ∀ k < 10, PowerSeries.coeff k F = OMA.S_oeis_a185726.rowData k := hM
  have hSP : S = 1 - C 1 * X ^ 1 + C 2 * X ^ 2 := by
    ext k
    by_cases hk : k < 10
    · rw [hSc k hk]
      interval_cases k <;> simp [hM', OMA.S_oeis_a185726.rowData, coeff_X_pow, coeff_X, coeff_one] <;> norm_num
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_one]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      norm_num
  subst hSP
  have hQ' : ((1 - X ^ 4) * (1 - X) ^ 4 : ℚ[X]) = 1 - C 4 * X ^ 1 + C 6 * X ^ 2 - C 4 * X ^ 3
      + C 4 * X ^ 5 - C 6 * X ^ 6 + C 4 * X ^ 7 - C 1 * X ^ 8 := by
    simp only [map_ofNat, map_one]
    ring
  have hL : D * (1 - C 1 * X ^ 1 + C 2 * X ^ 2) = D - C 1 * (X ^ 1 * D) + C 2 * (X ^ 2 * D) := by
    ring
  rw [hQ', hL] at hQ
  have e : ∀ k, D.coeff k - (if 1 ≤ k then D.coeff (k - 1) else 0)
      + 2 * (if 2 ≤ k then D.coeff (k - 2) else 0) =
      (1 - C 4 * X ^ 1 + C 6 * X ^ 2 - C 4 * X ^ 3
      + C 4 * X ^ 5 - C 6 * X ^ 6 + C 4 * X ^ 7 - C 1 * X ^ 8 : ℚ[X]).coeff k := by
    intro k
    rw [← hQ]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
    simp
  have d9 : D.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have d10 : D.coeff 10 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  have e8 := e 8
  have e9 := e 9
  have e10 := e 10
  simp [coeff_X_pow, coeff_X, coeff_one] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  linarith
