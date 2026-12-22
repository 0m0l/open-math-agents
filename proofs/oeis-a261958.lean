import OMAStatements.S_oeis_a261958

open OMA.S_oeis_a261958 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a261958.main := by
  have r (m : ℕ) : (a (m + 11) : ℤ) = a (m + 9) + a (m + 3) - a (m + 1) := by
    simp only [a, inc]; rw [show (m + 11) % 2 = (m + 3) % 2 by omega, show (m + 11) % 8 = (m + 3) % 8 by omega]; push_cast; ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    simpa using r m
  · rw [show (X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1) = (1 - X ^ 2 - X ^ 8 + X ^ 10 : ℤ⟦X⟧) by ring]
    ext k
    simp only [← map_ofNat (C (R := ℤ))]
    simp [-eq_intCast, coeff_C, mul_sub, mul_add, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one]
    rcases Nat.lt_or_ge k 11 with hk | hk
    · interval_cases k <;> simp [a, inc]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 11 := ⟨k - 11, by omega⟩
      simp [r m]
      ring
