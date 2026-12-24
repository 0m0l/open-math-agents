import OMAStatements.S_mo_487681

open OMA.S_mo_487681

theorem OMA.solution : type_of% @OMA.S_mo_487681.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ ω b x y h h1
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
    refine ⟨?_, h3, ?_, ?_⟩
    · rw [mul_pow, h3, one_mul]
    · intro z
      rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, or_iff_right (sub_ne_zero.mpr h1)]
    · linear_combination x * h3
  · intro t M h
    by_contra ht
    have ho : Odd t := Nat.not_even_iff_odd.mp ht
    have h2 : (M + M + 1) * (M + M + 1) = (-3 : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ) := by
      calc
        _ = 4 • (M ^ 2 + M + 1) - 3 • 1 := by noncomm_ring
        _ = _ := by rw [h, smul_zero]; module
    have hd := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at hd
    exact (ho.pow_neg (show (-3 : ℝ) < 0 by norm_num)).not_ge
      (hd ▸ mul_self_nonneg (M + M + 1).det)
  · intro a b c d h
    simp only [eulerSum, shiodaContrib, Nat.even_iff] at *
    omega
  · intro k h1 h2
    simp only [eulerSum, shiodaContrib]
    by_cases h7 : k ≤ 7
    · exact ⟨14 - 2 * k, k - 1, 0, 0, by omega, by omega⟩
    · have h8 : 8 ≤ k := by omega
      interval_cases k
      · exact ⟨3, 0, 1, 1, rfl, rfl⟩
      · exact ⟨2, 0, 0, 2, rfl, rfl⟩
      · exact ⟨0, 0, 3, 0, rfl, rfl⟩
  · intro m h1 h2
    exact ⟨by ring, ⟨11 - m, by omega⟩⟩
