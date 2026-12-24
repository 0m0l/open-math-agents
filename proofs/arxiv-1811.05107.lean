import OMAStatements.S_arxiv_1811_05107

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1811_05107.main := by
  intro K _ _ P Y h0 h
  have key : ∀ n, coeff (n + 1) Y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    have hc := congrArg (coeff n) h
    have hA : coeff n (C (X * derivative K P) * (X * derivative (PowerSeries K) Y)) = 0 := by
      rw [coeff_C_mul]
      rcases n with _ | m
      · simp
      · rw [coeff_succ_X_mul, coeff_derivative, ih m (by omega)]; simp
    have hB : coeff n (C X * ((Y - C P) * OMA.S_arxiv_1811_05107.spectralDerivative Y)) = 0 := by
      rw [coeff_C_mul, coeff_mul]
      rw [Finset.sum_eq_zero, mul_zero]
      intro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      simp only at hij ⊢
      rcases i with _ | k
      · rw [map_sub, coeff_zero_C, h0, sub_self, zero_mul]
      · rw [map_sub, ih k (by omega), coeff_C]; simp
    rw [map_sub, hA, hB, sub_zero, coeff_derivative] at hc
    rcases mul_eq_zero.1 hc with h1 | h1
    · exact h1
    · exfalso
      have := congrArg (constantCoeff) h1
      simp at this
      exact absurd this (by exact_mod_cast Nat.succ_ne_zero n)
  ext1 n
  rcases n with _ | n
  · simp [h0]
  · rw [key n, coeff_C]; simp
