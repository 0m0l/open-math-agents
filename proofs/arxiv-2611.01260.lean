import OMAStatements.S_arxiv_2611_01260

open OMA.S_arxiv_2611_01260 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01260.main := by
  intro n hn
  refine ⟨fun q ε δ L h h1 h2 => ?_, fun k => ?_⟩
  · have hs : (-1 : ℂ) ^ (n - 1) = -(-1) ^ n := by
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      simp [pow_succ]
    have hs2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    rw [hs] at h
    rw [div_eq_div_iff h1 h2]
    linear_combination (-(-1 : ℂ) ^ n) * h - ε ^ n * hs2
  · ext d
    rcases d with _ | d
    · simp [signedPolylog]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [signedPolylog, PowerSeries.coeff_mk]
      simp only [Nat.succ_ne_zero, if_false]
      push_cast
      ring
