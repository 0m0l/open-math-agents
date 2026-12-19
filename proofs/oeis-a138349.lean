import OMAStatements.S_oeis_a138349

open OMA.S_oeis_a138349

theorem OMA.solution : type_of% @OMA.S_oeis_a138349.main := by
  intro n
  have hcat (k : ℕ) : catalan k = k.centralBinom / (k + 1) := by
    exact catalan_eq_centralBinom_div k
  constructor
  · rw [a, if_neg (by omega)]
  · rw [a, if_pos (by omega), show 2 * n / 2 = n by omega]
    simp only [hcat]
