import OMAReductions.R_oeis_a230223_R1

open OMA.S_oeis_a230223

private def T := [7, 11, 17, 19, 31, 37, 47, 59, 79, 107, 131, 151, 157, 229]

theorem OMA.solution : OMA.R_oeis_a230223_R1.H1 := by
  have t : ∀ i < 14, IsTerm T[i]! := by intro i hi; interval_cases i <;> norm_num [T, IsTerm]
  have : ∀ n < 301, 35 < n → Even n → ∃ i < 14, ∃ j < 14, ∃ k < 14, ∃ l < 14, T[i]! + T[j]! + T[k]! + T[l]! = n := by
    decide +kernel
  intro n hn h e
  obtain ⟨i, hi, j, hj, k, hk, l, hl, s⟩ := this n (by omega) h e
  exact ⟨_, _, _, _, t i hi, t j hj, t k hk, t l hl, s⟩
