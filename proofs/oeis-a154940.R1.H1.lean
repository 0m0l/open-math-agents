import OMAReductions.R_oeis_a154940_R1

set_option maxHeartbeats 0 in
open OMA.S_oeis_a154940 in
theorem OMA.solution : OMA.R_oeis_a154940_R1.H1 := by
  have : ∀ n < 301, 5 ≤ n → ∃ s < 12, ∃ t < 7, (n - lucas s - catalan t).Prime ∧ Odd (n - lucas s - catalan t) ∧ n - lucas s - catalan t + lucas s + catalan t = n := by
    decide +kernel
  intro n hn h
  obtain ⟨s, -, t, -, e⟩ := this n (by omega) h
  exact ⟨_, s, t, e⟩
