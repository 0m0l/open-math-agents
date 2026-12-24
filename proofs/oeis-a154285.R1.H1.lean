import OMAReductions.R_oeis_a154285_R1

set_option maxHeartbeats 0 in
open OMA.S_oeis_a154285 in
theorem OMA.solution : OMA.R_oeis_a154285_R1.H1 := by
  have : ∀ n < 301, 5 ≤ n → ∃ s < 12, ∃ t < 12, (n - lucas s - lucas t).Prime ∧ Odd (n - lucas s - lucas t) ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧ n - lucas s - lucas t + lucas s + lucas t = n := by
    decide +kernel
  intro n hn h
  obtain ⟨s, -, t, -, e⟩ := this n (by omega) h
  exact ⟨_, s, t, e⟩
