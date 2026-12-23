import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1

/-! Exact cut bounds with the endpoint weights fixed exclude thirteen graph orders. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n a b r
  dsimp
  intros
  obtain ⟨rfl, _, _, _, _⟩ : b = n - a - r ∧ r < 13 ∧ n ≤ 5*r/2 ∧ 2*r < n ∧ a < 11 := by omega
  interval_cases r <;> interval_cases n <;> interval_cases a <;> omega
