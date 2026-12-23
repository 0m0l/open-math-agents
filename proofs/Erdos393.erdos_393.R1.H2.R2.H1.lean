import OMAReductions.R_Erdos393_erdos_393_R1_H2_R2

-- Credit: @Deldor14

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R2.H1 := by
  intro b
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Nat.eventually_pow_lt_factorial_sub b 0)
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  exact lt_of_not_ge fun h => (not_lt_of_ge hn) (by simpa using hN n h)
