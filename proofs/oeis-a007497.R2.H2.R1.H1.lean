import OMAReductions.R_oeis_a007497_R2_H2_R1

-- Proof of step oeis-a007497.R2.H2.R1.H1
-- Uses multiplicativity of `ArithmeticFunction.sigma 1` on coprime factors.

theorem OMA.solution : OMA.R_oeis_a007497_R2_H2_R1.H1 := by
  intro m x y hm hcop h
  rw [hm, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
  rcases h with h9 | ⟨hx, hy⟩
  · exact dvd_mul_of_dvd_left h9 _
  · exact mul_dvd_mul hx hy
