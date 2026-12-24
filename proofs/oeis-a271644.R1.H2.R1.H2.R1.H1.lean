import OMAReductions.R_oeis_a271644_R1_H2_R1_H2_R1

-- Step oeis-a271644.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a271644.R1.H2.R1.H2.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 600 < n → n ≤ 900 → n % 4 = 2 → ¬ ((∃ u v : ℕ, 0 < u ∧ n = 2*u^2+v^2) ∨ (∃ u v : ℕ, 0 < u ∧ n = u^2+5*v^2)) → ∃ w x y z : ℕ, 0 < w ∧ n = w^2+x^2+y^2+z^2 ∧ IsSquare (w*x+2*x*y+2*y*z)

theorem OMA.solution : OMA.R_oeis_a271644_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a271644_R1_H2_R1_H2_R1.H1_holds
