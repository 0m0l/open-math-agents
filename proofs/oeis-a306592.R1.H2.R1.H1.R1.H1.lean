import OMAReductions.R_oeis_a306592_R1_H2_R1_H1_R1

-- Step oeis-a306592.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a306592.R1.H2.R1.H1.R1
-- Credit: @meishijin10086
-- H1 := ∀ n : ℕ, 1068 < n → n ≤ 1300 → n % 2 = 0 → ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n

theorem OMA.solution : OMA.R_oeis_a306592_R1_H2_R1_H1_R1.H1 :=
  OMA.R_oeis_a306592_R1_H2_R1_H1_R1.H1_holds
