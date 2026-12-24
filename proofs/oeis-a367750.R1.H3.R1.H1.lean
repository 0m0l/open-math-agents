import OMAReductions.R_oeis_a367750_R1_H3_R1

open OMA.S_oeis_a367750

theorem OMA.solution : OMA.R_oeis_a367750_R1_H3_R1.H1 := by
  intro n m _ _ hp _ hn
  subst hn
  exfalso
  have : a 1 = 1 := by simp [a, terms]
  rw [this] at hp
  exact Nat.not_prime_one hp
