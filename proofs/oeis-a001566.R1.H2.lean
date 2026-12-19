import OMAReductions.R_oeis_a001566_R1

open OMA.S_oeis_a001566

theorem OMA.solution : OMA.R_oeis_a001566_R1.H2 := fun k => by
  have : term (2 * k + 1) % 440 = 7 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have : term (2 * k + 1) ^ 2 % 440 = 49 := by rw [Nat.pow_mod, ih]
      have : (term (2 * k + 1) ^ 2 - 2) ^ 2 % 440 = 9 := by rw [Nat.pow_mod, show (term (2 * k + 1) ^ 2 - 2) % 440 = 47 by omega]
      show ((term (2 * k + 1) ^ 2 - 2) ^ 2 - 2) % 440 = 7
      omega
  unfold a
  omega
