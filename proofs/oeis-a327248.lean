import OMAStatements.S_oeis_a327248
open OMA.S_oeis_a327248

-- One induction carries z^2 - 2 x^2 = -1 together with n < x n and x n <= z n; then d = x^2 - 1, y = 1.
theorem OMA.solution : type_of% @OMA.S_oeis_a327248.main := by
  intro n hn
  have h (n : ℕ) : z n ^ 2 - 2 * x n ^ 2 = -1 ∧ n < x n ∧ x n ≤ z n := by
    induction n with
    | zero => norm_num [x, z, pell]
    | succ n ih =>
      simp only [x, z, mul_add, pell] at *
      exact ⟨by linear_combination ih.1, by omega, by omega⟩
  obtain ⟨h1, h2, -⟩ := h n
  exact ⟨x n ^ 2 - 1, 1, by nlinarith [show 1 < x n by omega], one_pos, by ring, by linear_combination h1⟩
