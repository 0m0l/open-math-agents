import OMAStatements.S_oeis_a051560
open OMA.S_oeis_a051560 in
theorem OMA.solution : type_of% @OMA.S_oeis_a051560.main := by
  have h n : 0 ≤ (-1) ^ n * T n 0 ∧ 0 ≤ (-1) ^ (n + 1) * T n 1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases ih
      simp only [T, pow_succ] at *
      constructor <;> nlinarith
  have e n := abs_of_nonneg (h n).2
  simp [abs_mul] at e
  intro n
  simp_rw [a, e]
  simp [T, pow_succ]
  ring
