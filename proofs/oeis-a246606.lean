import OMAStatements.S_oeis_a246606
open OMA.S_oeis_a246606
-- Unfold diff completely down to the k-th row, so the difference identity and the recurrence
-- are plain linear combinations of three instances of it, with no auxiliary U and V sequences.
private lemma N (k t : ℕ) : diff (k+1) (t+1) = ((t : ℤ)+1)*diff (k+1) t + ((k : ℤ)+1)*diff k (t+1) := by
  induction k generalizing t with
  | zero => simp [diff, Nat.factorial_succ]; ring
  | succ k ih =>
    have h := ih (t+1)
    simp only [diff] at *
    push_cast at *
    linear_combination h - ih t
theorem OMA.solution : type_of% @OMA.S_oeis_a246606.main := by
  rintro (_|k)
  decide
  have x := N (k+1) (k+2)
  have y := N (k+1) (k+1)
  have z := N k (k+1)
  simp only [a, diff] at *
  push_cast at *
  linear_combination -(2*k+3:ℤ)*(x+(2*k+5)*y)-(k+2:ℤ)*(2*k+5)*z
