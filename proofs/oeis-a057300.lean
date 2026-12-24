import OMAStatements.S_oeis_a057300

open OMA.S_oeis_a057300 in
theorem OMA.solution : type_of% @OMA.S_oeis_a057300.main := by
  refine fun n => n.strong_induction_on fun n ih => ?_
  by_cases h : n = 0
  · subst n; simp [a, swapDigit]
  have H := ih (n / 2) (by omega)
  rw [a, a.eq_def (2*n+1), show 2*n/4 = n/2 by omega,
      show (2*n+1)/4 = n/2 by omega]
  unfold swapDigit
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with e | e <;>
    rw [← e] at H <;> constructor <;> split <;> omega
