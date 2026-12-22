import OMAStatements.S_mo_367997

open OMA.S_mo_367997

-- Strong induction; pi(m+2) = count of primes among k+2 for k <= m, plus count Prime 2 = 0, so pi(m+2) <= m+1.
theorem OMA.solution : type_of% @OMA.S_mo_367997.main := fun n => n.strong_induction_on fun n ih _ => by
  rw [a]
  split_ifs
  omega
  rcases n with _|_|m
  omega
  omega
  have : (m+1+1).primeCounting = _ + 0 := Nat.count_add' _ _ 2
  have := @Nat.count_le (fun k => (k + 2).Prime) _ (m + 1)
  have : (m+1+1).primeCounting ≠ 0 := by simp
  rw [ih, ih] <;> omega
