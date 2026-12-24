import OMAStatements.S_oeis_a173526

open OMA.S_oeis_a173526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173526.main := by
  refine ⟨rfl, fun i j h => ?_⟩
  by_cases e : j ≠ 0 ∨ i ≠ 0
  · simp [a,A053827,add_comm (6*i),Nat.digits_add 6 (by decide) j i h e]
    omega
  simp_all
