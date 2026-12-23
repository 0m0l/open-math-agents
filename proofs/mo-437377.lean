import OMAStatements.S_mo_437377

open OMA.S_mo_437377

-- Idea: 2i+1 <= stage k i for all k, i, so for k >= 5 the division term vanishes and stage k is stable on the first 11 positions.
theorem OMA.solution : type_of% @OMA.S_mo_437377.main := by
  have L : ∀ k i, 2*i+1 ≤ stage k i := fun k => k.rec (fun _ => le_rfl) fun k ih i => (ih _).trans' (by simp)
  apply Nat.le_induction
  · decide +kernel
  · intro k _ ih i
    have := L k (k+1)
    rw [stage, Nat.div_eq_of_lt, add_zero, ih]
    omega
