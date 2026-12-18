import OMAStatements.S_mo_425996

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, mul_comm (χ t), ← hχ]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
