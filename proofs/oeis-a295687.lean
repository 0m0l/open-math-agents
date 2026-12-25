import OMAStatements.S_oeis_a295687

/-! The two bisection recurrences follow together by induction after
expanding the defining four-step recurrence. -/

open OMA.S_oeis_a295687 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295687.main := by
  intro n h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  induction k <;> simp [a, Nat.mul_add, Nat.add_assoc, pow_succ] at *
  omega
