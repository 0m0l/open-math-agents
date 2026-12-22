import OMAStatements.S_mo_134483
/-- Multiply n • v = 0 by (n : ℚ)⁻¹. -/
theorem OMA.solution : type_of% @OMA.S_mo_134483.main := by
  intro V _ _ n v hn h
  have h2 : ((n : ℚ)) • v = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h
  exact (smul_eq_zero.mp h2).resolve_left (by exact_mod_cast hn)
