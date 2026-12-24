import OMAStatements.S_mo_48572

theorem OMA.solution : type_of% @OMA.S_mo_48572.main := by
  intro H _ _ _ M τ hM hΓ
  obtain ⟨hf, hd, ht⟩ := hM
  obtain ⟨u, hu, hunit, _, htrace, _⟩ := hΓ M le_rfl hd ∅ 1 zero_lt_one
  obtain ⟨z, hz⟩ := hf u hu.2
  rw [hz, map_smul, ht.normalized, smul_eq_mul, mul_one] at htrace
  rw [htrace, zero_smul] at hz
  have h := congrArg τ hunit
  rw [hz, mul_zero, map_zero, ht.normalized] at h
  exact (zero_ne_one h).elim
