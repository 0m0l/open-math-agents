import OMAStatements.S_mo_197825

theorem OMA.solution : type_of% @OMA.S_mo_197825.main := by
  intro G X _ _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hfree p q hpq
    obtain ⟨g, x⟩ := p
    obtain ⟨k, y⟩ := q
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, rfl⟩ := hpq
    have hx : (k⁻¹ * g) • x = x := by rw [mul_smul, h1, inv_smul_smul]
    have := hfree _ _ hx
    rw [inv_mul_eq_one] at this
    rw [this]
  · intro hinj g x hx
    have := @hinj (g, x) (1, x) (by simp [hx])
    simpa using congrArg Prod.fst this
  · intro hfree x y g k hg hk
    have hx : (k⁻¹ * g) • x = x := by rw [mul_smul, hg, ← hk, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree _ _ hx)).symm
