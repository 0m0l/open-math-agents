import OMAStatements.S_mo_293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · intro ⟨hinj, hsurj⟩ x
    obtain ⟨⟨x', y⟩, h⟩ := hsurj (x, 1)
    simp only [OMA.S_mo_293715.shear, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hxy⟩
    refine ⟨y, hxy, ?_⟩
    have heq : OMA.S_mo_293715.shear (x', y * x') = OMA.S_mo_293715.shear (x', 1) := by
      simp [OMA.S_mo_293715.shear, ← mul_assoc, hxy]
    exact congrArg Prod.snd (hinj heq)
  · intro hinv
    refine ⟨?_, ?_⟩
    · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      simp only [OMA.S_mo_293715.shear, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hmul⟩
      obtain ⟨z, _, hzx⟩ := hinv x₁
      have hy : y₁ = y₂ := by
        calc y₁ = 1 * y₁ := (one_mul y₁).symm
          _ = (z * x₁) * y₁ := by rw [hzx]
          _ = z * (x₁ * y₁) := mul_assoc z x₁ y₁
          _ = z * (x₁ * y₂) := by rw [hmul]
          _ = (z * x₁) * y₂ := (mul_assoc z x₁ y₂).symm
          _ = 1 * y₂ := by rw [hzx]
          _ = y₂ := one_mul y₂
      exact Prod.ext rfl hy
    · intro ⟨x, y⟩
      obtain ⟨z, hxz, _⟩ := hinv x
      refine ⟨(x, z * y), ?_⟩
      simp [OMA.S_mo_293715.shear, ← mul_assoc, hxz]
