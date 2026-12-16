import OMAStatements.S_mo_351910

theorem OMA.solution : type_of% @OMA.S_mo_351910.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ c ω _ hcsd
    refine ⟨?_, ?_⟩
    · intro g hg
      have h1 : ω g = (ω g)⁻¹ := by
        calc ω g = ω (c g) := by rw [hg]
          _ = (ω g)⁻¹ := hcsd g
      calc ω g ^ 2 = ω g * ω g := sq (ω g)
        _ = ω g * (ω g)⁻¹ := congrArg (ω g * ·) h1
        _ = 1 := mul_inv_cancel (ω g)
    · intro g
      rw [map_mul, hcsd g, mul_inv_cancel]
  · refine ⟨ℤˣ, inferInstance, MonoidHom.id ℤˣ, MonoidHom.id ℤˣ, ?_, ?_, ?_⟩
    · intro g; rfl
    · intro g
      apply Units.ext
      change g.val = g.inv
      have h := g.val_inv
      have habs : g.val.natAbs * g.inv.natAbs = 1 := by
        rw [← Int.natAbs_mul, h]; rfl
      have h1 : g.val.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
      have hv : g.val = 1 ∨ g.val = -1 := by omega
      rcases hv with hv | hv
      · rw [hv, one_mul] at h
        rw [hv, h]
      · rw [hv] at h
        omega
    · refine ⟨⟨-1, -1, rfl, rfl⟩, rfl, ?_⟩
      intro h
      have := congrArg Units.val h
      simp at this
