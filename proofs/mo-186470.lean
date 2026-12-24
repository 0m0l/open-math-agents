import OMAStatements.S_mo_186470

-- Proof of mo-186470.
-- Credit: @PaulClark4AWC

theorem OMA.solution : type_of% @OMA.S_mo_186470.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P J _ _ i n e hni
    have hs : ∀ y : J, i (n (i (n y))) = e • i (n y) := by
      intro y
      rw [hni, map_zsmul]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      simpa using hs y
    · intro y
      simpa using hni (n y)
    · intro x
      simp [hni, map_zsmul]
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.comp_apply, map_sub, map_zsmul, hs, smul_sub, smul_smul]
      abel
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.comp_apply, map_sub, map_zsmul, hs, sub_self]
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.comp_apply, hs, sub_self]
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        AddMonoidHom.comp_apply]
      abel
  · intro J _ τ hτ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, hτ]
      rw [two_zsmul]
      abel
    · intro y
      simp only [AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_add, hτ]
      rw [two_zsmul]
      abel
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_add, hτ]
      abel
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply, map_sub, hτ]
      abel
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply]
      rw [two_zsmul]
      abel
    · intro y
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.id_apply]
      rw [sub_eq_zero]
      exact eq_comm
  · intro p e
    refine ⟨?_, one_pow p, rfl⟩
    have hf : ((p.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    field_simp
  · intro C J P _ _ aj n
    refine ⟨?_, ?_, ?_⟩
    · intro p
      simp
    · intro p₁ p₂ q
      simp only
      rw [← map_add]
      congr 1
      abel
    · intro ι S m q p₁ p₂ hm
      simp only
      have h : ∀ k ∈ S, m k • n (aj (q k) - aj p₁) =
          m k • n (aj (q k) - aj p₂) + m k • n (aj p₂ - aj p₁) := by
        intro k _
        rw [← smul_add, ← map_add]
        congr 2
        abel
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.sum_smul, hm, zero_smul,
        add_zero]
