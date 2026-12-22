import OMAStatements.S_mo_446875

theorem OMA.solution : type_of% @OMA.S_mo_446875.main := by
  intro f
  have hrange : f.range = AddSubgroup.zmultiples (f 1) := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simpa using (map_zsmul f n (1 : ℤ)).symm
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simpa using map_zsmul f n (1 : ℤ)
  constructor
  · have hlag := AddSubgroup.card_mul_index f.range
    rw [AddSubgroup.index_eq_card] at hlag
    have hcard_range : Nat.card f.range = addOrderOf (f 1) := by
      rw [hrange, Nat.card_zmultiples]
    have hcard_tot : Nat.card (ZMod 9 × ZMod 27) = 243 := by
      simp [Nat.card_prod]
    rw [hcard_range, hcard_tot] at hlag
    linarith
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    rcases f 1 with ⟨a, b⟩
    ext
    · change (27 : ℕ) • a = 0
      rw [nsmul_eq_mul]
      have h27 : (27 : ZMod 9) = 0 := by decide
      simp [h27]
    · change (27 : ℕ) • b = 0
      rw [nsmul_eq_mul]
      have h27 : (27 : ZMod 27) = 0 := by decide
      simp [h27]
