import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hn
  have h : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, hz⟩
      exact (mul_eq_zero.mp hz).resolve_left (hn a ha)
    · rintro rfl
      obtain ⟨a,ha⟩ := hA
      exact ⟨a,ha,mul_zero a⟩
  exact ⟨h,by rw [h]; rfl⟩
