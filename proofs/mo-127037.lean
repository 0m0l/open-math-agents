import OMAStatements.S_mo_127037

theorem OMA.solution : type_of% @OMA.S_mo_127037.main := by
  intro a
  refine ⟨⟨fun h k hk => ?_, fun h k => ?_⟩, ⟨fun ⟨b, hb⟩ => ?_, fun h => ?_⟩⟩
  · have := h k
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact (mul_eq_zero.mp this).resolve_left hk'
  · by_cases hk : k = 0
    · subst hk; simp
    · rw [h k hk, mul_zero]
  · have := hb 0
    simp at this
    exact this.symm
  · refine ⟨Finsupp.ofSupportFinite (fun k => a k / (k : ℂ)) ?_, fun k => ?_⟩
    · apply (a.support.finite_toSet).subset
      intro k hk
      simp only [Function.mem_support, ne_eq] at hk
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro h0
      exact hk (by simp [h0])
    · rw [Finsupp.ofSupportFinite_coe]
      by_cases hk : k = 0
      · subst hk; simp [h]
      · have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
        field_simp
