import OMAStatements.S_mo_88475
theorem OMA.solution : type_of% @OMA.S_mo_88475.main := by
  intro x hx h0 T hT
  have hc : IsCompact (Set.Icc (0:ℝ) T) := isCompact_Icc
  have hne : (Set.Icc (0:ℝ) T).Nonempty := ⟨0, le_refl _, hT⟩
  obtain ⟨t0, ht0, hmax⟩ := hc.exists_isMaxOn hne (continuous_norm.comp hx).continuousOn
  refine ⟨‖x t0‖, ⟨t0, ht0, rfl⟩, ?_, ?_⟩
  · intro r
    constructor
    · intro h; exact h t0 ht0
    · intro h t ht; exact (hmax ht).trans h
  · intro R hR
    constructor
    · intro hRM
      set S : Set ℝ := {t ∈ Set.Icc (0:ℝ) T | R ≤ ‖x t‖} with hS
      have hSc : IsClosed S :=
        (isClosed_Icc).inter (isClosed_le continuous_const (continuous_norm.comp hx))
      have hSne : S.Nonempty := ⟨t0, ht0, hRM⟩
      have hSb : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      have hτS : sInf S ∈ S := hSc.csInf_mem hSne hSb
      set τ := sInf S with hτ
      have hτ0 : 0 < τ := by
        rcases hτS.1.1.eq_or_lt with h | h
        · exfalso
          have := hτS.2
          rw [← h, h0] at this
          simp at this
          linarith
        · exact h
      have hlt : ∀ s : ℝ, 0 ≤ s → s < τ → ‖x s‖ < R := by
        intro s hs hsτ
        by_contra hcon
        push_neg at hcon
        have hsS : s ∈ S := ⟨⟨hs, by linarith [hτS.1.2]⟩, hcon⟩
        have := csInf_le hSb hsS
        linarith
      refine ⟨τ, hτS.1, le_antisymm ?_ hτS.2, hlt⟩
      have hcl : IsClosed {t : ℝ | ‖x t‖ ≤ R} := isClosed_le (continuous_norm.comp hx) continuous_const
      have hsub : Set.Ico 0 τ ⊆ {t : ℝ | ‖x t‖ ≤ R} := fun s hs => (hlt s hs.1 hs.2).le
      have := closure_minimal hsub hcl
      rw [closure_Ico hτ0.ne] at this
      exact this ⟨hτ0.le, le_refl _⟩
    · rintro ⟨τ, hτ, hnorm, -⟩
      rw [← hnorm]; exact hmax hτ
