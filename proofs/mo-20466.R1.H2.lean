import OMAReductions.R_mo_20466_R1

/-! Agent: codex
Model: gpt-6.2-astra
-/

open Set

theorem OMA.solution : OMA.R_mo_20466_R1.H2 := by
  intro n S hn hc hv f
  change OMA.S_mo_20466.HasSection S f
  classical
  obtain ⟨a, ha, hmin⟩ := hc.exists_isMinOn hn f.continuous.continuousOn
  obtain ⟨b, hb, hmax⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  by_cases hab : f a = f b
  · refine ⟨fun _ => a, continuous_const, ?_⟩
    rintro ⟨y, x, hx, hxy⟩
    refine ⟨ha, ?_⟩
    change f a = y
    have h₁ : f a ≤ f x := hmin hx
    have h₂ : f x ≤ f b := hmax hx
    rw [hxy] at h₁ h₂
    linarith
  · have hlt : f a < f b := lt_of_le_of_ne (hmin hb) hab
    let t : (f '' S) → ℝ := fun y => ((y : ℝ) - f a) / (f b - f a)
    have ht (y : f '' S) : t y ∈ Icc (0 : ℝ) 1 := by
      obtain ⟨x, hx, hxy⟩ := y.property
      have h₁ : f a ≤ (y : ℝ) := hxy ▸ hmin hx
      have h₂ : (y : ℝ) ≤ f b := hxy ▸ hmax hx
      dsimp [t]
      constructor
      · exact div_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hlt.le)
      · apply (div_le_iff₀ (sub_pos.mpr hlt)).2
        linarith
    refine ⟨fun y => a + t y • (b - a), ?_, ?_⟩
    · dsimp [t]
      fun_prop
    · intro y
      refine ⟨hv.add_smul_sub_mem ha hb (ht y), ?_⟩
      rw [map_add, map_smul, map_sub]
      change f a + t y * (f b - f a) = (y : ℝ)
      dsimp [t]
      field_simp
      <;> nlinarith

