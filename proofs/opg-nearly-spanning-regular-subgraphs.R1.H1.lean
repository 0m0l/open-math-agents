import OMAReductions.R_opg_nearly_spanning_regular_subgraphs_R1

theorem OMA.solution : OMA.R_opg_nearly_spanning_regular_subgraphs_R1.H1 := by
  intro h ε hε k hk
  obtain ⟨r₀, hr⟩ := h (⌈1 / ε⌉₊ + 1) (by omega) k hk
  refine ⟨r₀, fun V _ G _ r hr0 hreg => ?_⟩
  obtain ⟨S, H, hHG, h1, h2, h3⟩ := hr V G r hr0 hreg
  refine ⟨S, H, hHG, h1, h2, ?_⟩
  have h4 := Nat.le_ceil (1 / ε)
  rw [div_le_iff₀ hε] at h4
  have h5 := (Nat.cast_le (α := ℝ)).2 h3
  push_cast [Nat.add_sub_cancel] at h5
  by_contra hc
  push Not at hc
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V), Nat.cast_nonneg (α := ℝ) ⌈1 / ε⌉₊, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
