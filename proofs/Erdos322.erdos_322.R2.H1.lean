import OMAReductions.R_Erdos322_erdos_322_R2

-- Step Erdos322.erdos_322.R2.H1: take c = 1/m: n < r^m gives n^(1/m) < r by monotonicity of the real m-th root.

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R2.H1 := by
  intro h k hk
  obtain ⟨m, hm, hS⟩ := h k hk
  refine ⟨(m : ℝ)⁻¹, by positivity, hS.mono ?_⟩
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  have h1 : (n : ℝ) < ((Erdos322.representationCount k n : ℕ) : ℝ) ^ m := by exact_mod_cast hn
  have h2 := Real.rpow_lt_rpow (by positivity) h1 (show (0 : ℝ) < (m : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h2
