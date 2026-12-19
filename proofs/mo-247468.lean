import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  refine ⟨?_, fun w hw => ?_⟩
  · rw [div_mul_cancel₀ _ hs.ne', show 1 - μ - 1 = -μ by ring, abs_neg, abs_of_nonneg hμ0]
  · rw [abs_le] at hw
    have h1 : (1-μ)/s ≤ w := by
      rw [div_le_iff₀ hs]
      linarith [hw.1]
    have h2 : 0 ≤ (1-μ)/s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h2, abs_of_nonneg (le_trans h2 h1)]
    exact h1
