import OMAStatements.S_arxiv_2209_06667

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06667.main := by
  intro V κ K s q hV hκ hK _ _ hVk h
  by_contra hc
  have := (div_lt_one (by linarith)).2 (by linarith : s < K + s)
  have := (div_le_iff₀ (by linarith)).1 hVk
  have := (lt_div_iff₀ (by linarith)).2 (by linarith : 1 / 3 * (1 + q) < q)
  rw [eq_div_iff hV.ne'] at h
  nlinarith [mul_nonneg hκ (by nlinarith : 0 ≤ q ^ 2 - 1 / 4)]
