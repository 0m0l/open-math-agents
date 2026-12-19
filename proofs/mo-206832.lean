import OMAStatements.S_mo_206832

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  obtain ⟨t, h0, h1, h2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ε / 10 :=
    ⟨min (1 / 2) (ε / 10), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨t, h0, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have k (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ (3 * t) ^ 2) : √(a ^ 2 + b ^ 2) ≤ 3 * t :=
    Real.sqrt_le_iff.2 ⟨by linarith, h⟩
  simp only [OMA.S_mo_206832.euclid]
  linarith [k (1 - t - (1 - t)) (1 - t - (1 + t)) (by nlinarith), k (1 - t - (1 + t)) (1 - t - (1 - t)) (by nlinarith),
    k (1 - t - (1 + t)) (1 - t - (1 + t)) (by nlinarith)]
