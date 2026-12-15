import OMAReductions.R_oeis_a240775_R1

theorem OMA.solution : OMA.R_oeis_a240775_R1.H2 := by
  intro n _hn h
  rcases h with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 7 * k + 3 := ⟨n / 7, by omega⟩
    refine ⟨2 * (7 * k + 3), 2 * k + 1, 2 * (7 * k + 3) * (2 * k + 1), by positivity,
      by positivity, by positivity, ?_⟩
    have h1 : (7 * (k : ℚ) + 3) ≠ 0 := by positivity
    have h2 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 7 * k + 5 := ⟨n / 7, by omega⟩
    refine ⟨2 * (7 * k + 5), 2 * (k + 1), (7 * k + 5) * (k + 1), by positivity,
      by positivity, by positivity, ?_⟩
    have h1 : (7 * (k : ℚ) + 5) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 7 * k + 6 := ⟨n / 7, by omega⟩
    refine ⟨2 * (7 * k + 6), 2 * (k + 1), 2 * (7 * k + 6) * (k + 1), by positivity,
      by positivity, by positivity, ?_⟩
    have h1 : (7 * (k : ℚ) + 6) ≠ 0 := by positivity
    have h2 : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
