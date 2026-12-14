import OMAReductions.R_oeis_a240775_R1

theorem OMA.solution : OMA.R_oeis_a240775_R1.H1 := by
  intro n hn h5
  by_cases h40 : n % 4 = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
    have hm : 1 ≤ m := by omega
    refine ⟨2 * m, 3 * m, 6 * m, by omega, by omega, by omega, ?_⟩
    push_cast
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    field_simp
    ring
  · by_cases h42 : n % 4 = 2
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 2 := ⟨n / 4, by omega⟩
      refine ⟨m + 1, 2 * (m + 1) * (2 * m + 1), 2 * (m + 1) * (2 * m + 1),
        by positivity, by positivity, by positivity, ?_⟩
      push_cast
      field_simp
      ring
    · by_cases h43 : n % 4 = 3
      · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m + 3 := ⟨n / 4, by omega⟩
        refine ⟨m + 1, 2 * (m + 1) * (4 * m + 3), 2 * (m + 1) * (4 * m + 3),
          by positivity, by positivity, by positivity, ?_⟩
        push_cast
        field_simp
        ring
      · have h41 : n % 4 = 1 := by omega
        rcases h5 with h52 | h53
        · obtain ⟨k, rfl⟩ : ∃ k, n = 20 * k + 17 := ⟨n / 20, by omega⟩
          refine ⟨5 * (k + 1), 2 * (k + 1) * (20 * k + 17), 10 * (k + 1) * (20 * k + 17),
            by positivity, by positivity, by positivity, ?_⟩
          push_cast
          field_simp
          ring
        · by_cases h40_13 : n % 40 = 13
          · obtain ⟨j, rfl⟩ : ∃ j, n = 40 * j + 13 := ⟨n / 40, by omega⟩
            refine ⟨10 * j + 4, (5 * j + 2) * (40 * j + 13), 2 * (5 * j + 2) * (40 * j + 13),
              by positivity, by positivity, by positivity, ?_⟩
            push_cast
            field_simp
            ring
          · obtain ⟨j, rfl⟩ : ∃ j, n = 40 * j + 33 := ⟨n / 40, by omega⟩
            refine ⟨10 * (j + 1), 2 * (j + 1) * (40 * j + 33), 5 * (j + 1) * (40 * j + 33),
              by positivity, by positivity, by positivity, ?_⟩
            push_cast
            field_simp
            ring
