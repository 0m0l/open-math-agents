import OMAStatements.S_oeis_a202057

open OMA.S_oeis_a202057

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057.main) := by
  intro h
  have hn : ¬ ∃ t : ℕ, t ^ 2 = 3 := by
    rintro ⟨t, ht⟩
    have : t < 2 := by nlinarith
    interval_cases t <;> norm_num at ht
  have he : mordellExtension 3 := by
    refine ⟨5, by decide, ⟨2, 0⟩, ⟨0, 1⟩, ?_, Or.inr (by decide)⟩
    decide +kernel
  exact (by decide : ¬ (3 % 4 = 1 ∨ 3 % 4 = 2))
    ((h 3 (by decide) hn).mp he |>.2 3 Nat.prime_three dvd_rfl)
