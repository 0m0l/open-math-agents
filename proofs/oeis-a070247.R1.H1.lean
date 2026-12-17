import OMAReductions.R_oeis_a070247_R1

theorem OMA.solution : OMA.R_oeis_a070247_R1.H1 := by
  intro k _ _
  have ⟨d, _, a, b, c⟩ : ∃ d ∈ [17, 73, 257, 353, 10753, 19841, 1514497, 458924033, 1265011073, 106907803649, 1856104284667693057, 3635898263938497962802538435084289, 1702047085242613845984907230501142529], d ∣ 10 ^ 2 ^ k + 1 ∧ d ≠ 1 ∧ d ≠ 10 ^ 2 ^ k + 1 := by
    interval_cases k <;> decide +kernel
  exact Nat.not_prime_of_dvd_of_ne a b c
