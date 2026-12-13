import OMAReductions.R_oeis_a158361_R1

/-- The witness 1 works for every prime except 17; for 17 use 2. -/
theorem OMA.solution : OMA.R_oeis_a158361_R1.H2 := by
  intro q hq
  by_cases he : q = 17
  · subst q
    exact ⟨2, by norm_num, by norm_num⟩
  · refine ⟨1, ?_, ?_⟩
    · intro hd
      have hd' : q ∣ (1 : ℕ) := by exact_mod_cast hd
      exact hq.ne_one (Nat.dvd_one.mp hd')
    · intro hd
      have hd' : q ∣ (17 : ℕ) := by
        exact_mod_cast (show (q : ℤ) ∣ (17 : ℤ) by simpa using hd)
      exact he ((Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp hd')
