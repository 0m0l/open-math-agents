import OMAReductions.R_oeis_a254688_R1

-- Credit: @kingwarthur

/-! Each n gets a prime pair from a kernel-checked search on minFac. -/

theorem OMA.solution : OMA.R_oeis_a254688_R1.H1 := by
  have h : ∀ n < 201, 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) → ∃ p < n, 1 < p ∧
      p.minFac = p ∧ (2 * n - p).minFac = 2 * n - p ∧
      (2 * n - p - p + 1).minFac = 2 * n - p - p + 1 := by decide +kernel
  intro n hn hpos hexcluded
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := h n (by omega) hpos hexcluded
  exact ⟨p, _, Nat.prime_def_minFac.2 ⟨h1, h2⟩, Nat.prime_def_minFac.2 ⟨by omega, h3⟩, by omega,
    by omega, Nat.prime_def_minFac.2 ⟨by omega, h4⟩⟩
