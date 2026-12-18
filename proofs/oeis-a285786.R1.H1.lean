import OMAReductions.R_oeis_a285786_R1

-- Credit: @kingwarthur

/-! Prime witnesses between twice consecutive squares for n = 1,...,150, by a kernel-checked search. -/

theorem OMA.solution : OMA.R_oeis_a285786_R1.H1 := by
  have h : ∀ n < 151, 1 ≤ n → ∃ d < 4 * n, 1 < 2 * (n - 1) ^ 2 + 1 + d ∧
      2 * (n - 1) ^ 2 + 1 + d ≤ 2 * n ^ 2 ∧
      (2 * (n - 1) ^ 2 + 1 + d).minFac = 2 * (n - 1) ^ 2 + 1 + d := by decide +kernel
  intro n hn hpos
  obtain ⟨d, -, h1, h2, h3⟩ := h n (by omega) hpos
  exact ⟨_, Nat.prime_def_minFac.2 ⟨h1, h3⟩, by omega, h2⟩
