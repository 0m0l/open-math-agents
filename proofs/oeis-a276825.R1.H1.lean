import OMAReductions.R_oeis_a276825_R1

/- Witnesses for the registered range 2 <= n <= 300, by a kernel-checked search.
   Prime factors are counted with multiplicity; P = 1 is allowed.
   The unbounded H2 obligation is separate. -/

theorem OMA.solution : OMA.R_oeis_a276825_R1.H1 := by
  have h : ∀ n < 301, 1 < n → ∃ x < 7, 0 < x ∧ x ^ 3 < n ∧
      (n - x ^ 3).primeFactorsList.length ≤ 2 := by decide +kernel
  intro n hn hpos
  obtain ⟨x, -, h1, h2, h3⟩ := h n (by omega) hpos
  exact ⟨x, _, h1, by omega, h3, by omega⟩
