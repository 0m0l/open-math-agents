import OMAReductions.R_oeis_a121510_R1

-- Step oeis-a121510.R1.H2: hypothesis H2 of reduction oeis-a121510.R1
-- Credit: @survexman
-- H2 := {1, 2, 3, 5, 18} ⊆ {k : ℕ | ∃ x ∈ Function.periodicPts collatz, Function.minimalPeriod collatz x = k}

open OMA.S_oeis_a121510 in
theorem OMA.solution : OMA.R_oeis_a121510_R1.H2 := by
  have key : ∀ (n : ℕ) (x : ℤ), 0 < n → collatz^[n] x = x →
      (∀ k, 0 < k → k < n → collatz^[k] x ≠ x) →
      ∃ y ∈ Function.periodicPts collatz, Function.minimalPeriod collatz y = n := by
    intro n x hn hx hk
    have hp : Function.IsPeriodicPt collatz n x := hx
    refine ⟨x, ⟨n, hn, hp⟩, ?_⟩
    have hpos := hp.minimalPeriod_pos hn
    have hle := hp.minimalPeriod_le hn
    rcases Nat.lt_or_ge (Function.minimalPeriod collatz x) n with h | h
    · exact absurd (Function.isPeriodicPt_minimalPeriod collatz x) (hk _ hpos h)
    · omega
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  show ∃ y ∈ Function.periodicPts collatz, Function.minimalPeriod collatz y = k
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact key 1 0 (by norm_num) (by decide) (by intro k h1 h2; omega)
  · exact key 2 (-1) (by norm_num) (by decide) (by
      intro k h1 h2
      interval_cases k <;> decide)
  · exact key 3 1 (by norm_num) (by decide) (by
      intro k h1 h2
      interval_cases k <;> decide)
  · exact key 5 (-5) (by norm_num) (by decide) (by
      intro k h1 h2
      interval_cases k <;> decide)
  · exact key 18 (-17) (by norm_num) (by decide) (by
      intro k h1 h2
      interval_cases k <;> decide)
