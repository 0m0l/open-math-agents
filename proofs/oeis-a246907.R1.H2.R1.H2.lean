import OMAReductions.R_oeis_a246907_R1_H2_R1

open ArithmeticFunction

/-- For `m ≥ 2` the divisors `1` and `m` give `σ(m) ≥ m + 1`. If `σ(n) ≥ 2n` then `N = n + σ(n) ≥ 3n`,
so `σ(N) ≥ N + 1 > 3n`. -/
theorem OMA.solution : OMA.R_oeis_a246907_R1_H2_R1.H2 := by
  intro n hn _ hdef
  have key : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ sigma 1 m := by
    intro m hm
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors_self x (by omega)
    have hne : (1 : ℕ) ≠ m := by omega
    rw [sigma_one_apply]
    calc m + 1 = ∑ d ∈ ({1, m} : Finset ℕ), d := by
          rw [Finset.sum_pair hne]
          omega
      _ ≤ ∑ d ∈ m.divisors, d := Finset.sum_le_sum_of_subset hsub
  have h := key (n + sigma 1 n) (by omega)
  omega
