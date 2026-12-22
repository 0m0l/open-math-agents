import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1
theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨k, hk, s⟩ := h N
  have P (r) (_ : r = 11 ∨ r = 13 ∨ r = 17 ∨ r = 19) (g : ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ 30 * k + 19 → ¬ q ∣ 30 * k + r) : (30 * k + r).Prime := by
    by_contra hn
    have p := Nat.minFac_prime (show 30 * k + r ≠ 1 by omega)
    have := Nat.minFac_dvd (30 * k + r)
    have := p.two_le
    refine g _ p ?_ ((Nat.minFac_sq_le_self (by omega) hn).trans (by omega)) ‹_›
    by_contra!
    interval_cases (30 * k + r).minFac <;> omega
  exact ⟨30 * k + 11, ⟨P 11 (by omega) fun q a b c => (s q a b c).1, P 13 (by omega) fun q a b c => (s q a b c).2.1, P 17 (by omega) fun q a b c => (s q a b c).2.2.1, P 19 (by omega) fun q a b c => (s q a b c).2.2.2⟩, by omega⟩
