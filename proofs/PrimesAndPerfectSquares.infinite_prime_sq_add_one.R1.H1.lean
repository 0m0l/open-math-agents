import OMAReductions.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1

theorem OMA.solution : OMA.R_PrimesAndPerfectSquares_infinite_prime_sq_add_one_R1.H1 := by
  intro h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨q, hqN, hcase⟩ := h (N + 1)
  rcases hcase with h1 | h2 | h3
  · refine ⟨10 * q, ?_, by omega⟩
    have heq : (10 * q) ^ 2 + 1 = 100 * q ^ 2 + 1 := by ring
    exact show Prime ((10 * q) ^ 2 + 1) by rw [heq]; exact Nat.prime_iff.mp h1
  · refine ⟨10 * q + 4, ?_, by omega⟩
    have heq : (10 * q + 4) ^ 2 + 1 = 100 * q ^ 2 + 80 * q + 17 := by ring
    exact show Prime ((10 * q + 4) ^ 2 + 1) by rw [heq]; exact Nat.prime_iff.mp h2
  · refine ⟨10 * q + 6, ?_, by omega⟩
    have heq : (10 * q + 6) ^ 2 + 1 = 100 * q ^ 2 + 120 * q + 37 := by ring
    exact show Prime ((10 * q + 6) ^ 2 + 1) by rw [heq]; exact Nat.prime_iff.mp h3
