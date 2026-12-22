import OMAReductions.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1

-- Step MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1.H1: hypothesis H1 of reduction MinimalPrime.base_seventeen_f19_family_minimal_prime_question.R1.H2.R1
-- Credit: @saundersashley201
-- H1 := (∃ t : ℕ, (256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i).Prime) →   (∃ t : ℕ, ((4105 * 17 ^ (6 * t + 3) - 9) / 16).Prime)

theorem OMA.solution : OMA.R_MinimalPrime_base_seventeen_f19_family_minimal_prime_question_R1_H2_R1.H1 := by
  rintro ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hgeom : ∀ m : ℕ, 16 * ∑ i ∈ Finset.range m, 17 ^ i + 1 = 17 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have heq : (4105 * 17 ^ (6 * t + 3) - 9) / 16 =
      256 * 17 ^ (6 * t + 3) + 9 * ∑ i ∈ Finset.range (6 * t + 3), 17 ^ i := by
    have h := hgeom (6 * t + 3)
    omega
  rwa [heq]
