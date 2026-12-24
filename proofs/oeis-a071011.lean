import OMAStatements.S_oeis_a071011

open Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a071011.main := by
  intro m hm
  rw [eq_sq_add_sq_iff] at hm
  push Not at hm
  obtain ⟨p, hp, hpmod, hpodd⟩ := hm
  have hm0 := (mem_primeFactors.mp hp).2.2
  obtain ⟨k, hk⟩ := not_even_iff_odd.mp hpodd
  have h (k) : 4 ∣ ∑ i ∈ range (2 * k), p ^ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ,
        add_assoc, pow_succ, ← mul_one_add]
      exact dvd_add ih (dvd_mul_of_dvd_right (by omega) _)
  apply mod_eq_zero_of_dvd
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm0]
  simp only [mul_one]
  refine (h (k + 1)).trans ?_
  rw [show 2 * (k + 1) = m.factorization p + 1 by
    rw [factorization_def _ (prime_of_mem_primeFactors hp)]; omega]
  exact dvd_prod_of_mem _ hp
 