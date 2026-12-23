import OMAReductions.R_oeis_a357039_R1

-- Step oeis-a357039.R1.H1: hypothesis H1 of reduction oeis-a357039.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, n ≤ 100 → 2 ≤ n → ∃ x : ℕ, ad x = 2 * n
-- Each 2n ≤ 200 is a sum p + q of primes with p ≤ 19, and ad (p * q) = p + q.

open OMA.S_oeis_a357039

/-- For primes `p` and `q`, the arithmetic derivative of `p * q` is `p + q`. -/
theorem ad_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : ad (p * q) = p + q := by
  unfold ad
  rcases eq_or_ne p q with rfl | h
  · rw [← pow_two, Nat.primeFactors_prime_pow two_ne_zero hp, Finset.sum_singleton,
      hp.factorization_pow, Finsupp.single_eq_same, pow_two, Nat.mul_div_cancel _ hp.pos]
    ring
  · rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      Finset.singleton_union, Finset.sum_pair h, Nat.factorization_mul hp.ne_zero hq.ne_zero,
      hp.factorization, hq.factorization]
    simp [h, h.symm, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
    ring

/-- If `p` and `2n - p` are primes (a Goldbach pair), then `x = p (2n - p)` has `ad x = 2n`. -/
theorem of_goldbach {n p : ℕ} (hp : p.Prime) (hq : (2 * n - p).Prime) (h : p ≤ 2 * n) :
    ∃ x : ℕ, ad x = 2 * n :=
  ⟨p * (2 * n - p), by rw [ad_mul_prime hp hq]; omega⟩

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n h1 h2
  interval_cases n <;>
    first
    | (refine of_goldbach (p := 2) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 3) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 5) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 7) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 11) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 13) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 17) ?_ ?_ ?_ <;> norm_num <;> done)
    | (refine of_goldbach (p := 19) ?_ ?_ ?_ <;> norm_num <;> done)
