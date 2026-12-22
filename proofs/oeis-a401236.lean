import OMAStatements.S_oeis_a401236

namespace OMA.A401236P
open OMA.S_oeis_a401236

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := Nat.prime_nth_prime i

theorem weight_pos (i : ℕ) : 0 < primeWeight i :=
  Finset.prod_pos fun j _ => (primeAt_prime j).pos

theorem weight_succ (i : ℕ) : primeWeight (i + 1) = primeWeight i * primeAt i := by
  simp [primeWeight, Finset.prod_range_succ]

theorem weight_ge (i : ℕ) : i < primeWeight i := by
  induction i with
  | zero => simp [primeWeight]
  | succ k ih =>
    rw [weight_succ]
    have := (primeAt_prime k).two_le
    nlinarith

theorem digits_sum (m k : ℕ) :
    ∑ i ∈ Finset.range k, primeDigit m i * primeWeight i = m % primeWeight k := by
  induction k with
  | zero => simp [primeWeight, Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, weight_succ, Nat.mod_mul, primeDigit]
    ring

theorem log_one : primorialLog 1 = 0 := by simp [primorialLog]

theorem log_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a * b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [((Nat.perm_primeFactorsList_mul ha hb).map _).sum_eq, List.map_append, List.sum_append]

theorem log_prime_pow (i e : ℕ) :
    primorialLog (primeAt i ^ e) = e * primeWeight i := by
  induction e with
  | zero => simp [log_one]
  | succ e ih =>
    have hp := primeAt_prime i
    rw [pow_succ, log_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih]
    have : primorialLog (primeAt i) = primeWeight i := by
      simp only [primorialLog, Nat.primeFactorsList_prime hp, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      congr 1
      exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    rw [this]
    ring

theorem log_exp (m : ℕ) : primorialLog (primorialExp m) = m := by
  have key : ∀ k, primorialLog (∏ i ∈ Finset.range k, primeAt i ^ primeDigit m i) =
      ∑ i ∈ Finset.range k, primeDigit m i * primeWeight i := by
    intro k
    induction k with
    | zero => simp [log_one]
    | succ k ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ,
        log_mul (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (primeAt_prime j).ne_zero)
          (pow_ne_zero _ (primeAt_prime k).ne_zero), ih, log_prime_pow]
  unfold primorialExp
  rw [key, digits_sum, Nat.mod_eq_of_lt (weight_ge m)]

end OMA.A401236P

open OMA.S_oeis_a401236 OMA.A401236P in
theorem OMA.solution : type_of% @OMA.S_oeis_a401236.main := by
  intro n
  unfold a
  rw [log_exp]
  exact (Nat.find_spec (Nat.exists_infinite_primes (primeWeight n + 2))).2
