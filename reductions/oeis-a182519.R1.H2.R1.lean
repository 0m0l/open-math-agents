import OMAReductions.R_oeis_a182519_R1

-- Reduction oeis-a182519.R1.H2.R1 of step oeis-a182519.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a182519_R1_H2_R1

open OMA.S_oeis_a182519 (prime)

/-- An upper bound for the prime-counting function. -/
def H1 : Prop :=
  ∀ x : ℕ, 17 ≤ x →
    (Nat.primeCounting x : ℝ) * (Real.log x - 6 / 5) ≤ x

/-- A short interval to the right of each prime contains a prime. -/
def H2 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p.Prime →
    ∃ q : ℕ, q.Prime ∧ p < q ∧
      (q : ℝ) - p < Real.log p * (Real.log p - 6 / 5)

private theorem prime_five : prime 5 = 11 :=
  Nat.nth_prime_four_eq_eleven

private theorem prime_six : prime 6 = 13 := by
  change Nat.nth Nat.Prime 5 = 13
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by decide : Nat.Prime 13)

private theorem prime_seven : prime 7 = 17 := by
  change Nat.nth Nat.Prime 6 = 17
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]
  exact Nat.nth_count (by decide : Nat.Prime 17)

private theorem two_lt_log_of_eight_le {x : ℝ} (hx : 8 ≤ x) :
    2 < Real.log x := by
  have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ x := by
    norm_num
    exact hx
  have hlog := Real.le_log_of_pow_le (by norm_num : (0 : ℝ) < 2) hpow
  norm_num at hlog
  linarith [Real.log_two_gt_d9]

theorem main : H1 → H2 → OMA.R_oeis_a182519_R1.H2 := by
  intro hcount hinterval n hn
  by_cases hn7 : 7 ≤ n
  · have h17 : 17 ≤ prime n := by
      rw [← prime_seven]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have hp : (prime n).Prime := Nat.prime_nth_prime (n - 1)
    have hindex : Nat.primeCounting (prime n) = n := by
      change Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1) + 1) = n
      rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
      omega
    have hc := hcount (prime n) h17
    rw [hindex] at hc
    obtain ⟨q, hq, hpq, hg⟩ := hinterval (prime n) h17 hp
    have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hq_index : n - 1 < Nat.count Nat.Prime q := by
      apply (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp
      rw [hq_eq]
      exact hpq
    have hnext : prime (n + 1) ≤ q := by
      unfold prime
      rw [← hq_eq]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have hgap : (prime (n + 1) : ℝ) - prime n <
        Real.log (prime n) * (Real.log (prime n) - 6 / 5) :=
      lt_of_le_of_lt (sub_le_sub_right (by exact_mod_cast hnext) _) hg
    have hn_pos : (0 : ℝ) < n := by
      exact_mod_cast (show 0 < n by omega)
    have hlog : 0 ≤ Real.log (prime n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ prime n by omega))
    calc
      _ < (n : ℝ) * (Real.log (prime n) * (Real.log (prime n) - 6 / 5)) :=
        mul_lt_mul_of_pos_left hgap hn_pos
      _ = ((n : ℝ) * (Real.log (prime n) - 6 / 5)) * Real.log (prime n) := by ring
      _ ≤ (prime n : ℝ) * Real.log (prime n) := mul_le_mul_of_nonneg_right hc hlog
  · interval_cases n
    · change (5 : ℝ) * ((prime 6 : ℝ) - prime 5) < prime 5 * Real.log (prime 5)
      rw [prime_five, prime_six]
      norm_num
      linarith [two_lt_log_of_eight_le (x := 11) (by norm_num)]
    · change (6 : ℝ) * ((prime 7 : ℝ) - prime 6) < prime 6 * Real.log (prime 6)
      rw [prime_six, prime_seven]
      norm_num
      linarith [two_lt_log_of_eight_le (x := 13) (by norm_num)]

end OMA.R_oeis_a182519_R1_H2_R1
