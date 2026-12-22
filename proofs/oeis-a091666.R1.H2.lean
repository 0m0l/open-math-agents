import OMAReductions.R_oeis_a091666_R1

/-!
# A polynomial upper bound for the indexed primes
Credit: @Oceanswave

Chebyshev's lower bound for the prime-counting function at n³ gives at
least n primes below or equal to n³ as soon as n ≥ 10.
-/

open Filter OMA.S_oeis_a091666
namespace PrimeIndexBound

lemma cubic_bound {n : ℕ} (hn : 10 ≤ n) : primeAt n ≤ n^3 := by
  have ht : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  have hpos : (1 : ℝ) < (n : ℝ)^3 := by nlinarith [show (0:ℝ) ≤ (n:ℝ)^2*((n:ℝ)-10) by positivity]
  have hlog : Real.log (n : ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hp]
  have hplus : Real.log ((n:ℝ)^3+1) ≤ 3*(n:ℝ) := by
    calc
      _ ≤ Real.log (((n:ℝ)+1)^3) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (n:ℝ)])
      _ = 3 * Real.log ((n:ℝ)+1) := by rw [Real.log_pow]; norm_num
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < n+1 by positivity)]
  have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlin : (n:ℝ) * Real.log ((n:ℝ)^3) ≤ (n:ℝ)^3 * Real.log 2 - Real.log ((n:ℝ)^3+1) := by
    rw [Real.log_pow]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left hhalf (show (0:ℝ) ≤ (n:ℝ)^3 by positivity),
      mul_le_mul_of_nonneg_left hlog hp.le,
      mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr ht),
      mul_nonneg hp.le (sub_nonneg.mpr ht)]
  have hcheb := Chebyshev.pi_ge (n^3)
  push_cast at hcheb
  have hreal := ((le_div_iff₀ (Real.log_pos hpos)).mpr hlin).trans hcheb
  have hc : n ≤ Nat.primeCounting (n^3) := by exact_mod_cast hreal
  have hlt : n-1 < Nat.count Nat.Prime (n^3+1) := (show n-1 < n by omega).trans_le hc
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hlt)

end PrimeIndexBound

theorem OMA.solution : OMA.R_oeis_a091666_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (10 : ℕ)] with n hn
  have hk := PrimeIndexBound.cubic_bound hn
  have hpos := Nat.add_two_le_nth_prime (n-1)
  have hpp : 0 < primeAt n := by unfold primeAt; omega
  calc
    _ ≤ Real.log ((n:ℝ)^3) := Real.log_le_log (by exact_mod_cast hpp) (by exact_mod_cast hk)
    _ = _ := by rw [Real.log_pow]; norm_num
