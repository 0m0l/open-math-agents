import OMAReductions.R_oeis_a091666_R1

/-!
# The average logarithm of the indexed primes
Credit: @Oceanswave

Chebyshev's lower bound for the prime-counting function at n³ gives at
least n primes below or equal to n³ as soon as n ≥ 10. Applying the
counting bound again at the indexed prime yields pₙ ≤ 12 n log n.
Stirling’s lower bound and monotonicity then squeeze the normalized sum.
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


lemma index_le (n : ℕ) : n ≤ primeAt n := by
  unfold primeAt
  have := Nat.add_two_le_nth_prime (n-1)
  omega

lemma prime_upper {n : ℕ} (hn : 10 ≤ n) :
    (primeAt n : ℝ) ≤ 12 * (n:ℝ) * Real.log n := by
  let p := primeAt n
  have hpn : n ≤ p := index_le n
  have htwo : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hcount : Nat.primeCounting p = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)+1) = n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hc := Chebyshev.pi_ge p
  rw [hcount, div_le_iff₀ (Real.log_pos (by linarith))] at hc
  have hlog : Real.log p ≤ 3 * Real.log n := by
    calc
      _ ≤ Real.log ((n:ℝ)^3) := Real.log_le_log (by linarith) (by exact_mod_cast cubic_bound hn)
      _ = _ := by rw [Real.log_pow]; norm_num
  have hplus : Real.log ((p:ℝ)+1) ≤ 2 * Real.log p := by
    calc
      _ ≤ Real.log ((p:ℝ)^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((p:ℝ)-2)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hhalf : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hln : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  change (p : ℝ) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (p : ℝ) by positivity),
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ) by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ)-2 by linarith) hln]

lemma log_factorial_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (k:ℝ) = Real.log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1), ih, Nat.factorial_succ,
      Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    ring

lemma lower_sum {n : ℕ} (hn : 10 ≤ n) :
    (n:ℝ)*Real.log n - n ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (primeAt k) := by
  have hs := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  have hln := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n))
  have hpi := Real.log_nonneg (show 1 ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
  calc
    _ ≤ Real.log (n.factorial:ℝ) := by linarith
    _ = _ := (log_factorial_sum n).symm
    _ ≤ _ := Finset.sum_le_sum fun k hk =>
      Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hk).1) (by exact_mod_cast index_le k)

lemma upper_sum {n : ℕ} (hn : 10 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, Real.log (primeAt k) ≤
      (n:ℝ)*(Real.log n + Real.log (Real.log n) + Real.log 12) := by
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hnpos : (0:ℝ) < n := by linarith
  have hpos : (0:ℝ) < primeAt n := by exact_mod_cast (show 0 < primeAt n by have := index_le n; omega)
  have hb : Real.log (primeAt n) ≤ Real.log n + Real.log (Real.log n) + Real.log 12 := by
    calc
      _ ≤ Real.log (12 * (n:ℝ) * Real.log n) := Real.log_le_log hpos (prime_upper hn)
      _ = _ := by rw [Real.log_mul (by positivity) hl.ne',Real.log_mul (by norm_num) hnpos.ne']; ring
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (primeAt n) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1,hkn⟩ := Finset.mem_Icc.mp hk
      have hkp : 0 < primeAt k := by have := index_le k; omega
      exact Real.log_le_log (by exact_mod_cast hkp) (by
        exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right hkn 1))
    _ = (n:ℝ)*Real.log (primeAt n) := by simp [Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hnpos.le

end PrimeIndexBound

theorem OMA.solution : OMA.R_oeis_a091666_R1.H4 := by
  have hl : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 1 / Real.log (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hl
  have h2 : Tendsto (fun n : ℕ => Real.log (Real.log (n:ℝ)) / Real.log (n:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have h3 : Tendsto (fun n : ℕ => Real.log 12 / Real.log (n:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => 1 - 1 / Real.log (n:ℝ)) atTop (nhds 1) by simpa using h1.const_sub 1)
    (show Tendsto (fun n : ℕ => 1 + Real.log (Real.log (n:ℝ)) / Real.log n + Real.log 12 / Real.log n)
      atTop (nhds 1) by simpa using (h2.const_add 1).add h3)
  · filter_upwards [eventually_ge_atTop (10:ℕ)] with n hn
    have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hl' : 0 < Real.log n := Real.log_pos (by linarith)
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (n:ℝ)*Real.log n - n := by field_simp
      _ ≤ _ := PrimeIndexBound.lower_sum hn
  · filter_upwards [eventually_ge_atTop (10:ℕ)] with n hn
    have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
    have hl' : 0 < Real.log n := Real.log_pos (by linarith)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ _ := PrimeIndexBound.upper_sum hn
      _ = _ := by field_simp
