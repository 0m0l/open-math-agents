import OMAReductions.R_oeis_a091666_R1

-- Credit: @sashaMSU
-- The Chebyshev bound at the nth prime suffices for the denominator asymptotic.
open Filter Real
open scoped Topology
open OMA.S_oeis_a091666 (primeAt)

namespace PrimeLogSum

private lemma primeAt_ge (n : ℕ) : n ≤ primeAt n := by
  have := Nat.add_two_le_nth_prime (n-1)
  unfold primeAt
  omega

/-- Apply the elementary lower bound for pi(x) at the nth prime itself. -/
private lemma primeAt_bound {n : ℕ} (hn : 1 ≤ n) :
    (primeAt n : ℝ) ≤ 6 * (n : ℝ) * log (primeAt n) := by
  let p := primeAt n
  have p2 : 2 ≤ p := (Nat.prime_nth_prime (n-1)).two_le
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p2
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi : p.primeCounting = n := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (n-1)+1) = n
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have lpos : 0 < log p := log_pos (by linarith)
  have hc := Chebyshev.pi_ge p
  rw [hpi, div_le_iff₀ lpos] at hc
  have hl : log ((p:ℝ)+1) ≤ 2*log p := by
    calc
      _ ≤ log ((p:ℝ)^2) := log_le_log (by linarith) (by nlinarith [sq_nonneg ((p:ℝ)-2)])
      _ = _ := by rw [Real.log_pow]; norm_num
  have hhalf := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) (show (0:ℝ) ≤ p by positivity)
  have hnlog := mul_le_mul_of_nonneg_right hn' lpos.le
  change (p:ℝ) ≤ 6*n*log p
  nlinarith

private lemma prime_log_ratio :
    Tendsto (fun n : ℕ => log (primeAt n) / log n) atTop (𝓝 1) := by
  have hP : Tendsto (fun n : ℕ => (primeAt n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ primeAt n by exact_mod_cast primeAt_ge n))
      tendsto_natCast_atTop_atTop
  have hL := Real.tendsto_log_atTop.comp hP
  have hsmall : Tendsto (fun x : ℝ => (log 6 + log x)/x) atTop (𝓝 0) := by
    simpa [add_div] using ((tendsto_const_nhds (x := log 6)).div_atTop tendsto_id).add
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlower : Tendsto (fun n : ℕ => 1-(log 6+log (log (primeAt n)))/log (primeAt n))
      atTop (𝓝 1) := by simpa using (hsmall.comp hL).const_sub 1
  have hrev : Tendsto (fun n : ℕ => log n / log (primeAt n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have pn : (n:ℝ) ≤ primeAt n := by exact_mod_cast primeAt_ge n
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      have lp : 0<log (primeAt n) := log_pos (by linarith)
      have h := log_le_log (by linarith : (0:ℝ)<primeAt n) (primeAt_bound (by omega : 1≤n))
      rw [log_mul (by positivity) lp.ne', log_mul (by norm_num) (by positivity)] at h
      rw [le_div_iff₀ lp, sub_mul, one_mul, div_mul_cancel₀ _ lp.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
      have pn : (n:ℝ) ≤ primeAt n := by exact_mod_cast primeAt_ge n
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_iff₀ (log_pos (by linarith : (1:ℝ)<primeAt n)), one_mul]
      exact log_le_log (by linarith) pn
  simpa [inv_div] using hrev.inv₀ (by norm_num : (1:ℝ)≠0)

private lemma sumLogEq (R : ℕ) :
    ∑ k ∈ Finset.Icc 1 R, Real.log (k : ℝ) = Real.log (R.factorial : ℝ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ R + 1), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos R).ne'), add_comm]

end PrimeLogSum

open PrimeLogSum Finset in
theorem OMA.solution : OMA.R_oeis_a091666_R1.H4 := by
  unfold OMA.R_oeis_a091666_R1.H4
  have invLog : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show
    Tendsto (fun n : ℕ => 1 - (Real.log (n : ℝ))⁻¹) atTop (nhds 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub invLog) prime_log_ratio
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1<N)
    have hlog := Real.log_pos hNr
    have hsum : ∑ i ∈ Icc 1 N, Real.log (i:ℝ) ≤ ∑ i ∈ Icc 1 N, Real.log (primeAt i : ℝ) := by
      apply sum_le_sum
      intro i hi
      have hi' := (Finset.mem_Icc.mp hi).1
      apply Real.log_le_log (by exact_mod_cast hi')
      exact_mod_cast primeAt_ge i
    rw [sumLogEq] at hsum
    have hExp := Real.pow_div_factorial_le_exp (N:ℝ) (by positivity) N
    have hfac : (0:ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hN0 : (0:ℝ) < N := by linarith
    have ht := Real.log_le_log (by positivity) hExp
    rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at ht
    apply (le_div_iff₀ (mul_pos hN0 hlog)).2
    calc (1 - (Real.log (N : ℝ))⁻¹) * (N * Real.log (N : ℝ)) =
        N * Real.log (N : ℝ) - N := by field_simp
      _ ≤ Real.log (N.factorial : ℝ) := by linarith
      _ ≤ _ := hsum
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
    have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1<N)
    have hlog := Real.log_pos hNr
    have hN0 : (0:ℝ)<N := by linarith
    have hm : Monotone primeAt :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone.comp
        (fun _ _ h => Nat.sub_le_sub_right h 1)
    have hsum : ∑ i ∈ Icc 1 N, Real.log (primeAt i : ℝ) ≤ ∑ i ∈ Icc 1 N, Real.log (primeAt N : ℝ) := by
      apply sum_le_sum
      intro i hi
      have mem := Finset.mem_Icc.mp hi
      have pos : 0 < primeAt i := by have := primeAt_ge i; omega
      exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hm mem.2)
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
    calc _ ≤ ((N : ℝ)*Real.log (primeAt N : ℝ)) / (N * Real.log (N : ℝ)) :=
          div_le_div_of_nonneg_right hsum (mul_pos hN0 hlog).le
      _ = _ := by field_simp
