import OMAStatements.S_mo_20326

open OMA.S_mo_20326
open Filter
open scoped Topology

private theorem expBound (m n : ℕ) : m + n + 2 ≤ (m + 2) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih (show 2 ≤ m + 2 by omega)
    omega

private theorem majorant (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ (p.1 + p.2)) := by
  have hs := summable_geometric_of_lt_one h0 h1
  simpa only [pow_add] using hs.mul_of_nonneg hs (fun n => pow_nonneg h0 n)
    (fun n => pow_nonneg h0 n)

private theorem termBound (q : ℂ) (r : ℝ) (hq : ‖q‖ ≤ r) (hr : r ≤ 1)
    (p : ℕ × ℕ) : ‖term q (p.1 + 2) (p.2 + 1)‖ ≤ r ^ (p.1 + p.2) := by
  simp only [term, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg q) hq _).trans
    (pow_le_pow_of_le_one ((norm_nonneg q).trans hq) hr
      (by linarith [expBound p.1 p.2]))

private theorem absSum (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => ‖term q (p.1 + 2) (p.2 + 1)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (termBound q ‖q‖ le_rfl hq.le)
    (majorant ‖q‖ (norm_nonneg q) hq)

private theorem termZero (m n : ℕ) : term 0 (m + 2) (n + 1) = 0 := by
  simp [term, zero_pow (show (m + 2) ^ (n + 1) ≠ 0 by positivity)]

private theorem boundary (q : ℂ) :
    Tendsto (fun r : ℝ => ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n)
      (𝓝[<] 1) (𝓝 (q / 2)) := by
  have hc : ContinuousAt (fun r : ℝ => q / (1 + (r : ℂ))) 1 := by
    apply ContinuousAt.div
    · exact continuousAt_const
    · fun_prop
    · norm_num
  have ht : Tendsto (fun r : ℝ => q / (1 + (r : ℂ))) (𝓝[<] 1) (𝓝 (q / 2)) := by
    have hh : Tendsto (fun r : ℝ => q / (1 + (r : ℂ))) (𝓝[<] 1)
        (𝓝 (q / (1 + ((1 : ℝ) : ℂ)))) := hc.continuousWithinAt
    norm_num at hh ⊢
    exact hh
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have hn : ‖-(r : ℂ)‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  calc
    q / (1 + (r : ℂ)) = q * (∑' n : ℕ, (-(r : ℂ)) ^ n) := by
      rw [tsum_geometric_of_norm_lt_one hn, div_eq_mul_inv, sub_neg_eq_add]
    _ = ∑' n : ℕ, (-1 : ℂ) ^ n * q * (r : ℂ) ^ n := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      rw [← neg_one_mul (r : ℂ), mul_pow]
      ring

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_20326.main := by
  refine ⟨?_, boundary, ?_, ?_⟩
  · intro q hq
    refine ⟨absSum q hq, ?_⟩
    have hs : Summable (Function.uncurry (fun m n : ℕ => term q (m + 2) (n + 1))) :=
      (absSum q hq).of_norm
    exact hs.tsum_comm.symm
  · simp [abelValue, termZero]
  · have h : Tendsto (fun q : ℂ => ∑' p : ℕ × ℕ, term q (p.1 + 2) (p.2 + 1))
        (𝓝 0) (𝓝 0) := by
      have ht := tendsto_tsum_of_dominated_convergence
        (f := fun (q : ℂ) (p : ℕ × ℕ) => term q (p.1 + 2) (p.2 + 1))
        (g := fun p : ℕ × ℕ => term 0 (p.1 + 2) (p.2 + 1))
        (𝓕 := 𝓝 (0 : ℂ))
        (majorant (1/2) (by norm_num) (by norm_num))
        (fun p => (show Continuous (fun q : ℂ => term q (p.1 + 2) (p.2 + 1)) by
          unfold term
          fun_prop).tendsto 0)
        (by
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1/2 by norm_num)] with q hq
          rw [Metric.mem_ball, dist_zero_right] at hq
          exact termBound q (1/2) hq.le (by norm_num))
      simpa [termZero] using ht
    have h' : Tendsto (fun q : ℂ => ∑' m : ℕ, ∑' n : ℕ, term q (m + 2) (n + 1))
        (𝓝 0) (𝓝 0) := by
      apply h.congr'
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with q hq
      rw [Metric.mem_ball, dist_zero_right] at hq
      exact (absSum q hq).of_norm.tsum_prod
    have hd : Tendsto (fun q : ℂ => q / 2) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.div_const (2 : ℂ)).tendsto (0 : ℂ)
    change Tendsto (fun q : ℂ => q / 2 + ∑' m : ℕ, ∑' n : ℕ, term q (m + 2) (n + 1)) (𝓝 0) (𝓝 0)
    simpa only [zero_add] using hd.add h'
