import OMAReductions.R_oeis_a256963_R1

open Filter Finset

private theorem estimate (g u : ℕ → ℝ) (n k : ℕ) (hn : 0 < n) (hk : 2*k ≤ n)
    (bd : ∀ i, |g i| ≤ 20*((i:ℝ)+1)) :
    ((∑ i ∈ range n, u i * g (i+2*k)) / (n:ℝ)^2)^2 ≤
      1600 * ((∑ i ∈ range n, (u i)^2) / (n:ℝ)) := by
  have pn : (0:ℝ) < n := by positivity
  have l : ∑ i ∈ range n, g (i+2*k)^2 ≤ (n:ℝ)*(40*n)^2 := by
    calc
      _ ≤ ∑ _i ∈ range n, (40*(n:ℝ))^2 := by
        apply sum_le_sum
        intro i hi
        have h : ((i+2*k:ℕ):ℝ)+1 ≤ 2*n := by
          have := mem_range.mp hi
          exact_mod_cast (show i+2*k+1 ≤ 2*n by omega)
        rw [← sq_abs]
        have e := bd (i+2*k)
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
      _ = _ := by simp
  have v := sum_mul_sq_le_sq_mul_sq (range n) u (fun i => g (i+2*k))
  have lu : 0 ≤ ∑ i ∈ range n, (u i)^2 := by positivity
  have h := v.trans (mul_le_mul_of_nonneg_left l lu)
  rw [div_pow]
  apply (div_le_iff₀ (by positivity)).mpr
  apply h.trans_eq
  field_simp
  <;> ring

theorem OMA.solution : OMA.R_oeis_a256963_R1.H1 := by
  intro g w bd hyp
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ) < ε^2/6400 by positivity))).exists
  obtain ⟨avg,err⟩ := hyp k
  filter_upwards [avg.eventually (gt_mem_nhds hk),
    Metric.tendsto_nhds.mp err (ε/2) (by positivity),eventually_ge_atTop (2*k+1)] with n ha he hn
  rw [Real.dist_eq,sub_zero] at he ⊢
  have e := estimate g (w k) n k (by omega) (by omega) bd
  have sm : |(∑ i ∈ range n, w k i * g (i+2*k)) / (n:ℝ)^2| < ε/2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [sum_sub_distrib,sub_div] at he
  rw [abs_lt] at he sm ⊢
  constructor <;> linarith
