import OMAReductions.R_Erdos288_erdos_288_R5_H1_R2

/-!
## Prime products in the singleton sieve

Taking logs reduces the goal to showing that ψ(b) exceeds the two omitted
prime sums plus 2(ψ(b) − θ(b)). The omitted sums leave a linear margin
of 3b log(2) / 40, which eventually dominates the square-root errors.
-/

open Chebyshev Finset Real

private lemma interval_prod_pos (a b : ℕ) :
    0 < ∏ p ∈ (Ioc a b).filter Nat.Prime, p :=
  prod_pos fun _ hp => (mem_filter.mp hp).2.pos

private lemma log_interval_prod {a b : ℕ} (hab : a ≤ b) :
    log ((∏ p ∈ (Ioc a b).filter Nat.Prime, p : ℕ) : ℝ) = θ b - θ a := by
  rw [Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (mem_filter.mp hp).2.ne_zero),
    eq_sub_iff_add_eq, add_comm]
  simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter]
  exact sum_Ioc_consecutive _ (Nat.zero_le a) hab

private lemma log_succ_bound (x : ℝ) (hx : 0 ≤ x) :
    log (x + 1) ≤ 2 * √x := by
  have h : √(x + 1) ≤ √x + 1 := by
    apply (sqrt_le_left (by positivity)).mpr
    nlinarith [sq_sqrt hx, sqrt_nonneg x]
  have hl := log_le_sub_one_of_pos (show 0 < √(x + 1) by positivity)
  rw [log_sqrt (by positivity)] at hl
  linarith

/-- The two omitted prime sums cost at most 37/40 of the linear term in
Chebyshev's lower bound for ψ. -/
private lemma cutoff_cost (b : ℕ) :
    θ (↑(b / 16 : ℕ)) + θ (↑(2 * b / 5 : ℕ)) ≤ 37 / 40 * b * log 2 := by
  have h : 80 * ((↑(b / 16 : ℕ) : ℝ) + ↑(2 * b / 5 : ℕ)) ≤ 37 * b := by
    exact_mod_cast (show 80 * (b / 16 + 2 * b / 5) ≤ 37 * b by omega)
  have h₁ := theta_le_log4_mul_x (Nat.cast_nonneg (b / 16))
  have h₂ := theta_le_log4_mul_x (Nat.cast_nonneg (2 * b / 5))
  rw [log_four_eq] at h₁ h₂
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R5_H1_R2.H1 := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have hd : 0 < 3 / 40 * log 2 := by positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (((2 * C + 2) / (3 / 40 * log 2)) ^ 2)
  refine ⟨B, fun b hb => ?_⟩
  have hb' : (0 : ℝ) < b := by exact_mod_cast (Nat.zero_le B).trans_lt hb
  have herr : (2 * C + 2) * √(b : ℝ) < 3 / 40 * b * log 2 := by
    have h := lt_sqrt_of_sq_lt (hB.trans (Nat.cast_lt.mpr hb))
    have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp h) (sqrt_pos.2 hb')
    calc
      _ < √(b : ℝ) * (3 / 40 * log 2) * √(b : ℝ) := hm
      _ = (√(b : ℝ)) ^ 2 * (3 / 40 * log 2) := by ring
      _ = _ := by rw [sq_sqrt hb'.le]; ring
  change Nat.lcmUpto b < _
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul]
  have h₀ : (0 : ℝ) < Nat.lcmUpto b := by exact_mod_cast Nat.lcmUpto_pos b
  have h₁ : (0 : ℝ) < (∏ p ∈ (Ioc (b / 16) b).filter Nat.Prime, p : ℕ) := by
    exact_mod_cast interval_prod_pos (b / 16) b
  have h₂ : (0 : ℝ) < (∏ p ∈ (Ioc (2 * b / 5) b).filter Nat.Prime, p : ℕ) := by
    exact_mod_cast interval_prod_pos (2 * b / 5) b
  rw [← log_lt_log_iff h₀ (mul_pos h₁ h₂), log_mul h₁.ne' h₂.ne',
    ← psi_eq_log_lcmUpto, log_interval_prod (show b / 16 ≤ b by omega),
    log_interval_prod (show 2 * b / 5 ≤ b by omega)]
  linarith only [psi_ge b, hC b, cutoff_cost b, log_succ_bound b hb'.le, herr]
