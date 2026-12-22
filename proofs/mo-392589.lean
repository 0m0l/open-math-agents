import OMAStatements.S_mo_392589
import Mathlib

namespace OMA.P392589
open OMA.S_mo_392589 MeasureTheory Set Real

noncomputable def P (n : ℕ) (a : ℝ) : ℝ := (ascPochhammer ℝ n).eval a

theorem P_succ (n : ℕ) (a : ℝ) : P (n + 1) a = P n a * (a + n) := ascPochhammer_succ_eval n a

theorem P_succ_left (n : ℕ) (a : ℝ) : P (n + 1) a = a * P n (a + 1) := by
  simp [P, ascPochhammer_succ_left, Polynomial.eval_comp]

theorem P_pos (n : ℕ) {a : ℝ} (ha : 0 < a) : 0 < P n a := ascPochhammer_pos n a ha

theorem ratio (n : ℕ) : P n (1 / 4) = P n (5 / 4) / (4 * n + 1) := by
  have h1 := P_succ n (1 / 4)
  have h2 := P_succ_left n (1 / 4)
  rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h2
  rw [eq_div_iff (by positivity)]
  linarith

theorem half_le (n : ℕ) : P n (1 / 2) ≤ n.factorial := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [P_succ, Nat.factorial_succ]
    push_cast
    have h0 : 0 ≤ P n (1 / 2) := (P_pos n (by norm_num)).le
    nlinarith

/-- The binomial coefficient of `(1 + y) ^ (-1/2)`. -/
theorem choose_eq (n : ℕ) :
    Ring.choose (-(1 / 2 : ℝ)) n = (-1) ^ n * (P n (1 / 2) / n.factorial) := by
  rw [Ring.choose_neg']
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
  rw [Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hm : Ring.multichoose (1 / 2 : ℝ) n = P n (1 / 2) / n.factorial := by
    rw [eq_div_iff hf, P, ← h]; ring
  rw [hm, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

theorem J_eq (m : ℕ) : ∫ x in (0 : ℝ)..1, x ^ m * log x = -1 / ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  let F : ℝ → ℝ := fun x => x ^ m * (x * log x) / (m + 1) - x ^ (m + 1) / (m + 1) ^ 2
  have hF : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (x ^ m * log x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1 := ((hasDerivAt_pow (m + 1) x).mul (Real.hasDerivAt_log hx0)).div_const (m + 1)
    have h2 := (hasDerivAt_pow (m + 1) x).div_const (((m : ℝ) + 1) ^ 2)
    have h3 := h1.sub h2
    have e : F = fun x => x ^ (m + 1) * log x / (m + 1) - x ^ (m + 1) / (m + 1) ^ 2 := by
      funext y; simp only [F]; ring
    rw [e]
    refine h3.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply Continuous.continuousOn
    exact (((continuous_pow m).mul Real.continuous_mul_log).div_const _).sub
      ((continuous_pow _).div_const _)
  have hint : IntervalIntegrable (fun x => x ^ m * log x) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hF hint]
  simp [F]
  try ring

theorem J_int (m : ℕ) : IntegrableOn (fun x : ℝ => x ^ m * log x) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_log'.continuousOn_mul (continuous_pow m).continuousOn)

theorem J_set (m : ℕ) : ∫ x in Ioc (0 : ℝ) 1, x ^ m * log x = -1 / ((m : ℝ) + 1) ^ 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, J_eq]

theorem J_norm (m : ℕ) : ∫ x in Ioc (0 : ℝ) 1, ‖x ^ m * log x‖ = 1 / ((m : ℝ) + 1) ^ 2 := by
  have : ∫ x in Ioc (0 : ℝ) 1, ‖x ^ m * log x‖ = ∫ x in Ioc (0 : ℝ) 1, -(x ^ m * log x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have h1 : log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    have h2 : 0 ≤ x ^ m := pow_nonneg hx.1.le m
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h2 h1)]
  rw [this, integral_neg, J_set]
  ring

theorem pointwise (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => Ring.choose (-(1 / 2 : ℝ)) n * x ^ (4 * n) * log x)
      (log x / Real.sqrt (1 + x ^ 4)) := by
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1; simp
  · have hy : x ^ 4 ∈ EMetric.ball (0 : ℝ) 1 := by
      show edist (x ^ 4) 0 < 1
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact ENNReal.ofReal_lt_one.2 (pow_lt_one₀ hx.1.le h1 (by norm_num))
    have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -(1 / 2 : ℝ))).hasSum hy
    simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
      zero_add] at hs
    have e : (1 + x ^ 4) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + x ^ 4) := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      exact (one_div _).symm
    rw [e] at hs
    have := hs.mul_right (log x)
    have e2 : (fun n : ℕ => Ring.choose (-(1 / 2 : ℝ)) n * x ^ (4 * n) * log x) =
        fun i => Ring.choose (-(1 / 2 : ℝ)) i * (x ^ 4) ^ i * log x := by
      funext n; rw [pow_mul]
    rw [e2, show log x / Real.sqrt (1 + x ^ 4) = 1 / Real.sqrt (1 + x ^ 4) * log x by ring]
    exact this

end OMA.P392589

open OMA.P392589 OMA.S_mo_392589 MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_392589.main := by
  let F : ℕ → ℝ → ℝ := fun n x => Ring.choose (-(1 / 2 : ℝ)) n * (x ^ (4 * n) * log x)
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    fun n => (J_int (4 * n)).const_mul _
  have hbound : ∀ n : ℕ, |Ring.choose (-(1 / 2 : ℝ)) n| ≤ 1 := by
    intro n
    rw [choose_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (P_pos n (by norm_num)).le (by positivity))]
    rw [div_le_one (by positivity)]
    exact half_le n
  have hnorm : ∀ n, ∫ x in Ioc (0 : ℝ) 1, ‖F n x‖ =
      |Ring.choose (-(1 / 2 : ℝ)) n| * (1 / ((4 * n : ℕ) + 1 : ℝ) ^ 2) := by
    intro n
    simp only [F, norm_mul, Real.norm_eq_abs]
    rw [integral_const_mul]
    congr 1
    have := J_norm (4 * n)
    simp only [norm_mul, Real.norm_eq_abs] at this
    rw [this]
  have hsum : Summable fun n => ∫ x in Ioc (0 : ℝ) 1, ‖F n x‖ := by
    simp only [hnorm]
    have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    have h1 : 1 / (((4 * n : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    calc |Ring.choose (-(1 / 2 : ℝ)) n| * (1 / (((4 * n : ℕ) : ℝ) + 1) ^ 2)
        ≤ 1 * (1 / (((4 * n : ℕ) : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by rw [one_mul]; exact h1
  have hts := integral_tsum_of_summable_integral_norm hFint hsum
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hpt : ∫ x in Ioc (0 : ℝ) 1, log x / Real.sqrt (1 + x ^ 4) =
      ∫ x in Ioc (0 : ℝ) 1, ∑' n, F n x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have := (pointwise x hx).tsum_eq
    show log x / Real.sqrt (1 + x ^ 4) = ∑' n, F n x
    rw [← this]
    simp only [F, mul_assoc]
  rw [hpt, ← hts]
  have hterm : ∀ n, ∫ x in Ioc (0 : ℝ) 1, F n x =
      -((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 4) *
        (ascPochhammer ℝ n).eval (1 / 2) /
        ((ascPochhammer ℝ n).eval (5 / 4) * (ascPochhammer ℝ n).eval (5 / 4) *
          (n.factorial : ℝ)) * (-1) ^ n) := by
    intro n
    simp only [F]
    rw [integral_const_mul, J_set, choose_eq]
    have hr := ratio n
    simp only [P] at hr
    rw [hr]
    have h5 : 0 < (ascPochhammer ℝ n).eval (5 / 4 : ℝ) := ascPochhammer_pos n _ (by norm_num)
    have hf : (0 : ℝ) < n.factorial := by positivity
    simp only [P]
    push_cast
    field_simp
  simp only [hterm, hyp3F2]
  rw [tsum_neg]
