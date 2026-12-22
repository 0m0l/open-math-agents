import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2

-- Credit: @NathanNT
open Filter Real

-- After taking logs, both losses are bounded by a fixed multiple
-- of (log log N)^(k+1). Compare it separately to log N and (log N)^γ.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2.H3 := by
  intro C k γ hγ
  let B := |C| * 11 ^ k
  let K := 32 + 3 * B
  have hB : 0 ≤ B := by unfold B; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small (s : ℝ) (hs : 0 < s) :
      ∀ᶠ x : ℝ in atTop, K * log x ^ (k + 1) ≤ x ^ s := by
    have h := (isLittleO_log_rpow_rpow_atTop (↑(k + 1 : ℕ) : ℝ) hs).const_mul_left K
    filter_upwards [h.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x he hx
    have hlog := log_nonneg hx
    have hx0 := zero_le_one.trans hx
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ K * log x ^ (k+1) by positivity),
      abs_of_nonneg (Real.rpow_nonneg hx0 s)] using he
  filter_upwards [ht.eventually (small γ hγ), ht.eventually (small 1 zero_lt_one),
    ht.eventually (eventually_gt_atTop 0),
    ht.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    eventually_gt_atTop 0] with N hbig hfit hx hy hN
  intro q M hq hM hqsize hMsize
  let x := log (N : ℝ)
  let y := log x
  let P := y ^ (k+1)
  change 0 < x at hx
  change 1 ≤ y at hy
  change K * P ≤ x ^ γ at hbig
  change K * P ≤ x ^ (1 : ℝ) at hfit
  rw [Real.rpow_one] at hfit
  have hP : 1 ≤ P := one_le_pow₀ hy
  have hyP : y ≤ P := by simpa [P] using pow_le_pow_right₀ hy (Nat.le_add_left 1 k)
  have hkP : y ^ k ≤ P := pow_le_pow_right₀ hy (Nat.le_succ k)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hq0 : (0 : ℝ) < q := by positivity
  have hM0 : (0 : ℝ) < M := by positivity
  have hqlog : log (2 * (q : ℝ)) ≤ 11 * y := by
    have hu : 2 * (q : ℝ) ≤ 8 * x ^ (3 : ℝ) := by
      change (q : ℝ) ≤ 4 * x ^ (3 : ℝ) at hqsize
      linarith
    have h := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) (by positivity), Real.log_rpow hx] at h
    change log (2 * (q : ℝ)) ≤ log 8 + 3 * y at h
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 8)]
  have hMlog : log (M : ℝ) ≤ B * P := by
    have h := Real.log_le_log hM0 hMsize
    rw [Real.log_exp] at h
    have hn : 0 ≤ log (2 * (q : ℝ)) := log_nonneg (by linarith)
    refine h.trans ((mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hn hqlog k)
      (by positivity) (abs_nonneg C)).trans ?_)
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hkP hB
  have hb : 0 ≤ B * P := mul_nonneg hB (zero_le_one.trans hP)
  change (32 + 3 * B) * P ≤ x at hfit
  change (32 + 3 * B) * P ≤ x ^ γ at hbig
  constructor
  · have hn : (0 : ℝ) < N := by positivity
    have he : (4 : ℝ) * M ≤ N := by
      apply (Real.log_le_log_iff (by positivity) hn).mp
      rw [Real.log_mul (by norm_num) hM0.ne']
      change log 4 + log (M : ℝ) ≤ x
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)]
    exact_mod_cast he
  · apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hq0.ne', Real.log_pow, Nat.cast_ofNat]
    have hq' := (Real.log_le_log hq0 (show (q : ℝ) ≤ 2 * q by linarith)).trans hqlog
    change log 16 + log (q : ℝ) + 3 * log (M : ℝ) < x ^ γ
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 16)]
