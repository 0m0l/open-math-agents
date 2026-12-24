import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2

-- Credit: @NathanNT
open Filter Real

-- Write Y = K^c. We have N ≤ sY and t ≤ sY², so the integer
-- quotient costs at most sY⁴. The extra log log factor absorbs 512 Y⁴.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2.H3 := by
  intro c
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (tendsto_log_atTop.eventually (eventually_gt_atTop (4 * (c : ℝ) + 513)))]
    with N hn hnlog hx
  let x := log (log (N : ℝ))
  let K := exp (x ^ 16)
  let Y := K ^ c
  change 4 * (c : ℝ) + 513 < x at hx
  have hx1 : 1 ≤ x := by linarith [(Nat.cast_nonneg (α := ℝ) c)]
  have hx16 : 1 ≤ x ^ 16 := one_le_pow₀ hx1
  have hk : 2 ≤ K := by
    unfold K
    linarith [Real.add_one_le_exp (x ^ 16)]
  have hy : 1 ≤ Y := one_le_pow₀ (show 1 ≤ K by linarith)
  have hy0 := zero_lt_one.trans_le hy
  refine ⟨hn, hk, ?_⟩
  intro s t M b hs hu hNM hM hb
  have hn0 : (0 : ℝ) < N := by positivity
  have hs0 : (0 : ℝ) < s := (div_pos hn0 hy0).trans_le hs
  have hs1 : 1 ≤ s := Nat.succ_le_of_lt (by exact_mod_cast hs0)
  rw [max_eq_right hs1] at hM
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hs' : (N : ℝ) ≤ s * Y := (div_le_iff₀ hy0).mp hs
  have ht' : (t : ℝ) ≤ s * Y ^ 2 := by
    rw [sq, ← mul_assoc]
    exact hu.trans (mul_le_mul_of_nonneg_right hs' hy0.le)
  have hdiv : ((t ^ 2 / s : ℕ) : ℝ) ≤ s * Y ^ 4 := by
    apply le_of_mul_le_mul_right _ hs0
    calc
      _ ≤ (t : ℝ) ^ 2 := by exact_mod_cast Nat.div_mul_le_self (t ^ 2) s
      _ ≤ ((s : ℝ) * Y ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ht' 2
      _ = _ := by ring
  have hN4 : (N : ℝ) ≤ s * Y ^ 4 :=
    hs'.trans (mul_le_mul_of_nonneg_left (by
      simpa using pow_le_pow_right₀ hy (show 1 ≤ (4 : ℕ) by decide)) hs0.le)
  have hM' : (M : ℝ) ≤ b * (512 * Y ^ 4) := by
    have hu' : (M : ℝ) ≤ 16 * (N + ((t ^ 2 / s : ℕ) : ℝ)) := by exact_mod_cast hM
    have hb' : (s : ℝ) ≤ 16 * b := by exact_mod_cast hb
    linarith [mul_le_mul_of_nonneg_right hb' (show 0 ≤ Y ^ 4 by positivity)]
  have hmono : x ≤ log (log (M : ℝ)) :=
    Real.log_le_log hnlog (Real.log_le_log hn0 (by exact_mod_cast hNM))
  have hcost : 512 * Y ^ 4 < exp ((log (log (M : ℝ))) ^ 17) := by
    have hlog : log 512 + 4 * ((c : ℝ) * x ^ 16) < x ^ 17 := by
      have he := mul_lt_mul_of_pos_right hx (zero_lt_one.trans_le hx16)
      linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 512)]
    calc
      _ = exp (log 512 + 4 * ((c : ℝ) * x ^ 16)) := by
        unfold Y K
        rw [Real.exp_add, Real.exp_log (by norm_num), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        norm_num
      _ < _ := Real.exp_lt_exp.mpr (hlog.trans_le (pow_le_pow_left₀
        (zero_le_one.trans hx1) hmono 17))
  exact (div_lt_iff₀ (exp_pos _)).mpr (hM'.trans_lt (mul_lt_mul_of_pos_left hcost hb0))
