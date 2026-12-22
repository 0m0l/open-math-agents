import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1

-- Credit: @NathanNT
open Real Filter

-- Use K = (log n)^3. Once n is large, the size condition then gives
-- b ≥ n^(1/2), and the four spare powers of log n absorb D and 2^40.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R3_H2_R1_H1_R1.H2 := by
  intro M D hD
  have hD0 := zero_lt_one.trans_le hD
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  have large : ∀ᶠ x : ℝ in atTop, D * log x ^ 3 ≤ x ^ (1 / 2 : ℝ) ∧
      (M : ℝ) ≤ x ^ (1 / 2 : ℝ) ∧ D * 2 ^ 40 ≤ log x ^ 4 := by
    have h := (isLittleO_log_rpow_rpow_atTop (↑(3 : ℕ) : ℝ) half).const_mul_left D
    have h4 := (tendsto_pow_atTop (show (4 : ℕ) ≠ 0 by decide)).comp tendsto_log_atTop
    filter_upwards [h.eventuallyLE, eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop half).eventually (eventually_ge_atTop (M : ℝ)),
      h4.eventually (eventually_ge_atTop (D * 2 ^ 40))] with x he hx hm hu
    refine ⟨?_, hm, hu⟩
    have hlog := log_nonneg hx
    have hx0 := zero_le_one.trans hx
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ D * log x ^ 3 by positivity),
      abs_of_nonneg (Real.rpow_nonneg hx0 _)] using he
  obtain ⟨A,hA⟩ := eventually_atTop.1 large
  let L := max A 1
  let C := max 1 (log L ^ 3)
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro n e he hh
  have hn : n ≠ 0 := by intro h; simp [h] at hh
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hlog := log_nonneg hn1
  let K := log (n : ℝ) ^ 3
  have hK0 : 0 ≤ K := by unfold K; positivity
  have hK : C < K := by
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)
    rw [mul_comm _ C]
    exact hh.trans_le (mul_le_mul_of_nonneg_right he hK0)
  have hl : L < (n : ℝ) := by
    by_contra! h
    exact hK.not_ge ((pow_le_pow_left₀ hlog (Real.log_le_log hn0 h) 3).trans
      (le_max_right _ _))
  obtain ⟨hDK, hm, h4⟩ := hA (n : ℝ) ((le_max_left A 1).trans hl.le)
  refine ⟨K, hc.trans hK.le, ?_, ?_⟩
  · rw [mul_comm K]
    exact (le_mul_of_one_le_left (by positivity) hc).trans hh.le
  intro b hb
  have hs : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (b : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hn0 (1 / 2))
    rw [← Real.rpow_add hn0, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    exact hb.trans (mul_le_mul_of_nonneg_right hDK (by positivity))
  have hb' := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hs
  rw [Real.log_rpow hn0] at hb'
  refine ⟨by exact_mod_cast hm.trans hs, ?_⟩
  have ha : log (n : ℝ) ≤ 2 * log (b : ℝ) := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ 40 by positivity)
  calc
    _ = D * 2 ^ 40 * log (n : ℝ) ^ 36 := by unfold K; ring
    _ ≤ log (n : ℝ) ^ 4 * log (n : ℝ) ^ 36 :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = log (n : ℝ) ^ 40 := by ring
    _ ≤ (2 * log (b : ℝ)) ^ 40 := pow_le_pow_left₀ hlog ha 40
    _ = _ := mul_pow _ _ _
