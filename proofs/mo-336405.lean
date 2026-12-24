import OMAStatements.S_mo_336405

open OMA.S_mo_336405

theorem OMA.solution : type_of% @OMA.S_mo_336405.main := by
  have hr0 (n) : 0 ≤ radius n := by cases n <;> simp [radius]
  have hm0 (n) : 0 ≤ mass n := by cases n <;> simp [mass, height, sq_nonneg]
  have hm : Summable mass := by
    refine (summable_nat_add_iff 1).1 (summable_geometric_two.of_nonneg_of_le (fun n => hm0 _) fun n => ?_)
    simp only [mass, height, radius, sq]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨⟨hm.of_nonneg_of_le (fun n => mul_nonneg (hm0 n) (sq_nonneg _)) fun n => ?_,
    1, by simp, by simpa using hm, fun n m => ?_⟩, ?_⟩
  · exact mul_le_of_le_one_right (hm0 n)
      (pow_le_one₀ (hr0 n) (by cases n; exacts [zero_le_one, pow_le_one₀ (by norm_num) (by norm_num)]))
  · have := Real.abs_le_sqrt (x := radius n - radius m) (y := |height n - height m|) (by
      unfold height
      have a := le_abs_self (radius n ^ 2 - radius m ^ 2)
      have b := neg_le_abs (radius n ^ 2 - radius m ^ 2)
      rcases le_total (radius n) (radius m) with h | h
      · nlinarith [mul_nonneg (hr0 n) (sub_nonneg.2 h)]
      · nlinarith [mul_nonneg (hr0 m) (sub_nonneg.2 h)])
    simp only [Pi.one_apply]
    linarith [Real.sqrt_nonneg |height n - height m|]
  rintro γ hγ ⟨-, g, hg0, hgs, hineq⟩
  obtain ⟨c, hc⟩ := hγ.hasFDerivAt.isBigO_sub.bound
  have hr : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * g (n + 1)) Filter.atTop (nhds 0) := by
    have h := (hgs.tendsto_atTop_zero.comp (Filter.tendsto_add_atTop_nat 1)).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp, mass, height, radius, ← mul_pow]
    exact Real.sqrt_sq (mul_nonneg (by positivity) (hg0 _))
  have h := ge_of_tendsto ((hs.add (hr.mul_const (g 0))).const_mul c) (b := 1) (by
    filter_upwards [(by simpa using hr.pow 2 : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ 2)
      Filter.atTop (nhds 0)).eventually hc] with n hn
    have h := hineq (n + 1) 0
    have hx : (0 : ℝ) < (1 / 2) ^ n := by positivity
    simp only [height, radius, dist_eq_norm, sub_zero, abs_of_pos hx, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.norm_of_nonneg (sq_nonneg _)] at h hn
    refine le_of_mul_le_mul_right ?_ hx
    linear_combination h + mul_le_mul_of_nonneg_right hn (add_nonneg (hg0 (n + 1)) (hg0 0)))
  norm_num at h
