import OMAStatements.S_oeis_a282089

open Filter Real OMA.S_oeis_a282089 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a282089.main := by
  let ang (n : ℕ) := π / (2 : ℝ) ^ (n + 3)
  have apos (n : ℕ) : 0 < ang n := by dsimp [ang]; positivity
  have asucc (n : ℕ) : ang (n + 1) = ang n / 2 := by dsimp [ang]; rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]; ring
  have ale (n : ℕ) : ang n ≤ π / 8 := by
    induction n with | zero => norm_num [ang] | succ n ih => rw [asucc]; linarith [apos n]
  have arad (n : ℕ) : a n = sqrtTwoAddSeries 0 (n + 1) := by
    induction n with | zero => simp [a, sqrtTwoAddSeries] | succ n ih => rw [a, sqrtTwoAddSeries, ih]
  have btan (n : ℕ) : b n = tan (ang n) := by
    rw [b, arad, arad, tan_eq_sin_div_cos]
    have hs := sin_pi_over_two_pow_succ (n + 1); have hc := cos_pi_over_two_pow (n + 2)
    change sin (ang n) = _ at hs; change cos (ang n) = _ at hc; rw [hs, hc]; ring
  have np {x : ℝ} (hl : -(π / 2) < x) (hr : x < π / 2) (k : ℤ) : x ≠ (2 * k + 1) * π / 2 := fun he =>
    (cos_pos_of_mem_Ioo ⟨hl, hr⟩).ne' (cos_eq_zero_iff.2 ⟨k, he⟩)
  have ctan (n : ℕ) : c n = tan (π / 4 - ang n) := by
    induction n with
    | zero => rw [c, btan]; congr 1; simp [ang]; ring
    | succ n ih =>
      rw [c, ih, btan]
      have := apos n; have := ale n; have := apos (n + 1); have := ale (n + 1)
      rw [← tan_add' ⟨np (by linarith [pi_pos]) (by linarith [pi_pos]), np (by linarith [pi_pos]) (by linarith [pi_pos])⟩, asucc]
      congr 1; ring
  have slim : Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + 2) * (1 - c n)) atTop (𝓝 π) := by
    have ha : Tendsto ang atTop (𝓝 0) := by
      convert (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (π / 8) using 1
      · ext n; dsimp [ang]; rw [pow_add, div_pow]; norm_num; ring
      · simp
    have hn : Tendsto (fun n => -ang n) atTop (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using ha.neg, Eventually.of_forall fun n => neg_lt_zero.2 (apos n)⟩
    have hd : HasDerivAt tan 2 (π / 4) := by
      have hp : cos (π / 4) ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩).ne'
      convert hasDerivAt_tan hp using 1
      rw [cos_pi_div_four]; norm_num [div_pow]
    convert (hd.tendsto_slope_zero_left.comp hn).const_mul (π / 2) using 1
    · ext n; simp only [Function.comp_apply, smul_eq_mul, tan_pi_div_four, ← sub_eq_add_neg, ← ctan]
      dsimp [ang]; field_simp [Real.pi_ne_zero]; ring
    · ring_nf
  refine ⟨slim, ?_⟩
  have hb := slim.norm.eventually_lt_const (show ‖π‖ < π + 1 by rw [Real.norm_eq_abs, abs_of_pos pi_pos]; linarith)
  refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left ((π + 1) / 4)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hb] with n hn
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hn
  rw [div_pow, one_pow, pow_add] at *; norm_num at *
  exact (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2 (by nlinarith)
