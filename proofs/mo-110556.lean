import OMAStatements.S_mo_110556

open MeasureTheory OMA.S_mo_110556

theorem OMA.solution : type_of% @OMA.S_mo_110556.main := by
  intro G ι _ _ _ _ _ _ _ m _ _ adj ha χ q hq pw
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuousOn
  let u := fun n : ℕ => 2 * |q| ^ (n + 1) / (1 - |q|) * C
  have hu : Summable u := by
    simpa only [u, pow_succ, div_eq_mul_inv] using
      ((((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_right |q|).mul_left 2).mul_right
        (1 - |q|)⁻¹).mul_right C
  have hb (n : ℕ) (x : G) : ‖logWeightTerm adj q n x‖ ≤ u n := by
    have hd : 1 - |q| ≤ 1 - q ^ (n + 1) := by
      apply sub_le_sub_left
      exact (le_abs_self _).trans (by
        rw [abs_pow]
        exact pow_le_of_le_one (abs_nonneg q) hq.le (Nat.succ_ne_zero n))
    have hp := sub_pos.mpr hq
    unfold logWeightTerm u
    rw [norm_mul, norm_div, norm_mul, norm_neg, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (hp.le.trans hd)]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hp hd)
      (hC _ (Set.mem_univ _)) (norm_nonneg _) (by positivity)
  refine ⟨fun x => Summable.of_norm_bounded hu (fun n => hb n x), ?_⟩
  let w := weight adj q
  have hw : Continuous w := by
    apply Continuous.rexp
    apply continuous_tsum _ hu hb
    intro n
    unfold logWeightTerm
    exact continuous_const.mul (ha.1.comp (continuous_id.pow _))
  have wp (x : G) : 0 < w x := Real.exp_pos _
  have wi (a x : G) : w (a * x * a⁻¹) = w x := by
    simp only [w, weight, logWeightTerm, conj_pow, ha.2]
  let s := fun x => Real.sqrt (w x)
  let μ := m.withDensity (fun x => ENNReal.ofReal (w x))
  have test (f : G → ℂ) (hf : IsClassTest f) : IsClassTest (scale s f) := by
    refine ⟨(Complex.continuous_ofReal.comp hw.sqrt).mul hf.1, ?_⟩
    intro a x
    simp only [scale, s, wi, hf.2]
  have move (f g : G → ℂ) : pair m (scale s f) g = pair m f (scale s g) := by
    unfold pair
    apply integral_congr_ae
    filter_upwards with x
    simp [scale, mul_assoc, mul_left_comm]
  have twice (f : G → ℂ) : scale s (scale s f) = scale w f := by
    funext x
    simp only [scale, s, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (wp x).le]
  have cancel (f : G → ℂ) : scale s (scale (fun x => (s x)⁻¹) f) = f := by
    funext x
    have h : s x ≠ 0 := (Real.sqrt_pos.2 (wp x)).ne'
    simp [scale, ← mul_assoc, h]
  have changePair (f g : G → ℂ) : pair μ f g = pair m (scale s f) (scale s g) := by
    rw [move, twice]
    unfold pair μ
    rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (wp x).le, Complex.real_smul, scale]
    ring
  dsimp only
  constructor
  · intro i j
    rw [changePair, cancel, cancel]
  intro f g hf hg
  have H := pw _ _ (test f hf) (test g hg)
  constructor
  · rw [changePair]
    convert H using 1
    funext i
    unfold kernelTerm
    rw [changePair, changePair, cancel]
  · rw [move, twice] at H
    convert H using 1
    funext i
    unfold kernelTerm
    rw [move f, move (χ i)]
