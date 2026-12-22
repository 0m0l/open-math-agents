import OMAStatements.S_mo_167633

-- Problem: Estimates of a bilinear oscillatory integral
-- Upstream: formal-conjectures statements/mo-167633.lean:0 (declaration OMA.S_mo_167633.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory

private lemma sin_add_nat_mul_two_pi' (x : ℝ) (k : ℕ) :
    Real.sin (x + 2 * k * Real.pi) = Real.sin x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : x + 2 * (k + 1 : ℕ) * Real.pi = (x + 2 * k * Real.pi) + 2 * Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_two_pi, ih]

private lemma sin_ge_half_of_mem_Icc {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 5 * Real.pi / 6) :
    1 / 2 ≤ Real.sin θ := by
  rw [← Real.sin_pi_div_six]
  by_cases hle : θ ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hle⟩ h1
  · push Not at hle
    rw [← Real.sin_pi_sub θ]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith)

private lemma ennreal_half_mul_half {x : ENNReal} (hxtop : x ≠ ⊤) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  have hx_pos : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  have h_eq : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hxtop).symm
  have h1 : x ^ (1 / 2 : ℝ) = ENNReal.ofReal (x.toReal ^ (1 / 2 : ℝ)) := by
    conv_lhs => rw [h_eq]
    exact ENNReal.ofReal_rpow_of_nonneg hx_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [h1, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : x.toReal ^ (1 / 2 : ℝ) * x.toReal ^ (1 / 2 : ℝ) = x.toReal := by
    by_cases hz : x.toReal = 0
    · simp [hz]
    · have hpos : 0 < x.toReal := lt_of_le_of_ne hx_pos (Ne.symm hz)
      rw [← Real.rpow_add hpos]
      norm_num
  rw [h2, ← h_eq]

private noncomputable def testSet (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 1 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 / 2 ∧ 1 / 2 ≤ Real.sin (a * ‖y‖)}

private lemma testSet_measurableSet (a : ℝ) : MeasurableSet (testSet a) := by
  have h1 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | 1 / 4 ≤ ‖y‖} :=
    isClosed_le continuous_const continuous_norm
  have h2 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ ≤ 1 / 2} :=
    isClosed_le continuous_norm continuous_const
  have h3 : IsClosed {y : EuclideanSpace ℝ (Fin 3) | 1 / 2 ≤ Real.sin (a * ‖y‖)} :=
    isClosed_le continuous_const (Real.continuous_sin.comp (continuous_const.mul continuous_norm))
  exact (h1.inter (h2.inter h3)).measurableSet

private lemma testSet_subset_ball (a : ℝ) :
    testSet a ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  intro y hy
  rw [mem_ball_zero_iff]
  linarith [hy.2.1]

private lemma testSet_volume_lb (N : ℕ) (hN : 100 ≤ N) :
    ENNReal.ofReal ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal / 64) ≤
      volume (testSet (8 * Real.pi * N)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  obtain ⟨V1, hV1_def⟩ : ∃ V1 : ENNReal, V1 = volume (Metric.ball (0 : E) 1) := ⟨_, rfl⟩
  have hV1_lt_top : V1 < ⊤ := hV1_def ▸ measure_ball_lt_top
  obtain ⟨c_ball, hc_ball_def⟩ : ∃ c_ball : ℝ, c_ball = V1.toReal := ⟨V1.toReal, rfl⟩
  have hV1_eq_ofReal : V1 = ENNReal.ofReal c_ball := by
    rw [hc_ball_def, ENNReal.ofReal_toReal hV1_lt_top.ne]
  have hN_ge : (100 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 8 * Real.pi * N := ⟨_, rfl⟩
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  rw [← hV1_def, ← hc_ball_def, ← ha_def]
  let r1 : ℕ → ℝ := fun k => (2 * k * Real.pi + Real.pi / 6) / a
  let r2 : ℕ → ℝ := fun k => (2 * k * Real.pi + 5 * Real.pi / 6) / a
  let B : ℕ → Set E := fun k => Metric.ball (0 : E) (r2 k) \ Metric.ball (0 : E) (r1 k)
  have hB_sub : ∀ k ∈ Finset.Ico N (2 * N), B k ⊆ testSet a := by
    intro k hk y hy
    rw [Finset.mem_Ico] at hk
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hy
    have hk1 : (N : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk2 : (k : ℝ) + 1 ≤ 2 * N := by
      have : k + 1 ≤ 2 * N := hk.2
      exact_mod_cast this
    have hr1_ge : 1 / 4 ≤ r1 k := by
      dsimp [r1]
      rw [ha_def, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hr2_le : r2 k ≤ 1 / 2 := by
      dsimp [r2]
      rw [ha_def, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    refine ⟨le_trans hr1_ge hy.2, le_trans hy.1.le hr2_le, ?_⟩
    have h_mul1 : 2 * k * Real.pi + Real.pi / 6 ≤ a * ‖y‖ := by
      have := mul_le_mul_of_nonneg_left hy.2 ha_pos.le
      dsimp [r1] at this
      rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
    have h_mul2 : a * ‖y‖ ≤ 2 * k * Real.pi + 5 * Real.pi / 6 := by
      have := mul_le_mul_of_nonneg_left hy.1.le ha_pos.le
      dsimp [r2] at this
      rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
    have hθ_eq : a * ‖y‖ = (a * ‖y‖ - 2 * k * Real.pi) + 2 * k * Real.pi := by ring
    rw [hθ_eq, sin_add_nat_mul_two_pi']
    exact sin_ge_half_of_mem_Icc (by linarith) (by linarith)
  have hB_disj : (Finset.Ico N (2 * N) : Set ℕ).PairwiseDisjoint B := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    rw [Set.mem_sdiff, mem_ball_zero_iff, mem_ball_zero_iff, not_lt] at hy1 hy2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : (k1 : ℝ) + 1 ≤ k2 := by exact_mod_cast hlt
      have : r2 k1 < r1 k2 := by
        dsimp [r1, r2]
        apply div_lt_div_of_pos_right _ ha_pos
        nlinarith [Real.pi_pos]
      linarith [hy1.1, hy2.2]
    · have hle : (k2 : ℝ) + 1 ≤ k1 := by exact_mod_cast hlt
      have : r2 k2 < r1 k1 := by
        dsimp [r1, r2]
        apply div_lt_div_of_pos_right _ ha_pos
        nlinarith [Real.pi_pos]
      linarith [hy2.1, hy1.2]
  have hB_meas : ∀ k ∈ Finset.Ico N (2 * N), MeasurableSet (B k) :=
    fun _ _ => Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have h_union_sub : (⋃ k ∈ Finset.Ico N (2 * N), B k) ⊆ testSet a := by
    intro y hy
    simp only [Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨k, hk, hyk⟩
    exact hB_sub k hk hyk
  have h_sum_le : ∑ k ∈ Finset.Ico N (2 * N), volume (B k) ≤ volume (testSet a) := by
    rw [← measure_biUnion_finset hB_disj hB_meas]
    exact measure_mono h_union_sub
  have h_each_lb : ∀ k ∈ Finset.Ico N (2 * N),
      ENNReal.ofReal (1 / (64 * (N : ℝ))) * V1 ≤ volume (B k) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk1 : (N : ℝ) ≤ k := by exact_mod_cast hk.1
    have hr1_pos : 0 < r1 k := by dsimp [r1]; positivity
    have hr1_ge : 1 / 4 ≤ r1 k := by
      dsimp [r1]
      rw [ha_def, le_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hr1_lt_r2 : r1 k < r2 k := by
      dsimp [r1, r2]
      apply div_lt_div_of_pos_right _ ha_pos
      linarith [Real.pi_pos]
    have hr2_pos : 0 < r2 k := lt_trans hr1_pos hr1_lt_r2
    have hdiff : volume (B k) = volume (Metric.ball (0 : E) (r2 k)) - volume (Metric.ball (0 : E) (r1 k)) :=
      measure_sdiff (Metric.ball_subset_ball hr1_lt_r2.le)
        Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne
    have hvol1 : volume (Metric.ball (0 : E) (r1 k)) = ENNReal.ofReal (r1 k ^ 3) * V1 := by
      have := Measure.addHaar_ball volume (0 : E) hr1_pos.le
      rwa [finrank_euclideanSpace_fin, ← hV1_def] at this
    have hvol2 : volume (Metric.ball (0 : E) (r2 k)) = ENNReal.ofReal (r2 k ^ 3) * V1 := by
      have := Measure.addHaar_ball volume (0 : E) hr2_pos.le
      rwa [finrank_euclideanSpace_fin, ← hV1_def] at this
    rw [hdiff, hvol1, hvol2, ← ENNReal.sub_mul (fun _ _ => hV1_lt_top.ne)]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_sub _ (pow_nonneg hr1_pos.le 3)]
    apply ENNReal.ofReal_le_ofReal
    have h_sub_r : r2 k - r1 k = 2 * Real.pi / (3 * a) := by dsimp [r1, r2]; ring
    have h_factor : r2 k ^ 3 - r1 k ^ 3 = (r2 k - r1 k) * (r2 k ^ 2 + r2 k * r1 k + r1 k ^ 2) := by ring
    have h_quad : 3 * (1 / 4 : ℝ) ^ 2 ≤ r2 k ^ 2 + r2 k * r1 k + r1 k ^ 2 := by
      nlinarith [hr1_ge, hr1_lt_r2]
    have h_prod : 1 / (64 * (N : ℝ)) ≤ (2 * Real.pi / (3 * a)) * (3 * (1 / 4 : ℝ) ^ 2) := by
      have : (2 * Real.pi / (3 * a)) * (3 * (1 / 4 : ℝ) ^ 2) = 1 / (64 * (N : ℝ)) := by
        rw [ha_def]
        field_simp [Real.pi_pos.ne', hN_pos.ne']
        ring
      linarith
    calc
      1 / (64 * (N : ℝ)) ≤ (2 * Real.pi / (3 * a)) * (3 * (1 / 4 : ℝ) ^ 2) := h_prod
      _ ≤ (r2 k - r1 k) * (r2 k ^ 2 + r2 k * r1 k + r1 k ^ 2) := by
        rw [h_sub_r]
        exact mul_le_mul_of_nonneg_left h_quad (by positivity)
      _ = r2 k ^ 3 - r1 k ^ 3 := h_factor.symm
  have h_card : (Finset.Ico N (2 * N)).card = N := by rw [Nat.card_Ico]; omega
  have h_sum_lb : (N : ENNReal) * (ENNReal.ofReal (1 / (64 * (N : ℝ))) * V1) ≤ volume (testSet a) := by
    calc
      (N : ENNReal) * (ENNReal.ofReal (1 / (64 * (N : ℝ))) * V1)
          = ∑ _k ∈ Finset.Ico N (2 * N), (ENNReal.ofReal (1 / (64 * (N : ℝ))) * V1) := by
            rw [Finset.sum_const, h_card, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico N (2 * N), volume (B k) := Finset.sum_le_sum h_each_lb
      _ ≤ volume (testSet a) := h_sum_le
  have h_eq_lhs : (N : ENNReal) * (ENNReal.ofReal (1 / (64 * (N : ℝ))) * V1) = ENNReal.ofReal (c_ball / 64) := by
    rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hN_pos.le]
    have h_mul : (N : ℝ) * (1 / (64 * (N : ℝ))) = 1 / 64 := by field_simp [hN_pos.ne']
    rw [h_mul, hV1_eq_ofReal, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 64)]
    congr 1
    ring
  exact h_eq_lhs ▸ h_sum_lb

private lemma T_sq_lb_on_ball
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (hφ_one : ∀ x, ‖x‖ < 1 → φ x = 1)
    (N : ℕ) (hN : 100 ≤ N) :
    let a : ℝ := 8 * Real.pi * N
    let c1 : ℝ := (7 / 16 : ℝ) * ((volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal / 64)
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (1 / (16 * a)),
      c1 ^ 2 ≤ ‖OMA.S_mo_167633.T φ a ((testSet a).indicator (fun _ => (1 : ℂ))) x *
        OMA.S_mo_167633.T φ a ((testSet a).indicator (fun _ => (1 : ℂ))) x‖ := by
  intro a c1 x hx
  rw [mem_ball_zero_iff] at hx
  let E := EuclideanSpace ℝ (Fin 3)
  let S := testSet a
  let f : E → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hS_meas : MeasurableSet S := testSet_measurableSet a
  have hS_lt_top : volume S < ⊤ := lt_of_le_of_lt (measure_mono (testSet_subset_ball a)) measure_ball_lt_top
  have ha_ge : 1 ≤ a := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hN_ge : (100 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [a]
    nlinarith
  have ha_pos : 0 < a := by linarith
  have hS_toReal_lb : (volume (Metric.ball (0 : E) 1)).toReal / 64 ≤ (volume S).toReal := by
    have hvol := testSet_volume_lb N hN
    have := ENNReal.toReal_mono hS_lt_top.ne hvol
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hc1_pos : 0 ≤ c1 := by positivity
  let g_x : E → ℝ := S.indicator (fun y => Real.sin (a * ‖x - y‖) / ‖x - y‖)
  have hg_eq : ∀ y, ((Real.sin (a * ‖x - y‖) / ‖x - y‖ : ℝ) : ℂ) * φ (x - y) * f y = (g_x y : ℂ) := by
    intro y
    by_cases hy : y ∈ S
    · have hy_norm_le : ‖y‖ ≤ 1 / 2 := hy.2.1
      have hx_le : ‖x‖ < 1 / 16 := by
        have : 1 / (16 * a) ≤ 1 / 16 := one_div_le_one_div_of_le (by positivity) (by linarith)
        exact lt_of_lt_of_le hx this
      have hxy_lt : ‖x - y‖ < 1 := by
        calc
          ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < 1 / 16 + 1 / 2 := by linarith
          _ < 1 := by norm_num
      simp only [g_x, f, Set.indicator_of_mem hy, hφ_one (x - y) hxy_lt, mul_one]
    · simp [g_x, f, hy]
  have hg_lb : ∀ y ∈ S, (7 / 16 : ℝ) ≤ g_x y := by
    intro y hy
    simp only [g_x, Set.indicator_of_mem hy]
    have hy_ge : 1 / 4 ≤ ‖y‖ := hy.1
    have hy_le : ‖y‖ ≤ 1 / 2 := hy.2.1
    have hy_sin : 1 / 2 ≤ Real.sin (a * ‖y‖) := hy.2.2
    have hx_le : ‖x‖ < 1 / 16 := by
      have : 1 / (16 * a) ≤ 1 / 16 := one_div_le_one_div_of_le (by positivity) (by linarith)
      exact lt_of_lt_of_le hx this
    have hxy_lt : ‖x - y‖ ≤ 1 := by
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ 1 / 16 + 1 / 2 := by linarith
        _ ≤ 1 := by norm_num
    have hxy_pos : 0 < ‖x - y‖ := by
      have h_rev : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
      linarith
    have h_diff_norm : |‖x - y‖ - ‖y‖| ≤ ‖x‖ := by
      rw [norm_sub_rev]
      have h1 : ‖y - x‖ - ‖y‖ ≤ ‖x‖ := by have := norm_sub_le y x; linarith
      have h2 : ‖y‖ - ‖y - x‖ ≤ ‖x‖ := by have := norm_sub_norm_le y x; linarith
      exact abs_le.mpr ⟨by linarith, h1⟩
    have h_arg_diff : |a * ‖x - y‖ - a * ‖y‖| ≤ 1 / 16 := by
      have : a * ‖x - y‖ - a * ‖y‖ = a * (‖x - y‖ - ‖y‖) := by ring
      rw [this, abs_mul, abs_of_pos ha_pos]
      calc
        a * |‖x - y‖ - ‖y‖| ≤ a * ‖x‖ := mul_le_mul_of_nonneg_left h_diff_norm ha_pos.le
        _ ≤ a * (1 / (16 * a)) := mul_le_mul_of_nonneg_left hx.le ha_pos.le
        _ = 1 / 16 := by field_simp [ha_pos.ne']
    have h_sin_diff : |Real.sin (a * ‖x - y‖) - Real.sin (a * ‖y‖)| ≤ 1 / 16 := by
      have h_lip := Real.lipschitzWith_sin.dist_le_mul (a * ‖x - y‖) (a * ‖y‖)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h_lip
      exact le_trans h_lip h_arg_diff
    have h_sin_lb : 7 / 16 ≤ Real.sin (a * ‖x - y‖) := by
      have := (abs_le.mp h_sin_diff).1
      linarith
    rw [le_div_iff₀ hxy_pos]
    nlinarith
  have hg_int : Integrable g_x volume := by
    have hg_meas : AEStronglyMeasurable g_x volume := by
      have h_num : Measurable (fun y : E => Real.sin (a * ‖x - y‖)) :=
        (Real.continuous_sin.comp (continuous_const.mul (continuous_const.sub continuous_id').norm)).measurable
      have h_den : Measurable (fun y : E => ‖x - y‖) :=
        (continuous_const.sub continuous_id').norm.measurable
      exact ((h_num.div h_den).indicator hS_meas).stronglyMeasurable.aestronglyMeasurable
    have hg_bound : ∀ y, ‖g_x y‖ ≤ 16 / 3 := by
      intro y
      by_cases hy : y ∈ S
      · simp only [g_x, Set.indicator_of_mem hy, Real.norm_eq_abs, abs_div]
        have hxy_ge : 3 / 16 ≤ ‖x - y‖ := by
          have hx_le : ‖x‖ < 1 / 16 := lt_of_lt_of_le hx (one_div_le_one_div_of_le (by positivity) (by linarith))
          have h_rev : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le y x
          linarith [hy.1]
        rw [abs_of_nonneg (norm_nonneg (x - y)), div_le_iff₀ (by linarith)]
        have hsin : |Real.sin (a * ‖x - y‖)| ≤ 1 := Real.abs_sin_le_one (a * ‖x - y‖)
        nlinarith
      · simp [g_x, hy]
        norm_num
    have h_maj : Integrable (S.indicator (fun _ => (16 / 3 : ℝ))) volume :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 hS_meas (16 / 3 : ℝ) (Or.inr hS_lt_top.ne))
    refine Integrable.mono' h_maj hg_meas ?_
    filter_upwards with y
    by_cases hy : y ∈ S
    · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs]
      exact hg_bound y
    · simp [g_x, hy]
  have hT_eq : OMA.S_mo_167633.T φ a f x = ((∫ y, g_x y : ℝ) : ℂ) := by
    dsimp [OMA.S_mo_167633.T]
    simp_rw [hg_eq]
    simpa using Complex.ofRealCLM.integral_comp_comm hg_int
  have h_const_int : Integrable (S.indicator (fun _ => (7 / 16 : ℝ))) volume :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hS_meas (7 / 16 : ℝ) (Or.inr hS_lt_top.ne))
  have h_int_lb : c1 ≤ ∫ y, g_x y := by
    have h_le_fn : S.indicator (fun _ => (7 / 16 : ℝ)) ≤ g_x := by
      intro y
      by_cases hy : y ∈ S
      · simp only [Set.indicator_of_mem hy]
        exact hg_lb y hy
      · simp [g_x, hy]
    have h_mono := integral_mono h_const_int hg_int h_le_fn
    have h_ind_val : ∫ y, S.indicator (fun _ => (7 / 16 : ℝ)) y = (volume S).toReal * (7 / 16 : ℝ) := by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [h_ind_val] at h_mono
    have h_c1_le : c1 ≤ (volume S).toReal * (7 / 16 : ℝ) := by
      dsimp [c1]
      nlinarith [hS_toReal_lb]
    exact le_trans h_c1_le h_mono
  have hT_norm_lb : c1 ≤ ‖OMA.S_mo_167633.T φ a f x‖ := by
    rw [hT_eq, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans h_int_lb (le_abs_self _)
  rw [norm_mul, sq]
  exact mul_self_le_mul_self hc1_pos hT_norm_lb

theorem OMA.solution : type_of% @OMA.S_mo_167633.main := by
  intro h
  let E := EuclideanSpace ℝ (Fin 3)
  let bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : E → ℂ := fun x => (bump x : ℂ)
  have hφ_diff : ∀ n : ℕ, ContDiff ℝ n φ := by
    intro n
    exact (Complex.ofRealCLM.contDiff.of_le le_top).comp bump.contDiff
  have hφ_supp : HasCompactSupport φ := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ_one : ∀ x : E, ‖x‖ < 1 → φ x = 1 := by
    intro x hx
    simp only [φ]
    rw [bump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx.le)]
    norm_num
  rcases h φ hφ_diff hφ_supp hφ_one with ⟨C, hC_pos, hC⟩
  obtain ⟨V1, hV1_def⟩ : ∃ V1 : ENNReal, V1 = volume (Metric.ball (0 : E) 1) := ⟨_, rfl⟩
  have hV1_pos : 0 < V1 := hV1_def ▸ Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩
  have hV1_lt_top : V1 < ⊤ := hV1_def ▸ measure_ball_lt_top
  obtain ⟨c_ball, hc_ball_def⟩ : ∃ c_ball : ℝ, c_ball = V1.toReal := ⟨V1.toReal, rfl⟩
  have hc_ball_pos : 0 < c_ball := hc_ball_def ▸ ENNReal.toReal_pos hV1_pos.ne' hV1_lt_top.ne
  have hV1_eq_ofReal : V1 = ENNReal.ofReal c_ball := by
    rw [hc_ball_def, ENNReal.ofReal_toReal hV1_lt_top.ne]
  obtain ⟨c1, hc1_def⟩ : ∃ c1 : ℝ, c1 = (7 / 16 : ℝ) * (c_ball / 64) := ⟨_, rfl⟩
  have hc1_pos : 0 < c1 := by rw [hc1_def]; positivity
  obtain ⟨K_lhs, hK_lhs_def⟩ : ∃ K_lhs : ℝ, K_lhs = c1 ^ 2 * (1 / 16 : ℝ) ^ (3 / 2 : ℝ) * c_ball ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hK_lhs_pos : 0 < K_lhs := by rw [hK_lhs_def]; positivity
  obtain ⟨K_rhs, hK_rhs_def⟩ : ∃ K_rhs : ℝ, K_rhs = C * c_ball := ⟨_, rfl⟩
  have hK_rhs_pos : 0 < K_rhs := by rw [hK_rhs_def]; positivity
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = Nat.ceil ((K_rhs / K_lhs) ^ 2) + 100 := ⟨_, rfl⟩
  have hN_ge100 : 100 ≤ N := by rw [hN_def]; exact Nat.le_add_left 100 _
  have hN_pos : (0 : ℝ) < N := by
    have : (100 : ℝ) ≤ N := by exact_mod_cast hN_ge100
    linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = 8 * Real.pi * N := ⟨_, rfl⟩
  have ha_ge : 1 ≤ a := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hN_ge : (100 : ℝ) ≤ N := by exact_mod_cast hN_ge100
    rw [ha_def]
    nlinarith
  have ha_pos : 0 < a := by linarith
  let S := testSet a
  have hS_meas : MeasurableSet S := testSet_measurableSet a
  have hS_sub : S ⊆ Metric.ball (0 : E) 1 := testSet_subset_ball a
  let f : E → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hf_mem : MemLp f 2 volume := by
    have hS_lt_top : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS_sub) measure_ball_lt_top
    exact memLp_indicator_const 2 hS_meas (1 : ℂ) (Or.inr hS_lt_top.ne)
  have hf_norm_le : eLpNorm f 2 volume ≤ V1 ^ (1 / 2 : ℝ) := by
    have h_ind_le : ∀ y, ‖f y‖ ≤ ‖(Metric.ball (0 : E) 1).indicator (fun _ => (1 : ℂ)) y‖ := by
      intro y
      by_cases hyS : y ∈ S
      · have hyB : y ∈ Metric.ball (0 : E) 1 := hS_sub hyS
        simp [f, hyS, hyB]
      · simp [f, hyS]
    calc
      eLpNorm f 2 volume ≤ eLpNorm ((Metric.ball (0 : E) 1).indicator (fun _ => (1 : ℂ))) 2 volume :=
        eLpNorm_mono h_ind_le
      _ = ‖(1 : ℂ)‖ₑ * V1 ^ (1 / (2 : ENNReal).toReal) := by
        rw [eLpNorm_indicator_const Metric.isOpen_ball.measurableSet (by norm_num) (by norm_num), ← hV1_def]
      _ = V1 ^ (1 / 2 : ℝ) := by simp
  let B_small : Set E := Metric.ball (0 : E) (1 / (16 * a))
  have hB_small_lb : ∀ x ∈ B_small, c1 ^ 2 ≤ ‖OMA.S_mo_167633.T φ a f x * OMA.S_mo_167633.T φ a f x‖ := by
    have h_raw := T_sq_lb_on_ball φ hφ_one N hN_ge100
    have hc1_eq : (7 / 16 : ℝ) * ((volume (Metric.ball (0 : E) 1)).toReal / 64) = c1 := by
      rw [← hV1_def, ← hc_ball_def, ← hc1_def]
    simpa only [← ha_def, hc1_eq] using h_raw
  have h_main_ineq := hC a a ha_ge le_rfl f f hf_mem hf_mem
  have h_lhs_lb : ENNReal.ofReal (c1 ^ 2) * (volume B_small) ^ (1 / 2 : ℝ) ≤
      eLpNorm (fun x => OMA.S_mo_167633.T φ a f x * OMA.S_mo_167633.T φ a f x) 2 volume := by
    have h_mono : ∀ x, ‖B_small.indicator (fun _ => (c1 ^ 2 : ℝ)) x‖ ≤
        ‖OMA.S_mo_167633.T φ a f x * OMA.S_mo_167633.T φ a f x‖ := by
      intro x
      by_cases hx : x ∈ B_small
      · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (pow_pos hc1_pos 2)]
        exact hB_small_lb x hx
      · simp [hx]
        positivity
    calc
      ENNReal.ofReal (c1 ^ 2) * (volume B_small) ^ (1 / 2 : ℝ)
          = ‖(c1 ^ 2 : ℝ)‖ₑ * (volume B_small) ^ (1 / (2 : ENNReal).toReal) := by
            have h2 : (2 : ENNReal).toReal = 2 := by norm_num
            rw [Real.enorm_eq_ofReal_abs, abs_of_pos (pow_pos hc1_pos 2), h2]
      _ = eLpNorm (B_small.indicator (fun _ => (c1 ^ 2 : ℝ))) 2 volume :=
        (eLpNorm_indicator_const Metric.isOpen_ball.measurableSet (by norm_num) (by norm_num)).symm
      _ ≤ eLpNorm (fun x => OMA.S_mo_167633.T φ a f x * OMA.S_mo_167633.T φ a f x) 2 volume :=
        eLpNorm_mono h_mono
  have h_vol_B_small : volume B_small = ENNReal.ofReal ((1 / (16 * a)) ^ 3) * V1 := by
    have := Measure.addHaar_ball volume (0 : E) (by positivity : (0 : ℝ) ≤ 1 / (16 * a))
    rwa [finrank_euclideanSpace_fin, ← hV1_def] at this
  have h_lhs_ofReal : ENNReal.ofReal (K_lhs * a ^ (-3 / 2 : ℝ)) ≤
      ENNReal.ofReal (c1 ^ 2) * (volume B_small) ^ (1 / 2 : ℝ) := by
    have h0a : 0 ≤ 1 / (16 * a) := by positivity
    have h0b : 0 ≤ (1 / (16 * a)) ^ 3 := by positivity
    have h0c : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h_r1 : ENNReal.ofReal ((1 / (16 * a)) ^ 3) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (((1 / (16 * a)) ^ 3) ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg h0b h0c
    have h_r2 : ENNReal.ofReal c_ball ^ (1 / 2 : ℝ) = ENNReal.ofReal (c_ball ^ (1 / 2 : ℝ)) :=
      ENNReal.ofReal_rpow_of_nonneg hc_ball_pos.le h0c
    rw [h_vol_B_small, ENNReal.mul_rpow_of_nonneg _ _ h0c]
    rw [h_r1, hV1_eq_ofReal, h_r2]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h_pow_eq : ((1 / (16 * a)) ^ (3 : ℕ)) ^ (1 / 2 : ℝ) = (1 / 16 : ℝ) ^ (3 / 2 : ℝ) * a ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (1 / (16 * a)) 3, ← Real.rpow_mul h0a]
      have h32 : ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 := by norm_num
      have hneg : -(3 / 2 : ℝ) = -3 / 2 := by norm_num
      have hsplit : (1 / (16 * a) : ℝ) = (1 / 16 : ℝ) * a⁻¹ := by ring
      rw [h32, hsplit, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ha_pos.le,
        ← Real.rpow_neg ha_pos.le, hneg]
    rw [h_pow_eq, hK_lhs_def]
    exact le_of_eq (by ring)
  have h_rhs_ub : ENNReal.ofReal (C / (a ^ (1 / 2 : ℝ) * a ^ (3 / 2 : ℝ))) * eLpNorm f 2 volume * eLpNorm f 2 volume ≤
      ENNReal.ofReal (K_rhs / a ^ 2) := by
    have h_rpow_sum : a ^ (1 / 2 : ℝ) * a ^ (3 / 2 : ℝ) = a ^ 2 := by
      rw [← Real.rpow_add ha_pos]
      norm_num
    rw [h_rpow_sum]
    have h_f_sq : eLpNorm f 2 volume * eLpNorm f 2 volume ≤ ENNReal.ofReal c_ball := by
      have h_half_sq : V1 ^ (1 / 2 : ℝ) * V1 ^ (1 / 2 : ℝ) = ENNReal.ofReal c_ball := by
        rw [ennreal_half_mul_half hV1_lt_top.ne, hV1_eq_ofReal]
      exact le_trans (mul_le_mul' hf_norm_le hf_norm_le) h_half_sq.le
    calc
      ENNReal.ofReal (C / a ^ 2) * eLpNorm f 2 volume * eLpNorm f 2 volume
          = ENNReal.ofReal (C / a ^ 2) * (eLpNorm f 2 volume * eLpNorm f 2 volume) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal (C / a ^ 2) * ENNReal.ofReal c_ball := mul_le_mul' le_rfl h_f_sq
      _ = ENNReal.ofReal (K_rhs / a ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hK_rhs_def]
        ring
  have h_combined : ENNReal.ofReal (K_lhs * a ^ (-3 / 2 : ℝ)) ≤ ENNReal.ofReal (K_rhs / a ^ 2) :=
    le_trans h_lhs_ofReal (le_trans h_lhs_lb (le_trans h_main_ineq h_rhs_ub))
  have h_real : K_lhs * a ^ (-3 / 2 : ℝ) ≤ K_rhs / a ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_combined
  have h_mul_a2 : K_lhs * a ^ (1 / 2 : ℝ) ≤ K_rhs := by
    have := mul_le_mul_of_nonneg_right h_real (by positivity : (0 : ℝ) ≤ a ^ 2)
    have h_a_pow : a ^ (-3 / 2 : ℝ) * a ^ 2 = a ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha_pos]
      norm_num
    have h_eq1 : K_lhs * a ^ (-3 / 2 : ℝ) * a ^ 2 = K_lhs * a ^ (1 / 2 : ℝ) := by
      rw [mul_assoc, h_a_pow]
    have h_eq2 : K_rhs / a ^ 2 * a ^ 2 = K_rhs := div_mul_cancel₀ _ (by positivity)
    rwa [h_eq1, h_eq2] at this
  have h_contra : K_rhs < K_lhs * a ^ (1 / 2 : ℝ) := by
    have h_N_lt : (K_rhs / K_lhs) ^ 2 < (N : ℝ) := by
      have h1 : (K_rhs / K_lhs) ^ 2 ≤ Nat.ceil ((K_rhs / K_lhs) ^ 2) := Nat.le_ceil _
      have h2 : (Nat.ceil ((K_rhs / K_lhs) ^ 2) : ℝ) < N := by
        have : Nat.ceil ((K_rhs / K_lhs) ^ 2) < N := by rw [hN_def]; omega
        exact_mod_cast this
      linarith
    have h_sqrt_lt : K_rhs / K_lhs < (N : ℝ) ^ (1 / 2 : ℝ) := by
      by_cases hKr : K_rhs ≤ 0
      · have : (0 : ℝ) < (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hN_pos _
        have : K_rhs / K_lhs ≤ 0 := div_nonpos_of_nonpos_of_nonneg hKr hK_lhs_pos.le
        linarith
      · push Not at hKr
        have h_sq_eq : (K_rhs / K_lhs) = ((K_rhs / K_lhs) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast (K_rhs / K_lhs) 2, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h_sq_eq]
        exact Real.rpow_lt_rpow (by positivity) h_N_lt (by norm_num)
    have h_N_le_a : (N : ℝ) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow hN_pos.le _ (by norm_num)
      rw [ha_def]
      nlinarith [Real.pi_gt_three]
    have h_div_lt : K_rhs / K_lhs < a ^ (1 / 2 : ℝ) := lt_of_lt_of_le h_sqrt_lt h_N_le_a
    have h_mul := (div_lt_iff₀ hK_lhs_pos).mp h_div_lt
    rwa [mul_comm] at h_mul
  linarith
