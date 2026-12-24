import OMAStatements.S_mo_291283

open OMA.S_mo_291283
open MeasureTheory Metric ENNReal Set Filter Real

namespace OMA.P_mo_291283

noncomputable def g (a z : ℂ) : ℝ≥0∞ := (ENNReal.ofReal ‖z - a‖ / 3)⁻¹

noncomputable def k (a z : ℂ) : ℝ≥0∞ := (ENNReal.log (g a z)).toENNReal

lemma g_cont (a : ℂ) : Continuous (g a) := by
  unfold g
  exact ((ENNReal.continuous_div_const 3 (by norm_num)).comp (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous (fun z : ℂ => ‖z-a‖)))).inv

lemma k_cont (a : ℂ) : Continuous (k a) :=
  EReal.continuous_toENNReal.comp (ENNReal.continuous_log.comp (g_cont a))

lemma g_eq (a z : ℂ) (h : z ≠ a) : g a z = ENNReal.ofReal (3 / ‖z-a‖) := by
  rw [g, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<3),
    ← ENNReal.ofReal_inv_of_pos (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) (by norm_num))]
  congr 1
  field_simp

lemma k_eq (a z : ℂ) (h : z ≠ a) : k a z = ENNReal.ofReal (Real.log 3 - Real.log ‖z-a‖) := by
  rw [k, g_eq _ _ h, ENNReal.log_ofReal_of_pos (div_pos (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr h))), EReal.real_coe_toENNReal,
    Real.log_div (by norm_num) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

lemma k_self (a : ℂ) : k a a = ⊤ := by simp [k,g]

lemma k_mean (a c : ℂ) (R : ℝ) (ha : ‖a‖ < 1) (hR : 0 < R)
    (hc : closedBall c R ⊆ ball (0:ℂ) 1) :
    (∫⁻ θ in Ioc (0:ℝ) (2*π), k a (circleMap c R θ)) /
      ENNReal.ofReal (2*π) ≤ k a c := by
  by_cases hca : c = a
  · subst c; simp [k_self]
  have hpos : 0 < 2 * π := by positivity
  have hi : CircleIntegrable (fun z : ℂ => Real.log 3 - Real.log ‖z-a‖) c R :=
    (circleIntegrable_const _ _ _).sub (circleIntegrable_log_norm_sub_const R)
  have he : ∀ᵐ θ : ℝ ∂volume, circleMap c R θ ≠ a := by
    apply ae_iff.mpr
    convert ((countable_singleton a).preimage_circleMap c hR.ne').measure_zero volume using 1
    congr 1
    ext θ
    simp
  have he' := ae_restrict_of_ae (s := Ioc (0:ℝ) (2*π)) he
  have hnon : ∀ θ : ℝ, 0 ≤ Real.log 3 - Real.log ‖circleMap c R θ-a‖ := by
    intro θ
    have hb := hc (circleMap_mem_closedBall c hR.le θ)
    rw [mem_ball_zero_iff] at hb
    by_cases hz : circleMap c R θ = a
    · simp [hz, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
    have hn := norm_sub_le (circleMap c R θ) a
    exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (by linarith))
  have hint := hi.1
  rw [lintegral_congr_ae (he'.mono fun θ h => k_eq _ _ h),
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnon), k_eq _ _ hca,
    ← ENNReal.ofReal_div_of_pos hpos]
  apply ENNReal.ofReal_le_ofReal
  rw [← intervalIntegral.integral_of_le hpos.le, div_eq_inv_mul, ← smul_eq_mul]
  change circleAverage (fun z : ℂ => Real.log 3 - Real.log ‖z-a‖) c R ≤ _
  rw [circleAverage_fun_sub (circleIntegrable_const _ _ _) (circleIntegrable_log_norm_sub_const R),
    circleAverage_const, circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
  have hn : 0 < ‖c-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hca)
  simp only [Real.posLog_eq_log_max_one (by positivity : 0 ≤ R⁻¹ * ‖c-a‖)]
  rw [← Real.log_mul hR.ne' (by positivity : max 1 (R⁻¹ * ‖c-a‖) ≠ 0)]
  apply sub_le_sub_left
  apply Real.log_le_log hn
  calc ‖c-a‖ = R * (R⁻¹ * ‖c-a‖) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

noncomputable def a (n : ℕ) : ℂ := ((1 / ((n:ℝ)+2) : ℝ) : ℂ)

lemma a_norm (n : ℕ) : ‖a n‖ = 1 / ((n:ℝ)+2) := by
  unfold a
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma a_small (n : ℕ) : ‖a n‖ < 1 := by rw [a_norm]; exact (div_lt_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])

lemma a_ne (n : ℕ) : (0:ℂ) ≠ a n := by
  intro h
  have := a_norm n
  rw [← h, norm_zero] at this
  have hp : 0 < 1 / ((n:ℝ)+2) := by positivity
  linarith

lemma k_origin (n : ℕ) : 1 ≤ k (a n) 0 ∧ k (a n) 0 ≠ ⊤ := by
  rw [k_eq _ _ (a_ne n), zero_sub, norm_neg]
  refine ⟨?_, by simp⟩
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.log_le_log (by positivity : 0 < Real.exp 1) Real.exp_one_lt_three.le
  rw [Real.log_exp] at h
  have h' := Real.log_nonpos (norm_nonneg (a n)) (a_small n).le
  linarith

noncomputable def w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^(n+1) / k (a n) 0

lemma w_pos (n : ℕ) : 0 < w n := by
  unfold w
  exact ENNReal.div_pos (by simp) (k_origin n).2

lemma w_sum : ∑' n, w n ≤ 1 := by
  calc
    ∑' n, w n ≤ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^(n+1) := ENNReal.tsum_le_tsum fun n => by
      unfold w
      rw [ENNReal.div_le_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one (k_origin n).1)) (k_origin n).2]
      calc _ = (2⁻¹ : ℝ≥0∞)^(n+1) * 1 := by simp
        _ ≤ _ := by gcongr; exact (k_origin n).1
    _ = 1 := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by simp)]

lemma w_finite (n : ℕ) : w n ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp : (1:ℝ≥0∞) ≠ ⊤) ((ENNReal.le_tsum n).trans w_sum)

lemma wk_cont (n : ℕ) : Continuous (fun z => w n * k (a n) z) :=
  (ENNReal.continuous_const_mul (w_finite n)).comp (k_cont (a n))

lemma wg_cont (n : ℕ) : Continuous (fun z => w n * g (a n) z) :=
  (ENNReal.continuous_const_mul (w_finite n)).comp (g_cont (a n))

noncomputable def u (z : ℂ) : ℝ≥0∞ := ∑' n, w n * k (a n) z

lemma g_integral (b : ℂ) (hb : ‖b‖ < 1) :
    (∫⁻ z in ball (0:ℂ) 1, g b z) ≤ ∫⁻ z in ball (0:ℂ) 2, g 0 z := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  calc
    _ ≤ ∫⁻ z, (ball (0:ℂ) 2).indicator (g 0) (z-b) := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ ball (0:ℂ) 1
      · have hz' : z - b ∈ ball (0:ℂ) 2 := by
          rw [mem_ball_zero_iff] at hz ⊢
          linarith [norm_sub_le z b]
        simp [hz,hz',g]
      · simp [hz]
    _ = _ := lintegral_sub_right_eq_self _ b

lemma g_integral_finite : (∫⁻ z in ball (0:ℂ) 2, g 0 z) < ⊤ := by
  have hi : IntegrableOn (fun z : ℂ => 3 * ‖z‖ ^ (- (1:ℝ))) (ball 0 2) := by
    refine integrableOn_ball_of_norm_le_rpow (C := 3) (α := 1) ?_ ?_ ?_ ?_
    · simp [Complex.finrank_real_complex]
    · simp [Complex.finrank_real_complex]
    · exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (by positivity)]
    · exact (measurable_const.mul (measurable_norm.pow_const (-1:ℝ))).aestronglyMeasurable
  apply lt_of_eq_of_lt _ hi.lintegral_lt_top
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := ball (0:ℂ) 2) (volume.ae_ne (0:ℂ))] with z hz
  rw [g_eq _ _ hz, sub_zero, Real.rpow_neg_one, div_eq_mul_inv]

lemma exp_bound (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    ennExp (u z) ≤ ENNReal.ofReal (Real.exp 1) * (1 + ∑' n, w n * g (a n) z) := by
  let B := 1 + ∑' n, w n * g (a n) z
  have hB : 1 ≤ B := self_le_add_right _ _
  by_cases hf : B = ⊤
  · change _ ≤ _ * B
    rw [hf, ENNReal.mul_top (by positivity)]
    exact le_top
  have hp : 0 < B.toReal := ENNReal.toReal_pos (by positivity) hf
  have hl : 0 ≤ Real.log B.toReal := Real.log_nonneg (by simpa using ENNReal.toReal_mono hf hB)
  have hg (n : ℕ) : g (a n) z ≠ ⊤ := by
    intro h
    have := ENNReal.le_tsum (f := fun n => w n * g (a n) z) n
    rw [h, ENNReal.mul_top (w_pos n).ne'] at this
    exact hf (top_unique (this.trans (le_add_self)))
  have hg1 (n : ℕ) : 1 ≤ g (a n) z := by
    have hza : z ≠ a n := by intro h; apply hg n; simp [g,h]
    rw [g_eq _ _ hza, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [mem_ball_zero_iff] at hz
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hza))).2 (by linarith [norm_sub_le z (a n), a_small n])
  have hu : u z ≤ ENNReal.ofReal (Real.log B.toReal) + 1 := by
    unfold u
    calc
      _ ≤ ∑' n, (w n * ENNReal.ofReal (Real.log B.toReal) + w n * g (a n) z / B) := by
        apply ENNReal.tsum_le_tsum
        intro n
        have hgp : 0 < (g (a n) z).toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one (hg1 n))) (hg n)
        have hglog : k (a n) z = ENNReal.ofReal (Real.log (g (a n) z).toReal) := by
          rw [k, ENNReal.log_pos_real' hgp, EReal.real_coe_toENNReal]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hgp hp)
        rw [Real.log_div hgp.ne' hp.ne'] at hlog
        rw [mul_div_assoc, ← mul_add]
        gcongr
        have hd : g (a n) z / B = ENNReal.ofReal ((g (a n) z).toReal / B.toReal) := by
          rw [ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal (hg n), ENNReal.ofReal_toReal hf]
        rw [hglog, hd, ← ENNReal.ofReal_add hl (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = (∑' n, w n) * ENNReal.ofReal (Real.log B.toReal) + (∑' n, w n * g (a n) z) / B := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, div_eq_mul_inv]
        simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
      _ ≤ _ := add_le_add (by
        calc _ ≤ 1 * ENNReal.ofReal (Real.log B.toReal) := by gcongr; exact w_sum
          _ = _ := one_mul _) (by
        rw [ENNReal.div_le_iff (by positivity) hf, one_mul]
        exact le_add_self)
  have hu' : u z ≠ ⊤ := ne_top_of_le_ne_top (by simp) hu
  rw [ennExp, if_neg hu']
  change _ ≤ _ * B
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_log hp, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hh := ENNReal.toReal_mono (by simp : ENNReal.ofReal (Real.log B.toReal) + 1 ≠ ⊤) hu
  rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal hl, ENNReal.toReal_one, add_comm] at hh

end OMA.P_mo_291283

open OMA.P_mo_291283

theorem OMA.solution : type_of% @OMA.S_mo_291283.main := by
  refine ⟨u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply lt_of_lt_of_le _ (ENNReal.le_tsum (f := fun n => w n * k (a n) z) 0)
    apply ENNReal.mul_pos (w_pos 0).ne'
    by_cases h : z = a 0
    · simp [h,k_self]
    · rw [k_eq _ _ h]
      apply ne_of_gt
      apply ENNReal.ofReal_pos.mpr
      rw [mem_ball_zero_iff] at hz
      apply sub_pos.mpr
      apply Real.log_lt_log (norm_pos_iff.mpr (sub_ne_zero.mpr h))
      linarith [norm_sub_le z (a 0), a_small 0]
  · exact (lowerSemicontinuous_tsum fun n => (wk_cont n).lowerSemicontinuous).lowerSemicontinuousOn _
  · intro c R hR hc
    unfold u
    rw [lintegral_tsum (f := fun n θ => w n * k (a n) (circleMap c R θ)) (fun n => ((wk_cont n).comp (continuous_circleMap c R)).measurable.aemeasurable)]
    have hlin (n : ℕ) : (∫⁻ θ in Ioc (0:ℝ) (2*π), w n * k (a n) (circleMap c R θ)) =
        w n * ∫⁻ θ in Ioc (0:ℝ) (2*π), k (a n) (circleMap c R θ) :=
      lintegral_const_mul'' _ ((k_cont (a n)).comp (continuous_circleMap c R)).measurable.aemeasurable
    simp_rw [hlin, div_eq_mul_inv]
    rw [← ENNReal.tsum_mul_right]
    simp_rw [mul_assoc]
    apply ENNReal.tsum_le_tsum
    intro n
    gcongr
    simpa only [div_eq_mul_inv] using k_mean _ _ _ (a_small n) hR hc
  · unfold u
    calc
      _ = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^(n+1) := by
        apply tsum_congr
        intro n
        exact ENNReal.div_mul_cancel (ne_of_gt (lt_of_lt_of_le zero_lt_one (k_origin n).1)) (k_origin n).2
      _ = _ := by rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  · apply lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_iff' measurableSet_ball |>.2 (Eventually.of_forall fun z => exp_bound z)))
    have hm : AEMeasurable (fun z => 1 + ∑' n, w n * g (a n) z) (volume.restrict (ball (0:ℂ) 1)) :=
      (measurable_const.add (Measurable.tsum fun n => (wg_cont n).measurable)).aemeasurable
    rw [lintegral_const_mul'' _ hm,
      lintegral_add_left measurable_const, lintegral_const, one_mul,
      lintegral_tsum (f := fun n z => w n * g (a n) z) (fun n => (wg_cont n).measurable.aemeasurable)]
    apply ENNReal.mul_lt_top (by simp)
    refine ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩
    calc
      _ = ∑' n, w n * ∫⁻ z in ball (0:ℂ) 1, g (a n) z := by congr 1; ext n; rw [lintegral_const_mul'' _ (g_cont _).measurable.aemeasurable]
      _ ≤ ∑' n, w n * ∫⁻ z in ball (0:ℂ) 2, g 0 z :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left (g_integral _ (a_small n)) (by positivity)
      _ = _ := ENNReal.tsum_mul_right
      _ ≤ 1 * (∫⁻ z in ball (0:ℂ) 2, g 0 z) := by gcongr; exact w_sum
      _ < ⊤ := by simpa using g_integral_finite
  · intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt (1/r)
    refine ⟨a n, ?_, ?_⟩
    · rw [mem_ball_zero_iff, a_norm, div_lt_iff₀ (by positivity)]
      have h := (div_lt_iff₀ hr).1 hn
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · apply top_unique
      have h := ENNReal.le_tsum (f := fun j => w j * k (a j) (a n)) n
      rwa [k_self, ENNReal.mul_top (w_pos n).ne'] at h
