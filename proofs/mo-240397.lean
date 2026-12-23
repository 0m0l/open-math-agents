import OMAStatements.S_mo_240397
import Mathlib

open MeasureTheory ProbabilityTheory Set OMA.S_mo_240397 in
theorem OMA.solution : type_of% @OMA.S_mo_240397.main := by
  have hl : LipschitzWith 1 clip := by
    unfold clip; simpa using (LipschitzWith.const (1 : ℝ)).min ((LipschitzWith.const (-1)).max LipschitzWith.id)
  have hm : ∫ x, clip x ∂standard = 0 := by
    have h := integral_map (μ := standard) (f := clip) measurable_neg.aemeasurable hl.continuous.aestronglyMeasurable
    rw [gaussianReal_map_neg, neg_zero] at h
    simp only [show ∀ x, clip (-x) = -clip x from fun x => by simp [clip, max_def, min_def]; split_ifs <;> linarith, integral_neg] at h
    linarith
  have hu : ∀ r, 0 < r → ∀ f : ℝ → ℝ, (∀ g, f g = |g|) ∨ (∀ g, f g = g) → ∀ g, sSup ((fun y => f (g * y)) '' Icc (-r) r) = r * |g| := by
    intro r hr f hf g
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · rcases le_total 0 g with h | h
      · exact ⟨r, ⟨by linarith, le_rfl⟩, by rcases hf with hf | hf <;> simp [hf, abs_mul, abs_of_nonneg h, abs_of_pos hr, mul_comm]⟩
      · exact ⟨-r, ⟨le_rfl, by linarith⟩, by rcases hf with hf | hf <;> simp [hf, abs_mul, abs_of_nonpos h, abs_of_pos hr] <;> ring⟩
    · rintro _ ⟨y, hy, rfl⟩
      have : |g * y| ≤ r * |g| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.2 hy) (abs_nonneg g)
      rcases hf with hf | hf <;> simp only [hf] <;> linarith [le_abs_self (g * y)]
  refine ⟨⟨hl, fun x => abs_le.2 ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩, by simp [width, integral_id_gaussianReal], fun δ hδ hδ1 => ?_⟩,
    ⟨measurable_const.indicator (countable_range _).measurableSet, fun x => by unfold rationalIndicator; by_cases h : x ∈ range ((↑) : ℚ → ℝ) <;> simp [h], fun r hr _ => ⟨?_, ?_, fun a => ?_⟩⟩⟩
  · simp only [oneSampleDeviation, mul_one, hm, sub_zero]
    refine (measureReal_mono (s₂ := Icc (-δ) δ) (fun a ha => ?_) (measure_ne_top _ _)).trans ?_
    · simp only [mem_ofPred_eq, clip, abs_le, mem_Icc, le_min_iff, min_le_iff, le_max_iff, max_le_iff] at ha ⊢
      rcases ha with ⟨⟨-, h1 | h1⟩, h2 | ⟨-, h2⟩⟩ <;> constructor <;> linarith
    · have : standard (Icc (-δ) δ) ≤ volume (Icc (-δ) δ) := by
        rw [gaussianReal_apply _ one_ne_zero, ← setLIntegral_one]
        refine lintegral_mono fun x => ENNReal.ofReal_le_one.2 ?_
        rw [gaussianPDFReal]
        exact mul_le_one₀ (inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi * 1))) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)))
      calc _ ≤ volume.real (Icc (-δ) δ) := ENNReal.toReal_mono (by simp) this
        _ = 2 * δ := by rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  · simp only [width, absoluteWidth, hu r hr _ (.inl fun _ => rfl), hu r hr _ (.inr fun _ => rfl)]
  · simp only [absoluteWidth, hu r hr _ (.inl fun _ => rfl), integral_const_mul]
  · have hz : ∀ y ≠ 0, ∫ g, rationalIndicator (g * y) ∂standard = 0 := fun y hy => integral_eq_zero_of_ae (by
      have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
      filter_upwards [(countable_range fun q : ℚ => (q : ℝ) / y).ae_notMem standard] with g hg
      exact indicator_of_notMem (show g * y ∉ range ((↑) : ℚ → ℝ) from fun ⟨q, hq⟩ => hg ⟨q, by dsimp only; rw [hq]; field_simp⟩) _)
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hy0, hq⟩ : ∃ y ∈ Icc (-r) r, y ≠ 0 ∧ a * y ∈ range ((↑) : ℚ → ℝ) := by
        rcases eq_or_ne a 0 with rfl | ha
        · exact ⟨r, ⟨by linarith, le_rfl⟩, hr.ne', 0, by simp⟩
        · obtain ⟨q, h0, h1⟩ := exists_rat_btwn (mul_pos hr (abs_pos.2 ha))
          refine ⟨q / a, abs_le.1 ?_, div_ne_zero (by positivity) ha, q, by field_simp⟩
          rw [abs_div, div_le_iff₀ (abs_pos.2 ha), abs_of_pos h0]
          exact h1.le
      exact ⟨y, hy, by dsimp only; rw [oneSampleDeviation, hz y hy0]; simp [rationalIndicator, hq]⟩
    · rintro _ ⟨y, -, rfl⟩
      by_cases hy : y = 0
      · simp [oneSampleDeviation, hy, rationalIndicator, show (0 : ℝ) ∈ range ((↑) : ℚ → ℝ) from ⟨0, by simp⟩]
      · dsimp only
        rw [oneSampleDeviation, hz y hy, sub_zero]
        unfold rationalIndicator
        by_cases h : a * y ∈ range ((↑) : ℚ → ℝ) <;> simp [h]
