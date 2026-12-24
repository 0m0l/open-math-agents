import OMAStatements.S_mo_344508
import Mathlib

private structure Snowflake (s : ℝ) where
  val : ℝ

private noncomputable def snowflakeMetricSpace (s : ℝ) (hs : 1 < s) :
    MetricSpace (Snowflake s) where
  dist x y := |x.val - y.val| ^ (1 / s)
  dist_self x := by
    rw [sub_self, abs_zero, Real.zero_rpow (by positivity)]
  dist_comm x y := by
    rw [abs_sub_comm]
  dist_triangle x y z := by
    have h1 : 0 ≤ (1 / s : ℝ) := by positivity
    have h2 : (1 / s : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    calc |x.val - z.val| ^ (1 / s)
        ≤ (|x.val - y.val| + |y.val - z.val|) ^ (1 / s) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le x.val y.val z.val) h1
      _ ≤ |x.val - y.val| ^ (1 / s) + |y.val - z.val| ^ (1 / s) :=
          Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) h1 h2
  eq_of_dist_eq_zero {x y} h := by
    have habs : |x.val - y.val| = 0 := by
      by_contra hne
      have hgt : 0 < |x.val - y.val| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hgt (1 / s)).ne' h
    cases x; cases y
    congr
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)

private lemma edist_snowflake (s : ℝ) (hs : 1 < s) (x y : Snowflake s) :
    @edist (Snowflake s) (snowflakeMetricSpace s hs).toEDist x y =
      (edist x.val y.val) ^ (1 / s) := by
  let _ : MetricSpace (Snowflake s) := snowflakeMetricSpace s hs
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal (|x.val - y.val| ^ (1 / s)) = (ENNReal.ofReal |x.val - y.val|) ^ (1 / s)
  rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity)]

private lemma diam_snowflake (s : ℝ) (hs : 1 < s) (U : Set (Snowflake s)) :
    @Metric.ediam (Snowflake s) (snowflakeMetricSpace s hs).toPseudoEMetricSpace U =
      (Metric.ediam (Snowflake.val '' U)) ^ (1 / s) := by
  let _ : MetricSpace (Snowflake s) := snowflakeMetricSpace s hs
  have hpos : (0 : ℝ) < 1 / s := by positivity
  apply le_antisymm
  · refine Metric.ediam_le fun x hx y hy => ?_
    rw [edist_snowflake s hs x y]
    exact ENNReal.rpow_le_rpow (Metric.edist_le_ediam_of_mem ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩) hpos.le
  · rw [← ENNReal.rpow_le_rpow_iff (by linarith : (0 : ℝ) < s)]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : s ≠ 0), ENNReal.rpow_one]
    refine Metric.ediam_le ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hle : (edist x.val y.val) ^ (1 / s) ≤ Metric.ediam U := by
      rw [← edist_snowflake s hs x y]
      exact Metric.edist_le_ediam_of_mem hx hy
    calc edist x.val y.val
        = ((edist x.val y.val) ^ (1 / s)) ^ s := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : s ≠ 0), ENNReal.rpow_one]
      _ ≤ (Metric.ediam U) ^ s := ENNReal.rpow_le_rpow hle (by linarith)

private lemma ennreal_rpow_pos_of_pos {r : ENNReal} (hr : 0 < r) {p : ℝ} (hp : 0 < p) :
    0 < r ^ p := by
  by_cases htop : r = ⊤
  · simp [htop, ENNReal.top_rpow_of_pos hp]
  · exact ENNReal.rpow_pos hr htop

theorem OMA.solution : type_of% @OMA.S_mo_344508.main := by
  intro s hs
  let _ : MetricSpace (Snowflake s) := snowflakeMetricSpace s hs
  let _ : MeasurableSpace (Snowflake s) := borel (Snowflake s)
  have _ : BorelSpace (Snowflake s) := ⟨rfl⟩
  refine ⟨Snowflake s, snowflakeMetricSpace s hs, borel (Snowflake s), ⟨rfl⟩,
    Snowflake.val ⁻¹' Set.Icc (0 : ℝ) 1, ?_⟩
  have hvol : MeasureTheory.Measure.hausdorffMeasure (1 : ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [MeasureTheory.hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  rw [← hvol]
  simp only [MeasureTheory.Measure.hausdorffMeasure_apply]
  apply le_antisymm
  · refine iSup₂_le fun r hr => ?_
    refine le_iSup₂_of_le (r ^ s) (ennreal_rpow_pos_of_pos hr (by linarith)) ?_
    refine le_iInf₂ fun t ht => le_iInf fun hdiam => ?_
    refine iInf₂_le_of_le (fun n => Snowflake.val ⁻¹' t n) ?_ ?_
    · intro x hx
      have hx' := ht hx
      simpa using hx'
    · refine iInf_le_of_le (fun n => ?_) ?_
      · rw [diam_snowflake s hs]
        have hsub : (@Snowflake.val s) '' ((@Snowflake.val s) ⁻¹' t n) ⊆ t n :=
          Set.image_preimage_subset (@Snowflake.val s) (t n)
        calc (Metric.ediam (Snowflake.val '' (Snowflake.val ⁻¹' t n))) ^ (1 / s)
            ≤ (Metric.ediam (t n)) ^ (1 / s) :=
              ENNReal.rpow_le_rpow (Metric.ediam_mono hsub) (by positivity)
          _ ≤ (r ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow (hdiam n) (by positivity)
          _ = r := by rw [← ENNReal.rpow_mul, mul_one_div_cancel (by linarith), ENNReal.rpow_one]
      · refine ENNReal.tsum_le_tsum fun n => ?_
        refine iSup_le fun hne => ?_
        have hne' : (t n).Nonempty := (hne.image Snowflake.val).mono (Set.image_preimage_subset _ _)
        refine le_iSup_of_le hne' ?_
        rw [diam_snowflake s hs, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith),
          ENNReal.rpow_one, ENNReal.rpow_one]
        exact Metric.ediam_mono (Set.image_preimage_subset _ _)
  · refine iSup₂_le fun r hr => ?_
    refine le_iSup₂_of_le (r ^ (1 / s)) (ennreal_rpow_pos_of_pos hr (by positivity)) ?_
    refine le_iInf₂ fun t ht => le_iInf fun hdiam => ?_
    refine iInf₂_le_of_le (fun n => Snowflake.val '' t n) ?_ ?_
    · intro y hy
      have hx : (⟨y⟩ : Snowflake s) ∈ Snowflake.val ⁻¹' Set.Icc (0 : ℝ) 1 := hy
      rcases Set.mem_iUnion.mp (ht hx) with ⟨n, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, ⟨y⟩, hn, rfl⟩
    · refine iInf_le_of_le (fun n => ?_) ?_
      · have h := hdiam n
        rw [diam_snowflake s hs] at h
        calc Metric.ediam (Snowflake.val '' t n)
            = ((Metric.ediam (Snowflake.val '' t n)) ^ (1 / s)) ^ s := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
          _ ≤ (r ^ (1 / s)) ^ s := ENNReal.rpow_le_rpow h (by linarith)
          _ = r := by rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
      · refine ENNReal.tsum_le_tsum fun n => ?_
        refine iSup_le fun hne => ?_
        have hne' : (t n).Nonempty := by simpa using hne
        refine le_iSup_of_le hne' ?_
        rw [diam_snowflake s hs, ← ENNReal.rpow_mul, one_div_mul_cancel (by linarith),
          ENNReal.rpow_one]
