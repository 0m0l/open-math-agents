import OMAStatements.S_mo_235791

open MeasureTheory Metric Set OMA.S_mo_235791

theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hsmooth hsupp
  obtain ⟨hbmeas, C, hC⟩ := hb
  have hb_ball (x : X n) (r : ℝ) (hr : 0 < r) : MemLp b 2 (volume.restrict (ball x r)) := by
    let c := ballMean b x r
    have hosc : MemLp (fun y ↦ b y - c) 2 (volume.restrict (ball x r)) := by
      refine ⟨hbmeas.restrict.sub aestronglyMeasurable_const, ?_⟩
      apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)).2
      simpa only [ENNReal.toReal_ofNat, c] using
        (hC x r hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.2 measure_ball_ne_top
    simpa only [Pi.add_def, sub_add_cancel] using hosc.add (memLp_const c)
  have hf : MemLp f 2 volume := hsmooth.continuous.memLp_of_hasCompactSupport hsupp
  have hbf : MemLp (fun y ↦ b y * f y) 2 volume := by
    obtain ⟨r, hr, hball⟩ := hsupp.isCompact.isBounded.subset_ball_lt 0 (0 : X n)
    have hsupport :=
      (Function.support_mul_subset_right b f).trans ((subset_tsupport f).trans hball)
    rw [← indicator_eq_self.2 hsupport, memLp_indicator_iff_restrict measurableSet_ball]
    exact (hsmooth.continuous.memLp_top_of_hasCompactSupport hsupp _).mul' (hb_ball 0 r hr)
  refine ⟨hf, hbf, LocallyIntegrable.sub ?_
    ((Lp.memLp (T (hbf.toLp _))).locallyIntegrable (by norm_num))⟩
  intro x
  exact ⟨ball x 1, ball_mem_nhds x zero_lt_one,
    (hb_ball x 1 zero_lt_one).integrable_mul ((Lp.memLp (T (hf.toLp f))).restrict _)⟩
