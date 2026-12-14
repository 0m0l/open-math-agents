import OMAStatements.S_mo_235791

open MeasureTheory Set Metric OMA.S_mo_235791

private theorem memLp_bmo_ball {n : ℕ} {b : X n → ℝ} (hb : BMO b)
    (x : X n) {r : ℝ} (hr : 0 < r) :
    MemLp b 2 (volume.restrict (ball x r)) := by
  obtain ⟨hbmeas, C, hC⟩ := hb
  have hfinite : (volume : Measure (X n)) (ball x r) < ⊤ := measure_ball_lt_top
  let : IsFiniteMeasure (volume.restrict (ball x r) : Measure (X n)) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  have hmean : MemLp (fun _ : X n ↦ ballMean b x r) 2 (volume.restrict (ball x r)) :=
    memLp_const _
  have hosc : MemLp (fun y ↦ b y - ballMean b x r) 2 (volume.restrict (ball x r)) := by
    refine ⟨hbmeas.restrict.sub aestronglyMeasurable_const, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by simp)]
    simpa using (hC x r hr).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)
  have hsum : MemLp (fun y ↦ b y - ballMean b x r + ballMean b x r) 2
      (volume.restrict (ball x r)) := hosc.add hmean
  simpa only [sub_add_cancel] using hsum

theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hdiff hsupp
  have hcont : Continuous f := hdiff.continuous
  have hf : MemLp f 2 volume := hcont.memLp_of_hasCompactSupport hsupp
  have hbf : MemLp (fun x ↦ b x * f x) 2 volume := by
    obtain ⟨r, hr, hball⟩ := hsupp.isBounded.subset_ball_lt 0 (0 : X n)
    have hfBounded := (hcont.memLp_top_of_hasCompactSupport hsupp volume).restrict (ball 0 r)
    have hprod : MemLp (fun x ↦ b x * f x) 2 (volume.restrict (ball 0 r)) :=
      hfBounded.mul' (memLp_bmo_ball hb 0 hr)
    have hind : (ball (0 : X n) r).indicator (fun x ↦ b x * f x) = fun x ↦ b x * f x := by
      apply Set.indicator_eq_self.2
      apply Function.support_subset_iff'.2
      intro x hx
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hball h)))
    rw [← hind]
    exact (memLp_indicator_iff_restrict measurableSet_ball).2 hprod
  refine ⟨hf, hbf, ?_⟩
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  let : IsFiniteMeasure (volume.restrict (ball x 1) : Measure (X n)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hTf := (Lp.memLp (T (hf.toLp f))).restrict (ball x 1)
  have hTbf := (Lp.memLp (T (hbf.toLp (fun y ↦ b y * f y)))).restrict (ball x 1)
  exact ((memLp_bmo_ball hb x zero_lt_one).integrable_mul hTf).sub
    (hTbf.integrable one_le_two)
