import OMAStatements.S_mo_146991

open Set MeasureTheory Filter OMA.S_mo_146991

private theorem strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem strip_convex : Convex ℝ strip := by
  exact ((convex_Ioi (1 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap)

private theorem strip_slit {z : ℂ} (hz : z ∈ strip) : z ∈ Complex.slitPlane := by
  have h : 1 < z.re := hz.1
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))

private theorem strip_nonzero {z : ℂ} (hz : z ∈ strip) : z ≠ 0 :=
  Complex.slitPlane_ne_zero (strip_slit hz)

private theorem zero_disk : (0 : ℂ) ∈ disk := by
  simp [disk]

private theorem physical_measure :
    (volume.restrict strip).prod (volume.restrict disk) =
      (volume : Measure (ℂ × ℂ)).restrict domain := by
  rw [Measure.prod_restrict]
  rfl

private theorem strip_measure :
    MeasurePreserving Complex.measurableEquivRealProd (volume.restrict strip)
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
  rw [Measure.prod_restrict]
  exact Complex.volume_preserving_equiv_real_prod.restrict_preimage
    (measurableSet_Ioi.prod measurableSet_Ioo)

private theorem exists_in_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hpos : μ s ≠ 0) {p : α → Prop}
    (hp : ∀ᵐ x ∂μ.restrict s, p x) : ∃ x ∈ s, p x := by
  let : NeZero (μ.restrict s) := ⟨by
    intro he
    apply hpos
    have h := congrArg (fun m : Measure α => m univ) he
    simpa using h⟩
  exact ((ae_restrict_mem hs).and hp).exists

private theorem rhs_integrable : IntegrableOn (fun z => ‖rhs z‖ ^ 2) domain := by
  have ht : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  let ν : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioo]⟩
  have hg : Integrable (fun z : ℝ × ℝ => z.1 ^ (-2 : ℝ))
      ((volume.restrict (Ioi (1 : ℝ))).prod ν) := ht.comp_fst ν
  have hcv : Integrable (fun z : ℂ => z.re ^ (-2 : ℝ)) (volume.restrict strip) := by
    rw [← strip_measure.map_eq] at hg
    exact hg.comp_measurable Complex.measurableEquivRealProd.measurable
  have hl : Integrable (fun z : ℂ => ‖z⁻¹‖ ^ 2) (volume.restrict strip) := by
    apply hcv.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem strip_open.measurableSet] with z hz
    have hx : 0 < z.re := by have : 1 < z.re := hz.1; linarith
    have hle : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have hi : ‖z‖⁻¹ ≤ z.re⁻¹ := inv_anti₀ hx hle
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_inv, show (-2 : ℝ) = -(2 : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_two]
    simpa only [inv_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z)) hi 2
  have : IsFiniteMeasure (volume.restrict disk) := ⟨by simp [disk, measure_ball_lt_top]⟩
  rw [IntegrableOn, ← physical_measure]
  exact hl.comp_fst (volume.restrict disk)

private theorem solution_slice {u : ℂ × ℂ → ℂ} (hu : Solves u) {w : ℂ}
    (hw : w ∈ disk) : ∃ c : ℂ, ∀ z ∈ strip, u (z, w) = Complex.log z + c := by
  apply strip_open.exists_eq_add_of_deriv_eq strip_convex.isPreconnected
  · intro z hz
    exact (hu.2 (z, w) ⟨hz, hw⟩).differentiableAt.differentiableWithinAt
  · intro z hz
    exact (Complex.hasDerivAt_log (strip_slit hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    exact (hu.2 (z, w) ⟨hz, hw⟩).deriv.trans
      (Complex.hasDerivAt_log (strip_slit hz)).deriv.symm

private theorem lower_log {g : ℂ → ℂ} {c : ℂ}
    (hg : ∀ z ∈ strip, g z = Complex.log z + c) {z : ℂ} (hz : z ∈ strip)
    {a : ℝ} (ha : Real.exp (a + |c.re|) < z.re) : a < ‖g z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr (strip_nonzero hz)
  have hlog : a + |c.re| < Real.log ‖z‖ :=
    (Real.lt_log_iff_exp_lt hp).2 (ha.trans_le (Complex.re_le_norm z))
  have H := Complex.re_le_norm (g z)
  rw [hg z hz, Complex.add_re, Complex.log_re] at H
  rw [hg z hz]
  linarith [neg_abs_le c.re]

private theorem no_square_integrable {u : ℂ × ℂ → ℂ} (hu : Solves u) :
    ¬ IntegrableOn (fun z => ‖u z‖ ^ 2) domain := by
  intro h
  rw [IntegrableOn, ← physical_measure] at h
  have hopen : IsOpen disk := Metric.isOpen_ball
  have hpos : (volume : Measure ℂ) disk ≠ 0 :=
    (hopen.measure_pos volume ⟨0, zero_disk⟩).ne'
  obtain ⟨w, hw, hwint⟩ := exists_in_of_ae Metric.isOpen_ball.measurableSet hpos h.prod_left_ae
  obtain ⟨c, hc⟩ := solution_slice hu hw
  have hcoord : Integrable (fun t : ℝ × ℝ =>
      ‖u (Complex.measurableEquivRealProd.symm t, w)‖ ^ 2)
      ((volume.restrict (Ioi (1 : ℝ))).prod (volume.restrict (Ioo (-1 : ℝ) 1))) := by
    have hm := strip_measure.symm Complex.measurableEquivRealProd
    rw [← hm.map_eq] at hwint
    exact hwint.comp_measurable Complex.measurableEquivRealProd.symm.measurable
  have hypos : (volume : Measure ℝ) (Ioo (-1) 1) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨y, hy, hyint⟩ := exists_in_of_ae measurableSet_Ioo hypos hcoord.prod_left_ae
  let R : ℝ := Real.exp (1 + |c.re|) + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Real.exp_pos (1 + |c.re|)]
  have htail : Integrable (fun x : ℝ => ‖u (⟨x, y⟩, w)‖ ^ 2) (volume.restrict (Ioi R)) :=
    hyint.mono_measure (Measure.restrict_mono (fun _ hx => lt_of_le_of_lt hR hx) le_rfl)
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioi R)) := by
    apply htail.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hz : (⟨x, y⟩ : ℂ) ∈ strip := ⟨lt_of_le_of_lt hR hx, hy⟩
    have hxexp : Real.exp (1 + |c.re|) < x := by
      have hx' : R < x := hx
      dsimp [R] at hx'
      linarith
    have hh := lower_log hc hz hxexp
    rw [Real.norm_eq_abs, abs_one]
    nlinarith [norm_nonneg (u (⟨x, y⟩, w))]
  have hfinite := (integrable_const_iff_isFiniteMeasure (by norm_num : (1 : ℝ) ≠ 0)).mp hone
  have hlt := hfinite.measure_univ_lt_top
  simp [Real.volume_Ioi] at hlt

theorem OMA.solution : type_of% @OMA.S_mo_146991.main := by
  refine ⟨strip_open.prod Metric.isOpen_ball, strip_convex.prod (convex_ball _ _),
    ⟨(2, 0), ?_⟩, ?_, ?_, rhs_integrable, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, zero_disk⟩ <;> norm_num
  · intro z hz
    exact (differentiableAt_fst.inv (strip_nonzero hz.1)).differentiableWithinAt
  · intro z hz
    have h : 1 < z.1.re := hz.1.1
    rw [rhs, norm_inv]
    exact inv_le_one_of_one_le₀ (h.le.trans (Complex.re_le_norm z.1))
  · refine ⟨fun z => Complex.log z.1, ⟨?_, ?_⟩, ?_⟩
    · intro z hz
      exact ((Complex.hasDerivAt_log (strip_slit hz.1)).differentiableAt.comp z
        differentiableAt_fst).differentiableWithinAt
    · intro z hz
      exact Complex.hasDerivAt_log (strip_slit hz.1)
    · intro z _
      exact ⟨Complex.log_re _, by simpa only [Complex.log_im] using Complex.abs_arg_le_pi z.1⟩
  · exact fun u => no_square_integrable
  · intro u hu M
    obtain ⟨c, hc⟩ := solution_slice hu zero_disk
    let x : ℝ := Real.exp (M + |c.re|) + 2
    have hx : 1 < x := by dsimp [x]; linarith [Real.exp_pos (M + |c.re|)]
    have hz : (⟨x, 0⟩ : ℂ) ∈ strip := ⟨hx, by norm_num⟩
    refine ⟨(⟨x, 0⟩, 0), ⟨hz, zero_disk⟩, lower_log hc hz ?_⟩
    change Real.exp (M + |c.re|) < x
    dsimp [x]
    linarith
