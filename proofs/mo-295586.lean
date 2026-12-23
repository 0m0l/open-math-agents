import OMAStatements.S_mo_295586

namespace OMA.P_mo_295586

open OMA.S_mo_295586 MeasureTheory Filter Set Metric
open scoped FourierTransform RealInnerProductSpace Topology

private lemma identity_has_no_kernel (n : ℕ) [NeZero n] (k : Freq n × Freq n → ℂ) :
    ¬ Represents (ContinuousLinearMap.id ℂ (Sobolev n 0)) k := by
  classical
  intro hk
  have hm : freqMeasure n 0 = volume := by simp [freqMeasure]
  let B := ball (0 : Freq n) 1
  have hB : MeasurableSet B := measurableSet_ball
  have : (cocompact (Freq n)).IsCountablyGenerated := by
    rw [← comap_dist_left_atTop_eq_cocompact (0 : Freq n)]
    infer_instance
  obtain ⟨w, hw⟩ := exists_seq_tendsto (cocompact (Freq n))
  let phase (m : ℕ) (x : Freq n) : ℂ := (𝐞 (-⟪x, w m⟫) : Circle)
  let f (m : ℕ) := B.indicator (phase m)
  have hp (m : ℕ) : Continuous (phase m) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hnorm (m : ℕ) (x : Freq n) : ‖f m x‖ = B.indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ B <;> simp [f, phase, h, Circle.norm_coe]
  have hbound (m : ℕ) (x : Freq n) : ‖f m x‖ ≤ 1 := by
    rw [hnorm]
    by_cases h : x ∈ B <;> simp [h]
  have hmem (m : ℕ) : MemLp (f m) 2 (freqMeasure n 0) := by
    rw [hm]
    refine (memLp_indicator_const 2 hB (1:ℝ) (Or.inr measure_ball_ne_top)).mono' ?_ ?_
    · exact (hp m).measurable.aestronglyMeasurable.indicator hB
    · exact Eventually.of_forall fun x => (hnorm m x).le
  have heq (m : ℕ) : ∀ᵐ x ∂volume, f m x = ∫ y, k (x,y) * f m y := by
    let u := (hmem m).toLp (f m)
    have hu : ⇑u =ᵐ[volume] f m := by simpa only [← hm] using (hmem m).coeFn_toLp
    have htest := hk u (f m) hu ⟨1,1,fun x => ⟨hbound m x, fun hx => by
      apply indicator_of_notMem
      simpa [B, mem_ball, dist_zero_right] using hx.not_gt⟩⟩
    exact hu.symm.trans htest
  obtain ⟨x,hx,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos (volume : Measure (Freq n)) 0 zero_lt_one).ne'
    (ae_restrict_of_ae (ae_all_iff.mpr heq))
  have hxB : x ∈ B := hx
  let g (y : Freq n) := B.indicator (fun z => k (x,z)) y
  have hfourier := (tendsto_integral_exp_inner_smul_cocompact g).comp hw
  have hval (m : ℕ) : (∫ y, 𝐞 (-⟪y, w m⟫) • g y) = f m x := by
    rw [he m]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ B <;> simp [g, f, phase, hy, Circle.smul_def, mul_comm]
  have hlim : Tendsto (fun m => ‖f m x‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hval, norm_zero] using hfourier.norm
  have hlim' : Tendsto (fun m : ℕ => ‖f m x‖) atTop (𝓝 1) := by
    simpa only [hnorm, indicator_of_mem hxB] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
  exact zero_ne_one (tendsto_nhds_unique hlim hlim')

end OMA.P_mo_295586

open OMA.S_mo_295586 OMA.P_mo_295586 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295586.main) := by
  intro h
  obtain ⟨s, hs⟩ := h 1 one_pos 0 0
  obtain ⟨k, -, hk⟩ := hs (ContinuousLinearMap.id ℂ _)
  exact identity_has_no_kernel 1 k hk

