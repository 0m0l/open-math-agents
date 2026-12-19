import OMAStatements.S_arxiv_2311_14201

namespace OMA.S_arxiv_2311_14201

open MeasureTheory
noncomputable section

private abbrev pair (x y : ℝ) : State := WithLp.toLp 2 (x, y)
private abbrev coords := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ

private def phase : ℝ := 2 * Real.pi
private def rate (t : ℝ) : ℝ := 1 - Real.cos (phase * t)
private def primitive (t : ℝ) : ℝ := t - Real.sin (phase * t) / phase
private def vectorField (p : State) : State := pair 1 (rate p.fst)
private def diffusion : State := pair 0 1
private def exactPath (W : ℝ → ℝ) (t : ℝ) : State := pair t (primitive t + delta W 0 t)

private theorem phase_pos : 0 < phase := by
  unfold phase
  positivity

private theorem rate_zero : rate 0 = 0 := by simp [rate]

private theorem rate_one : rate 1 = 0 := by simp [rate, phase]

private theorem rate_half : rate (1 / 2) = 2 := by
  rw [rate, show phase * (1 / 2) = Real.pi by unfold phase; ring, Real.cos_pi]
  norm_num

private theorem primitive_zero : primitive 0 = 0 := by simp [primitive]

private theorem primitive_one : primitive 1 = 1 := by simp [primitive, phase]

private theorem primitive_derivative (t : ℝ) : HasDerivAt primitive (rate t) t := by
  have h := ((((hasDerivAt_id t).const_mul phase).sin).div_const phase)
  have hh : 1 - Real.cos (phase * t) * (phase * 1) / phase = rate t := by
    rw [rate, mul_one, mul_div_cancel_right₀ _ phase_pos.ne']
  have hd := (hasDerivAt_id t).sub h
  have hf : (id - fun x : ℝ => Real.sin (phase * id x) / phase) = primitive := rfl
  rw [hf] at hd
  simpa only [id_eq, hh] using hd

private theorem rate_continuous : Continuous rate := by
  unfold rate
  fun_prop

private theorem drift_smooth : ContDiff ℝ ⊤ vectorField := by
  have hrate : ContDiff ℝ ⊤ rate :=
    contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact coords.symm.contDiff.comp (contDiff_const.prodMk (hrate.comp (contDiff_fst.comp coords.contDiff)))

private theorem fst_lipschitz (p q : State) : dist p.fst q.fst ≤ dist p q := by
  rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_eq_of_L2]
  change ‖p.fst - q.fst‖ ≤ Real.sqrt (‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2)
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (le_add_of_nonneg_right (sq_nonneg _))

private theorem drift_lipschitz : LipschitzWith ⟨phase, phase_pos.le⟩ vectorField := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun p q => ?_
  have hcos := Real.lipschitzWith_cos.dist_le_mul (phase * p.fst) (phase * q.fst)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← mul_sub, norm_mul,
    Real.norm_of_nonneg phase_pos.le] at hcos
  rw [dist_eq_norm, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(1 : ℝ) - 1‖ ^ 2 + ‖rate p.fst - rate q.fst‖ ^ 2) ≤
    phase * dist p q
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
    Real.sqrt_sq (norm_nonneg _)]
  have he : rate p.fst - rate q.fst = -(Real.cos (phase * p.fst) - Real.cos (phase * q.fst)) := by
    unfold rate
    ring
  rw [he, norm_neg]
  exact hcos.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using fst_lipschitz p q)
    phase_pos.le)

private theorem drift_bounds : ∃ K : ℝ, ∀ y : State,
    ‖vectorField y‖ ≤ K ∧ ‖fderiv ℝ vectorField y‖ ≤ K := by
  refine ⟨3 + phase, fun y => ⟨?_, ?_⟩⟩
  · have hc := Real.neg_one_le_cos (phase * y.fst)
    have hu := Real.cos_le_one (phase * y.fst)
    have hn : 0 ≤ rate y.fst := by unfold rate; linarith
    have h2 : rate y.fst ≤ 2 := by unfold rate; linarith
    have h : ‖vectorField y‖ ≤ 3 := by
      rw [WithLp.prod_norm_eq_of_L2]
      change Real.sqrt (‖(1:ℝ)‖ ^ 2 + ‖rate y.fst‖ ^ 2) ≤ 3
      rw [norm_one, Real.norm_of_nonneg hn]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num, by nlinarith only [mul_nonneg hn (sub_nonneg.mpr h2), h2]⟩
    linarith [phase_pos]
  · have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) drift_lipschitz
    exact h.trans (by change phase ≤ 3 + phase; linarith)

private theorem sum_telescope (σ : State) (W : ℝ → ℝ) (a : ℝ) (ts : List ℝ) :
    constantSums σ W a ts = delta W a (endpoint a ts) • σ := by
  induction ts generalizing a with
  | nil => simp [constantSums, endpoint, delta]
  | cons b ts ih =>
    simp only [constantSums, endpoint, ih, ← add_smul, delta]
    congr 1
    ring

private theorem solved (W : ℝ → ℝ) : Solves vectorField diffusion W (exactPath W) := by
  intro t _
  have hi : (∫ s in 0..t, rate s) = primitive t := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => primitive_derivative s)
      (rate_continuous.intervalIntegrable 0 t), primitive_zero, sub_zero]
  have hv : (∫ s in 0..t, vectorField (exactPath W s)) = pair t (primitive t) := by
    apply coords.injective
    change coords (∫ s in 0..t, pair 1 (rate s)) = (t, primitive t)
    have hcon : Continuous (fun s => pair 1 (rate s)) :=
      coords.symm.continuous.comp (continuous_const.prodMk rate_continuous)
    calc
      _ = (∫ s in 0..t, ((1 : ℝ), rate s)) :=
        (ContinuousLinearMap.intervalIntegral_comp_comm coords.toContinuousLinearMap
          (μ := volume) (hcon.intervalIntegrable 0 t)).symm
      _ = (t, primitive t) := by
        have hc : Continuous (fun s => ((1 : ℝ), rate s)) :=
          continuous_const.prodMk rate_continuous
        apply Prod.ext
        · have h := (ContinuousLinearMap.intervalIntegral_comp_comm
              (ContinuousLinearMap.fst ℝ ℝ ℝ) (μ := volume) (hc.intervalIntegrable 0 t)).symm
          exact h.trans (by change (∫ _s in 0..t, (1 : ℝ)) = t; simp)
        · exact (ContinuousLinearMap.intervalIntegral_comp_comm
              (ContinuousLinearMap.snd ℝ ℝ ℝ) (μ := volume) (hc.intervalIntegrable 0 t)).symm.trans hi

  rw [hv]
  apply coords.injective
  change (t, primitive t + delta W 0 t) =
    (t + delta W 0 t * 0, primitive t + delta W 0 t * 1)
  simp

private theorem coarse_euler (W : ℝ → ℝ) :
    euler vectorField diffusion W 0 1 0 = pair 1 (delta W 0 1) := by
  have hf : vectorField 0 = pair 1 0 := by simp [vectorField, rate_zero]
  rw [euler, sample, hf]
  apply coords.injective
  change (0 + ((1 - 0) * 1 + delta W 0 1 * 0), 0 + ((1 - 0) * 0 + delta W 0 1 * 1)) =
    (1, delta W 0 1)
  simp

private theorem coarse_heun (W : ℝ → ℝ) :
    heun vectorField diffusion W 0 1 0 = euler vectorField diffusion W 0 1 0 := by
  have h1 : vectorField (euler vectorField diffusion W 0 1 0) = vectorField 0 := by
    rw [coarse_euler]
    simp [vectorField, rate_zero, rate_one]
  unfold heun
  simp only [sample, h1]
  unfold euler sample
  let v := (1 - 0 : ℝ) • vectorField 0 + delta W 0 1 • diffusion
  change 0 + (1 / 2 : ℝ) • (v + v) = 0 + v
  rw [← two_smul ℝ v, smul_smul]
  norm_num

private theorem coarse_wrong (W : ℝ → ℝ) :
    ‖euler vectorField diffusion W 0 1 0 - exactPath W 1‖ = 1 := by
  rw [coarse_euler, exactPath, primitive_one, WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖(1 : ℝ) - 1‖ ^ 2 + ‖delta W 0 1 - (1 + delta W 0 1)‖ ^ 2) = 1
  rw [show delta W 0 1 - (1 + delta W 0 1) = -1 by ring]
  norm_num

private theorem actual_counterexample : Counterexample := by
  refine ⟨vectorField, diffusion, drift_smooth, drift_bounds, ?_, ?_, sum_telescope diffusion, ?_⟩
  · intro h
    have he := congrArg (fun p : State => p.snd) h
    norm_num [diffusion] at he
  · refine ⟨pair 0 0, pair (1 / 2) 0, fun he => ?_⟩
    have h := congrArg (fun p : State => p.snd) he
    change rate 0 = rate (1 / 2) at h
    rw [rate_zero, rate_half] at h
    norm_num at h
  · intro W hW
    refine ⟨exactPath W, ?_, solved W, fun C hC => ?_⟩
    · apply coords.symm.continuous.comp
      have hprim : Continuous primitive := by unfold primitive; fun_prop
      exact continuous_id.prodMk (hprim.add ((hW.sub continuous_const)))
    have ha : accepts vectorField diffusion W C 0 1 0 := by
      simp only [accepts, coarse_heun, sub_self, norm_zero, sub_zero, Real.sqrt_one, mul_one]
      exact hC.le
    constructor
    · rw [← coarse_heun]
      exact Run.accept (by norm_num) ha
    · intro ts z hr
      cases hr with
      | accept hle h =>
        rw [coarse_heun]
        exact ⟨by norm_num [mesh], coarse_wrong W⟩
      | split hle h _ _ => exact False.elim (h ha)

end
end OMA.S_arxiv_2311_14201

open OMA.S_arxiv_2311_14201

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_14201.main := by
  exact actual_counterexample
