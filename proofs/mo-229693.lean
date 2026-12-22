import OMAStatements.S_mo_229693
import Mathlib

-- Problem: mo-229693
-- Upstream: https://mathoverflow.net/questions/229693
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory ProbabilityTheory Filter Set in
theorem OMA.aux_g : ¬ MemLp (deriv (fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2))))
    2 (volume.restrict (Ioi 0)) := by
  intro h
  have hi := (h.restrict (Ioo 0 (1/8))).integrable_sq
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self] at hi
  have key : IntegrableOn (fun x : ℝ => x ^ (-(3/2) : ℝ)) (Ioo 0 (1/8)) := by
    refine Integrable.mono' (hi.const_mul (64 * Real.exp 1 ^ 2)) ?_ ?_
    · exact (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx.1))).aestronglyMeasurable measurableSet_Ioo
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hx.1
      have hd : deriv (fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2))) x
          = (1/4) * x ^ ((1/4:ℝ) - 1) * Real.exp (-(x/2)) + x ^ (1/4 : ℝ) * (Real.exp (-(x/2)) * (-(1/2))) := by
        have h1 := Real.hasDerivAt_rpow_const (x := x) (p := 1/4) (Or.inl hx0.ne')
        have h2 := ((hasDerivAt_id x).div_const 2).neg.exp
        have := h1.mul h2
        exact this.deriv
      rw [hd, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      have e1 : x ^ ((1/4:ℝ) - 1) = x ^ (1/4:ℝ) * x ^ (-1:ℝ) := by
        rw [← Real.rpow_add hx0]; norm_num
      have e2 : x ^ (-(3/2):ℝ) = (x ^ (1/4:ℝ))^2 * (x ^ (-1:ℝ))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le,
          ← Real.rpow_add hx0]; norm_num
      have ex : Real.exp (-(x/2)) ≥ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [hx.2])
      have ex1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have hxi : x ^ (-1:ℝ) = x⁻¹ := Real.rpow_neg_one x
      rw [e1, e2, hxi]
      set u := x ^ (1/4:ℝ) with hu
      have u0 : 0 < u := Real.rpow_pos_of_pos hx0 _
      set E := Real.exp (-(x/2))
      have E0 : 0 < E := Real.exp_pos _
      have hx8 : x < 1/8 := hx.2
      have hinv : x⁻¹ > 8 := by rw [gt_iff_lt, lt_inv_comm₀ (by norm_num) hx0]; linarith
      have xi0 : (0:ℝ) < x⁻¹ := by positivity
      have base : (1/4) * (u * x⁻¹) * E + u * (E * (-(1/2))) ≥ u * x⁻¹ * E / 8 := by
        have : u * E * x⁻¹ * (1/8) ≥ u * E * (1/2) := by
          have := mul_pos u0 E0; nlinarith
        nlinarith
      have hE : E * Real.exp 1 ≥ 1 := by nlinarith [Real.exp_pos 1]
      have hb0 : 0 ≤ u * x⁻¹ * E / 8 := by positivity
      calc u ^ 2 * x⁻¹ ^ 2 ≤ 64 * Real.exp 1 ^ 2 * (u * x⁻¹ * E / 8) ^ 2 := by
            have : 64 * Real.exp 1 ^ 2 * (u * x⁻¹ * E / 8) ^ 2 = (u*x⁻¹)^2 * (E * Real.exp 1)^2 := by ring
            rw [this]
            have h1 : 1 ≤ (E * Real.exp 1)^2 := by nlinarith
            nlinarith [sq_nonneg (u*x⁻¹)]
        _ ≤ 64 * Real.exp 1 ^ 2 * ((1/4) * (u * x⁻¹) * E + u * (E * (-(1/2)))) ^ 2 := by
            gcongr
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(3/2)) (t := 1/8) (by norm_num)).1 key
  norm_num at this

open MeasureTheory ProbabilityTheory Filter Set in
theorem OMA.aux_g2 : MemLp (fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2)))
    2 (volume.restrict (Ioi 0)) := by
  rw [memLp_two_iff_integrable_sq]
  · have := Real.GammaIntegral_convergent (s := 3/2) (by norm_num)
    refine (integrableOn_congr_fun (fun x (hx : x ∈ Ioi (0:ℝ)) => ?_) measurableSet_Ioi).1 this
    have hx0 : (0:ℝ) < x := hx
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.exp_nat_mul]
    norm_num; ring_nf
  · exact (Continuous.aestronglyMeasurable ((Real.continuous_rpow_const (by norm_num)).mul (by fun_prop)) : AEStronglyMeasurable _ volume).restrict

open MeasureTheory ProbabilityTheory Filter Set in
theorem OMA.aux_tend (F : ℝ → ℝ) (hf : MemLp F 2 volume) :
    Tendsto (fun a : ℝ => (hf.indicator (measurableSet_Ioi (a := a))).toLp ((Ioi a).indicator F))
      atBot (nhds (hf.toLp F)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  have e : ∀ a : ℝ, (Ioi a).indicator F - F = -((Iic a).indicator F) := by
    intro a; funext x
    by_cases h : a < x
    · simp [indicator, h, not_le.2 h]
    · simp [indicator, h, not_lt.1 h]
  simp only [e, eLpNorm_neg]
  have h2 : ∀ a : ℝ, eLpNorm ((Iic a).indicator F) 2 volume
      = (∫⁻ x, ‖(Iic a).indicator F x‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
    intro a
    have := eLpNorm_eq_lintegral_rpow_enorm (f := (Iic a).indicator F) (μ := volume)
      (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    simpa using this
  simp only [h2]
  have hlim : Tendsto (fun a : ℝ => ∫⁻ x, ‖(Iic a).indicator F x‖ₑ ^ (2:ℝ)) atBot (nhds 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (l := (atBot : Filter ℝ))
      (F := fun a x => ‖(Iic a).indicator F x‖ₑ ^ (2:ℝ)) (f := fun _ => 0)
      (fun x => ‖F x‖ₑ ^ (2:ℝ))
      (Eventually.of_forall fun a => ((hf.1.indicator measurableSet_Iic).enorm.pow_const _))
      (Eventually.of_forall fun a => Eventually.of_forall fun x => by
        by_cases h : x ∈ Iic a <;> simp [h])
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
        hf.2).ne
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot x] with a ha
        have : x ∉ Iic a := not_le.2 ha
        simp [this])
    simpa using this
  have hc := ((ENNReal.continuous_rpow_const (y := 1 / (2:ℝ))).tendsto 0).comp hlim
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc

open MeasureTheory ProbabilityTheory Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_229693.main := by
  intro Ω m P _ ℱ W
  refine ⟨fun t f hf => ?_, ?_⟩
  · exact (W.continuous.tendsto _).comp (OMA.aux_tend _ hf)
  · have hz : ∀ t, OMA.S_mo_229693.rateIntegrand
        (fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2))) (fun _ => 0) t = 0 := by
      intro t; funext s; simp [OMA.S_mo_229693.rateIntegrand]
    have hr : ∀ t, MemLp (OMA.S_mo_229693.rateIntegrand
        (fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2))) (fun _ => 0) t) 2 volume := by
      intro t; rw [hz t]; exact MemLp.zero
    refine ⟨fun x : ℝ => x ^ (1/4 : ℝ) * Real.exp (-(x/2)), fun _ => 0, fun _ => 0,
      0, hr, OMA.aux_g2, ?_, fun _ => le_rfl, OMA.aux_g, ?_, fun ω => continuous_const,
      martingale_zero (E := ℝ) (ℱ := ℱ) (μ := P)⟩
    · intro x hx
      exact ((Real.hasDerivAt_rpow_const (x := x) (p := 1/4) (Or.inl (ne_of_gt hx))).differentiableAt.mul
        (by fun_prop)).differentiableWithinAt
    · intro t
      have h0 : (hr t).toLp _ = (MemLp.zero : MemLp (0 : ℝ → ℝ) 2 volume).toLp 0 := by
        rw [MemLp.toLp_eq_toLp_iff, hz t]
      rw [h0, MemLp.toLp_zero, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
      simp
