import OMAStatements.S_mo_461982

open Real Set MeasureTheory Filter OMA.S_mo_461982
open scoped Topology

private lemma logmoment :
    (∫ t in Ioi (0:ℝ), exp (-t)*log t) = -eulerMascheroniConstant := by
  have h := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have eq : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have hv := (h.congr_of_eventuallyEq eq).unique Complex.hasDerivAt_Gamma_one
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun t : ℝ => exp (-t)*log t)]
  simpa only [sub_self,Complex.cpow_zero,one_mul,Complex.ofReal_mul,
    Complex.ofReal_neg,mul_comm] using hv

private lemma moment : (∫ t in Ioi (0:ℝ), exp (-t)*t) = 1 := by
  have h := Real.Gamma_eq_integral (s:=2) (by norm_num)
  norm_num [Real.Gamma_two] at h
  exact h.symm

private lemma exint : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
  by_contra hn
  have hh := integral_undef hn
  linarith [integral_exp_neg_Ioi_zero]

private lemma tint : IntegrableOn (fun t : ℝ => exp (-t)*t) (Ioi 0) := by
  by_contra hn
  have hh := integral_undef hn
  linarith [moment]

private lemma logint : IntegrableOn (fun t : ℝ => exp (-t)*log t) (Ioi 0) := by
  by_contra hn
  have hh := integral_undef hn
  linarith [logmoment,Real.one_half_lt_eulerMascheroniConstant]

private noncomputable def bound (t : ℝ) := exp (-t) * (1+|log t|+t)

private lemma major : IntegrableOn bound (Ioi 0) := by
  have hh := (exint.add logint.abs).add tint
  refine hh.congr (ae_of_all _ fun t => ?_)
  change exp (-t) + |exp (-t)*log t| + exp (-t)*t = bound t
  simp [bound,abs_mul,abs_of_pos (exp_pos _)]
  ring

private lemma rem_bound {e t : ℝ} (he : 0<e) (he1 : e≤1) (ht : 0<t) :
    ‖remainder e t‖ ≤ bound t := by
  have hp : 0 < e/t := div_pos he ht
  have hA := Real.arctan_nonneg.mpr hp.le
  have hA' : arctan (e/t) ≤ e/t := by simpa using le_tan hA (arctan_lt_pi_div_two _)
  have hratio : t/e * arctan (e/t) ≤ 1 := calc
    _ ≤ t/e * (e/t) := mul_le_mul_of_nonneg_left hA' (by positivity)
    _ = 1 := by field_simp
  have h0 : 0<t^2+e^2 := by positivity
  have hL : 2*log t ≤ log (t^2+e^2) := by
    simpa [log_pow] using log_le_log (sq_pos_of_pos ht) (show t^2 ≤ t^2+e^2 by nlinarith [sq_nonneg e])
  have hU : log (t^2+e^2) ≤ 2*t := calc
    _ ≤ log ((t+1)^2) := log_le_log h0 (by nlinarith [sq_nonneg e,mul_nonneg (sub_nonneg.mpr he1) (show 0 ≤ 1+e by positivity)])
    _ = 2*log (t+1) := by simp [log_pow]
    _ ≤ 2*t := by linarith [Real.log_le_sub_one_of_pos (show 0<t+1 by positivity)]
  simp only [remainder,bound,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [abs_le]; constructor <;>
    nlinarith [abs_nonneg (log t),neg_abs_le (log t),mul_nonneg (div_pos ht he).le hA]

private lemma rem_int {e : ℝ} (he : 0<e) (he1 : e≤1) : IntegrableOn (remainder e) (Ioi 0) := by
  refine major.mono' (Measurable.aestronglyMeasurable (by unfold remainder; fun_prop)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  exact rem_bound he he1 ht

private noncomputable def kernel (e t : ℝ) := e*exp (-t)/(t^2+e^2)
private noncomputable def part (e t : ℝ) := π/2*(exp (-t)*t) + e*remainder e t
private noncomputable def primitive (e t : ℝ) :=
  exp (-t)*((1+t)*arctan (t/e) - e/2*log (t^2+e^2))

private lemma kern_int {e : ℝ} (he : 0<e) : IntegrableOn (kernel e) (Ioi 0) := by
  refine (exint.const_mul e⁻¹).mono' (Measurable.aestronglyMeasurable (by unfold kernel; fun_prop)) ?_
  apply ae_of_all; intro t
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel e t by unfold kernel; positivity)]
  unfold kernel
  apply (div_le_iff₀ (show 0<t^2+e^2 by positivity)).2
  calc
    _ = (e⁻¹*exp (-t))*e^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity)

private lemma deriv_prim {e t : ℝ} (he : 0<e) (ht : 0<t) :
    HasDerivAt (primitive e) (kernel e t - part e t) t := by
  have h0 : t^2+e^2 ≠ 0 := ne_of_gt (by positivity)
  have ha := (hasDerivAt_arctan (t/e)).comp t ((hasDerivAt_id t).div_const e)
  have hl := (((hasDerivAt_id t).pow 2).add_const (e^2)).log h0
  have hd := (hasDerivAt_id t).neg.exp.mul
    ((((hasDerivAt_id t).const_add 1).mul ha).sub (hl.const_mul (e/2)))
  have hir : arctan (e/t) = π/2 - arctan (t/e) := by
    simpa using arctan_inv_of_pos (div_pos ht he)
  convert hd using 1 <;> try rfl
  · unfold kernel part remainder
    simp [Function.comp_apply,id_eq,hir,Pi.pow_apply]
    have h1 : 1+(t/e)^2 ≠ 0 := by positivity
    field_simp [h0,h1,he.ne']
    ring

private lemma decomp {e : ℝ} (he : 0<e) (he1 : e≤1) :
    value e = π/2 + e*log e + e*(∫ t in Ioi (0:ℝ), remainder e t) := by
  have partInt : IntegrableOn (part e) (Ioi 0) :=
    (tint.const_mul (π/2)).add ((rem_int he he1).const_mul e)
  have dInt := (kern_int he).sub partInt
  have deriv := fun t (ht : t ∈ Ioi (0:ℝ)) => deriv_prim he ht
  have align (t : ℝ) (ht : 0<t) :
      primitive e t = exp (-t)*arctan (t/e) + part e t := by
    have hir : arctan (e/t) = π/2 - arctan (t/e) := by
      simpa using arctan_inv_of_pos (div_pos ht he)
    unfold primitive part remainder
    rw [hir]
    field_simp
    ring
  have ai : IntegrableOn (fun t : ℝ => exp (-t)*arctan (t/e)) (Ioi 0) := by
    refine (exint.mul_const (π/2)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),
      abs_of_nonneg (arctan_nonneg.mpr (div_nonneg (le_of_lt ht) he.le))]
    exact mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two _).le (exp_pos _).le
  have fi : IntegrableOn (primitive e) (Ioi 0) := by
    refine (ai.add partInt).congr ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (align t ht).symm
  have hcont : Continuous (primitive e) := by
    unfold primitive
    fun_prop (disch := intro x; positivity)
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousAt.continuousWithinAt
    deriv dInt (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi deriv dInt fi)
  change (∫ t in Ioi (0:ℝ), kernel e t - part e t) = _ at hFTC
  rw [integral_sub (kern_int he) partInt] at hFTC
  simp only [part,integral_add (tint.const_mul _) ((rem_int he he1).const_mul _),
    integral_const_mul,moment,primitive,neg_zero,exp_zero,zero_div,arctan_zero,
    mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,log_pow] at hFTC
  change (∫ t in Ioi (0:ℝ), kernel e t) = _
  linarith

private lemma rem_lim : Tendsto (fun e => ∫ t in Ioi (0:ℝ), remainder e t) (𝓝[>] 0)
    (𝓝 (eulerMascheroniConstant-1)) := by
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun e => remainder e t)
      (𝓝[>] 0) (𝓝 (exp (-t)*(-1-log t))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have hp : 0<t := ht
    have he : Tendsto (fun e : ℝ => e/t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x:=𝓝 (0:ℝ)))).div_const t
    have hr := (continuousAt_dslope_same.mpr (differentiableAt_arctan 0)).tendsto.comp he
    have heq : (fun e : ℝ => dslope arctan 0 (e/t)) =ᶠ[𝓝[>] 0]
        (fun e => t/e*arctan (e/t)) := by
      filter_upwards [self_mem_nhdsWithin] with e he
      rw [dslope_of_ne _ (div_ne_zero he.ne' hp.ne')]
      simp [slope_def_field,div_eq_mul_inv]; ring
    have hr' : Tendsto (fun e : ℝ => t/e*arctan (e/t)) (𝓝[>] 0) (𝓝 1) := by
      simpa [dslope_same,(hasDerivAt_arctan 0).deriv] using hr.congr' heq
    have hl : ContinuousAt (fun e : ℝ => log (t^2+e^2)/2) 0 := by fun_prop (disch := positivity)
    have hh := tendsto_const_nhds (x:=exp (-t)) |>.mul (hr'.neg.sub hl.continuousWithinAt)
    simpa [remainder,log_pow,neg_mul] using hh
  have h := tendsto_integral_filter_of_dominated_convergence (F:=fun e t => remainder e t)
    (μ:=volume.restrict (Ioi (0:ℝ))) bound
    (.of_forall fun _ => Measurable.aestronglyMeasurable (by unfold remainder; fun_prop))
    (by filter_upwards [self_mem_nhdsWithin,
          (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
          with e he h1
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
        exact rem_bound he h1.le ht)
    major hlim
  have ev : (∫ t in Ioi (0:ℝ), exp (-t)*(-1-log t)) = eulerMascheroniConstant-1 := by
    simp_rw [mul_sub,mul_neg,mul_one]
    rw [integral_sub (μ:=volume.restrict (Ioi (0:ℝ))) (f:=fun t : ℝ => -exp (-t)) (g:=fun t : ℝ => exp (-t)*log t) exint.neg logint,integral_neg,integral_exp_neg_Ioi_zero,logmoment]
    ring
  rwa [ev] at h

theorem OMA.solution : type_of% @OMA.S_mo_461982.main := by
  refine ⟨fun e he => ⟨rem_int he.1 he.2,decomp he.1 he.2⟩,?_⟩
  apply rem_lim.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with e he h1
  rw [decomp he h1.le]
  field_simp [show e ≠ 0 from ne_of_gt he]
  ring
