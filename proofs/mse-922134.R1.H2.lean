import OMAReductions.R_mse_922134_R1

open Filter Topology Set Real Asymptotics

private noncomputable def logGamma := Real.log ∘ Real.Gamma

private lemma diffLogGamma {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ logGamma x := by
  exact (Real.differentiableOn_Gamma_Ioi.differentiableAt (Ioi_mem_nhds hx)).log
    (Real.Gamma_pos_of_pos hx).ne'

private lemma gammaStep {x : ℝ} (hx : 0 < x) : logGamma (x+1) = log x + logGamma x := by
  simp [logGamma, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']

private lemma logGammaError {x : ℝ} (hx : 2 ≤ x) :
    |logGamma x - x * log x| ≤ 3 * x := by
  let e := fun t : ℝ => logGamma t - t * log t
  have de {t : ℝ} (ht : 0 < t) : HasDerivAt e (deriv logGamma t - (log t + 1)) t := by
    have hp : HasDerivAt (fun z : ℝ => z * log z) (log t + 1) t := by
      simpa [id_eq, ht.ne', Pi.mul_def] using (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
    exact (diffLogGamma ht).hasDerivAt.sub hp
  have bound (t : ℝ) (ht : t ∈ Ici (2 : ℝ)) : ‖deriv e t‖ ≤ 2 := by
    change 2 ≤ t at ht
    have h : 0 < t := by linarith
    have h' : 0 < t-1 := by linarith
    have upper := Real.convexOn_log_Gamma.deriv_le_slope (show t ∈ Ioi (0:ℝ) from h)
      (show t+1 ∈ Ioi (0:ℝ) from by change 0 < t+1; linarith) (by linarith) (diffLogGamma h)
    have lower := Real.convexOn_log_Gamma.slope_le_deriv (show t-1 ∈ Ioi (0:ℝ) from h')
      (show t ∈ Ioi (0:ℝ) from h) (by linarith) (diffLogGamma h)
    change deriv logGamma t ≤ slope logGamma t (t+1) at upper
    change slope logGamma (t-1) t ≤ deriv logGamma t at lower
    simp [slope_def_field, gammaStep h] at upper
    have hr := gammaStep h'
    rw [sub_add_cancel] at hr
    have hs : t-(t-1) = 1 := by ring
    simp [slope_def_field, hs] at lower
    have hlog := Real.log_le_log (by positivity : 0 < t/2) (show t/2 ≤ t-1 by linarith)
    rw [Real.log_div h.ne' (by norm_num)] at hlog
    rw [(de h).deriv, Real.norm_eq_abs, abs_le]
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    constructor <;> linarith
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := e) (fun t (ht : t ∈ Ici (2:ℝ)) => (de (by have : 2 ≤ t := ht; linarith)).differentiableAt)
    bound (convex_Ici _) (show (2:ℝ) ∈ Ici 2 from (le_refl (2:ℝ))) (show x ∈ Ici (2:ℝ) from hx)
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hn := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx), e] at hm
  have hbase : logGamma 2 = 0 := by simp [logGamma]
  rw [hbase, abs_le] at hm
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

theorem OMA.solution : OMA.R_mse_922134_R1.H2 := by
  let mainTerm := fun x : ℝ => x * log x
  have hm : Tendsto mainTerm atTop atTop := tendsto_id.atTop_mul_atTop₀ Real.tendsto_log_atTop
  have he : logGamma ~[atTop] mainTerm := by
    apply IsLittleO.isEquivalent
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [eventually_ge_atTop (2:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (3/ε)] with x hx hl
    have hp : 0 ≤ x := by linarith
    have hlog : 0 ≤ log x := Real.log_nonneg (by linarith)
    have h := (div_le_iff₀ hε).mp hl
    change ‖logGamma x - x * log x‖ ≤ ε * ‖x * log x‖
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hp hlog)]
    exact (logGammaError hx).trans (by nlinarith [mul_nonneg hp (show 0 ≤ ε * log x - 3 by linarith)])
  have hg := he.symm.tendsto_atTop hm
  let y := fun x : ℝ => (⌊logGamma x⌋₊ : ℝ) + 2
  have hfloor : (fun x : ℝ => (⌊logGamma x⌋₊ : ℝ)) ~[atTop] logGamma :=
    (isEquivalent_nat_floor (R := ℝ)).comp_tendsto hg
  have hf : (fun x : ℝ => (⌊logGamma x⌋₊ : ℝ)) ~[atTop] mainTerm :=
    hfloor.trans he
  have hy : y ~[atTop] mainTerm := hf.add_isLittleO (isLittleO_const_left.mpr (Or.inr
    (tendsto_norm_atTop_atTop.comp hm)))
  have hlogs : (fun x : ℝ => log (mainTerm x)) ~[atTop] Real.log := by
    have hll := Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
    have hsum : (fun x : ℝ => log x + log (log x)) ~[atTop] Real.log :=
      IsEquivalent.refl.add_isLittleO hll
    apply hsum.congr_left
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (Real.log_mul (by linarith) (Real.log_pos hx).ne').symm
  have hquot := hy.div ((hy.log hm).trans hlogs)
  have hresult : (fun x => y x / log (y x)) ~[atTop] (fun x : ℝ => x) := by
    apply hquot.congr_right
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact mul_div_cancel_right₀ x (Real.log_pos hx).ne'
  exact ⟨tendsto_nat_floor_atTop.comp hg, (isEquivalent_iff_tendsto_one
    (eventually_ne_atTop (0:ℝ))).mp hresult⟩
