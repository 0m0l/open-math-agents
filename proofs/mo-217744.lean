import OMAStatements.S_mo_217744

namespace OMA.P_mo_217744

open OMA.S_mo_217744 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

private noncomputable def kernel (a t u : ℝ) : ℝ :=
  u^(a-1) * exp (-u-t^2/(4*u))

private lemma transform {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    charFun (studentLaw ν) t =
    ((1 / Gamma (ν/2) * ∫ u in Ioi 0, kernel (ν/2) t u : ℝ) : ℂ) := by
  let a := ν/2
  have ha : 0 < a := by dsimp [a]; positivity
  let := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1)
  let q (u : ℝ) := t / sqrt (2*u)
  let χ (p : ℝ × ℝ) := Complex.exp (((q p.1 * p.2 : ℝ) : ℂ) * Complex.I)
  have hi : Integrable χ ((gammaMeasure a 1).prod (gaussianReal 0 1)) := by
    apply (integrable_const (1 : ℝ)).mono'
    · dsimp [χ,q]; fun_prop
    · exact ae_of_all _ fun p => (Complex.norm_exp_ofReal_mul_I _).le
  have hcond (u : ℝ) : (∫ z, χ (u,z) ∂gaussianReal 0 1) =
      ((exp (-(q u)^2/2) : ℝ) : ℂ) := by
    have h := charFun_gaussianReal (μ := 0) (v := 1) (q u)
    rw [charFun_apply_real] at h
    simpa [χ, Complex.ofReal_exp, neg_div] using h
  rw [charFun_apply_real, studentLaw, integral_map (by fun_prop) (by fun_prop)]
  calc
    _ = ∫ p, χ p ∂(gammaMeasure a 1).prod (gaussianReal 0 1) := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      dsimp [χ,q]
      push_cast
      ring_nf
    _ = ∫ u, ((exp (-(q u)^2/2) : ℝ) : ℂ) ∂gammaMeasure a 1 := by
      rw [integral_prod χ hi]
      exact integral_congr_ae (ae_of_all _ hcond)
    _ = _ := by
      rw [show (∫ u, ((exp (-(q u)^2/2) : ℝ) : ℂ) ∂gammaMeasure a 1) =
        ((∫ u, exp (-(q u)^2/2) ∂gammaMeasure a 1 : ℝ) : ℂ) from integral_ofReal (𝕜 := ℂ) (f := fun u => exp (-(q u)^2/2))]
      congr 1
      change (∫ u, exp (-(q u)^2/2) ∂volume.withDensity (gammaPDF a 1)) = _
      rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF a 1) (by unfold gammaPDF; fun_prop)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun u => exp (-(q u)^2/2))]
      simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha zero_lt_one _),
        smul_eq_mul]
      rw [← integral_const_mul, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      by_cases h : 0 ≤ u
      · rw [indicator_of_mem (show u ∈ Ici (0:ℝ) from h)]
        have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*u)
        have he : -(q u)^2/2 = -t^2/(4*u) := by
          simp only [q, div_pow, hs]; ring
        change gammaPDFReal a 1 u * exp (-(q u)^2/2) = _
        rw [he]
        simp [gammaPDFReal, h, kernel, sub_eq_add_neg, exp_add, neg_div, a]
        <;> ring
      · simp [gammaPDFReal, h, Set.mem_Ici]

private lemma bounds {a t : ℝ} (ha : 0 < a) (ht : 1 ≤ t) :
    exp (-5*t) ≤ ∫ u in Ioi 0, kernel a t u ∧
    (∫ u in Ioi 0, kernel a t u) ≤ exp (-t/2) * ((2:ℝ)^a * Gamma a) := by
  let g (u : ℝ) := u^(a-1) * exp (-((1/2:ℝ)*u))
  have hg : IntegrableOn g (Ioi 0) := by
    simpa [g, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := a-1) (p := 1) (b := 1/2)
        (by linarith) one_pos (by norm_num))
  have hnon (u : ℝ) (hu : 0 < u) : 0 ≤ kernel a t u := by unfold kernel; positivity
  have hupper (u : ℝ) (hu : 0 < u) : kernel a t u ≤ exp (-t/2) * g u := by
    have h : -u - t^2/(4*u) ≤ -t/2 - (1/2)*u := by
      have h' : (t/2 - u/2) ≤ t^2/(4*u) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith [sq_nonneg (t-u), sq_nonneg u]
      linarith
    calc
      _ ≤ u^(a-1) * exp (-t/2 - (1/2)*u) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) (rpow_nonneg hu.le _)
      _ = _ := by rw [sub_eq_add_neg (-t/2), exp_add]; dsimp [g]; ring
  have hk : IntegrableOn (kernel a t) (Ioi 0) := by
    apply (hg.const_mul (exp (-t/2))).mono'
    · unfold kernel; fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      simpa [Real.norm_eq_abs, abs_of_nonneg (hnon u hu)] using hupper u hu
  constructor
  · have hsub : Icc t (t+1) ⊆ Ioi (0:ℝ) := fun u hu => lt_of_lt_of_le (by linarith) hu.1
    have hh : (∫ u in Icc t (t+1), exp (-5*t)) ≤ ∫ u in Icc t (t+1), kernel a t u := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) (hk.mono_set hsub) measurableSet_Icc
      intro u hu
      have h1 : 1 ≤ u := ht.trans hu.1
      have h2 : 0 < u := by linarith
      have h3 : exp (-u) ≤ u^(a-1) := by
        calc
          _ = (exp u)⁻¹ := exp_neg _
          _ ≤ u⁻¹ := inv_anti₀ h2 (by linarith [add_one_le_exp u])
          _ = u^(-1:ℝ) := (rpow_neg_one _).symm
          _ ≤ _ := rpow_le_rpow_of_exponent_le h1 (by linarith)
      have h4 : t^2/(4*u) ≤ t := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr hu.1)]
      calc
        exp (-5*t) ≤ exp (-u + (-u-t^2/(4*u))) := exp_le_exp.mpr (by linarith [hu.2])
        _ = exp (-u) * exp (-u-t^2/(4*u)) := exp_add ..
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    have hm := setIntegral_mono_set hk
      ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun u hu => hnon u hu)
      (Filter.Eventually.of_forall hsub)
    simpa [setIntegral_const, Measure.real, Real.volume_Icc] using hh.trans hm
  · calc
      _ ≤ ∫ u in Ioi 0, exp (-t/2) * g u :=
        setIntegral_mono_on hk (hg.const_mul _) measurableSet_Ioi hupper
      _ = _ := by
        rw [integral_const_mul]
        dsimp [g]
        rw [integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num)]
        norm_num

private lemma growth {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ t : ℝ in atTop, t/4 ≤ exponent ν t ∧ exponent ν t ≤ 6*t := by
  let a := ν/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hΓ := Gamma_pos_of_pos ha
  have hp : 0 < (2:ℝ)^a := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*log ((2:ℝ)^a)),
    eventually_ge_atTop (log (Gamma a))] with t ht ht' ht''
  let J := ∫ u in Ioi 0, kernel a t u
  obtain ⟨hl,hu⟩ := bounds ha ht
  have hj : 0 < J := (exp_pos _).trans_le hl
  have hφ : 0 < 1/Gamma a * J := by positivity
  have hid : exponent ν t = -log (1/Gamma a * J) := by
    rw [exponent, transform hν]
    change -log ‖((1 / Gamma a * J : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ]
  rw [hid]
  constructor
  · have hh : 1/Gamma a * J ≤ exp (-t/2) * (2:ℝ)^a := by
      calc
        _ ≤ 1/Gamma a * (exp (-t/2) * ((2:ℝ)^a * Gamma a)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by field_simp
    have hh' := log_le_log hφ hh
    rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hh'
    linarith
  · have hh := log_le_log (exp_pos _) hl
    rw [log_exp] at hh
    rw [log_mul (by positivity) hj.ne', log_div one_ne_zero hΓ.ne', log_one]
    change -5*t ≤ log J at hh
    linarith

end OMA.P_mo_217744

open OMA.S_mo_217744 OMA.P_mo_217744 Filter Set Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_217744.main := by
  intro ν hν
  suffices {p : ℝ | 0 < p ∧ Tendsto (fun t : ℝ => exponent ν t / t^p)
      atTop (𝓝 0)} = Ioi 1 by rw [this, csInf_Ioi]
  ext p
  change (0 < p ∧ _) ↔ 1 < p
  constructor
  · rintro ⟨_,h⟩
    by_contra! hp
    obtain ⟨t, ht, hg, hl⟩ := (eventually_ge_atTop (1:ℝ) |>.and
      ((growth hν).and (h.eventually_lt_const (by norm_num : (0:ℝ)<1/4)))).exists
    have hpow : t^p ≤ t := by
      simpa using Real.rpow_le_rpow_of_exponent_le ht hp
    have hp' : 0 < t^p := rpow_pos_of_pos (by linarith) _
    have hl' := (div_lt_iff₀ hp').mp hl
    linarith [hg.1]
  · intro hp
    refine ⟨by linarith, ?_⟩
    have hlim : Tendsto (fun t : ℝ => 6 * t^(1-p)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (6:ℝ))).mul
        (tendsto_rpow_neg_atTop (sub_pos.mpr hp))
      simpa [neg_sub] using h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      tendsto_const_nhds hlim
    · filter_upwards [eventually_ge_atTop (1:ℝ), growth hν] with t ht hg
      exact div_nonneg (by linarith [hg.1]) (rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_ge_atTop (1:ℝ), growth hν] with t ht hg
      rw [rpow_sub (by linarith), rpow_one]
      calc
        _ ≤ (6*t)/t^p := div_le_div_of_nonneg_right hg.2 (rpow_nonneg (by linarith) _)
        _ = _ := by ring

