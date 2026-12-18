import OMAStatements.S_mo_432348

open OMA.S_mo_432348 Set MeasureTheory Filter
open scoped Topology

namespace OMA.P_mo_432348

noncomputable def f (t : ℝ) : ℝ := (1 / 24 : ℝ) * Real.exp (-t ^ (1 / 4 : ℝ))

noncomputable def g (t : ℝ) : ℝ :=
  (1 / 24 : ℝ) * Real.exp (-t ^ (1 / 4 : ℝ)) * (1 + Real.sin (t ^ (1 / 4 : ℝ)))

noncomputable def z0 : ℂ := 1 - Complex.I

lemma z0_ne_zero : z0 ≠ 0 := by
  intro h
  have := congr_arg Complex.re h
  simp [z0] at this

lemma norm_cexp_neg_z0 (u : ℝ) : ‖Complex.exp (-z0 * (u : ℂ))‖ = Real.exp (-u) := by
  rw [Complex.norm_exp]
  congr 1
  simp [z0]

lemma integrableOn_complex_moment (n : ℕ) :
    IntegrableOn (fun u : ℝ => (u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))) (Ioi 0) := by
  have hG : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ ((n : ℝ) + 1 - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by positivity)
  refine hG.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.pow n).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu0.le, norm_cexp_neg_z0,
      add_sub_cancel_right, Real.rpow_natCast, mul_comm]

lemma tendsto_complex_moment (n : ℕ) :
    Tendsto (fun u : ℝ => (u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine h.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le, norm_cexp_neg_z0]

lemma integral_complex_moment (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ)) =
      (n.factorial : ℂ) / z0 ^ (n + 1) := by
  induction n with
  | zero =>
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -z0⁻¹ * Complex.exp (-z0 * (x : ℂ)))
          ((u : ℂ) ^ 0 * Complex.exp (-z0 * (u : ℂ))) u := by
      intro u _
      have h1 : HasDerivAt (fun w : ℂ => -z0⁻¹ * Complex.exp (-z0 * w))
          ((u : ℂ) ^ 0 * Complex.exp (-z0 * (u : ℂ))) (u : ℂ) := by
        have h2 := (((hasDerivAt_id (u : ℂ)).const_mul (-z0)).cexp).const_mul (-z0⁻¹)
        refine h2.congr_deriv ?_
        have hcancel : -z0⁻¹ * -z0 = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ z0_ne_zero]
        calc -z0⁻¹ * (Complex.exp (-z0 * (u : ℂ)) * (-z0 * 1))
            = Complex.exp (-z0 * (u : ℂ)) * (-z0⁻¹ * -z0) := by ring
          _ = Complex.exp (-z0 * (u : ℂ)) * 1 := by rw [hcancel]
          _ = (u : ℂ) ^ 0 * Complex.exp (-z0 * (u : ℂ)) := by simp
      exact h1.comp_ofReal
    have htend : Tendsto (fun x : ℝ => -z0⁻¹ * Complex.exp (-z0 * (x : ℂ))) atTop (𝓝 0) := by
      simpa using (tendsto_complex_moment 0).const_mul (-z0⁻¹)
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_complex_moment 0) htend
    simpa [z0_ne_zero] using hint
  | succ n ih =>
    have hderiv : ∀ u ∈ Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -z0⁻¹ * ((x : ℂ) ^ (n + 1) * Complex.exp (-z0 * (x : ℂ))))
          ((u : ℂ) ^ (n + 1) * Complex.exp (-z0 * (u : ℂ)) -
            (((n + 1 : ℂ) / z0) * ((u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))))) u := by
      intro u _
      have h1 : HasDerivAt (fun w : ℂ => -z0⁻¹ * (w ^ (n + 1) * Complex.exp (-z0 * w)))
          ((u : ℂ) ^ (n + 1) * Complex.exp (-z0 * (u : ℂ)) -
            (((n + 1 : ℂ) / z0) * ((u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))))) (u : ℂ) := by
        have hp : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * (u : ℂ) ^ n) (u : ℂ) :=
          hasDerivAt_pow (n + 1) (u : ℂ)
        have he : HasDerivAt (fun w : ℂ => Complex.exp (-z0 * w))
            (Complex.exp (-z0 * (u : ℂ)) * (-z0)) (u : ℂ) := by
          simpa using ((hasDerivAt_id (u : ℂ)).const_mul (-z0)).cexp
        have hmul := (hp.mul he).const_mul (-z0⁻¹)
        refine hmul.congr_deriv ?_
        have hcancel : -z0⁻¹ * -z0 = 1 := by rw [neg_mul_neg, inv_mul_cancel₀ z0_ne_zero]
        calc -z0⁻¹ * ((((n + 1 : ℕ) : ℂ) * (u : ℂ) ^ n) * Complex.exp (-z0 * (u : ℂ)) +
              (u : ℂ) ^ (n + 1) * (Complex.exp (-z0 * (u : ℂ)) * -z0))
            = (u : ℂ) ^ (n + 1) * Complex.exp (-z0 * (u : ℂ)) * (-z0⁻¹ * -z0) -
              ((n + 1 : ℂ) * z0⁻¹) * ((u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))) := by
                push_cast
                ring
          _ = (u : ℂ) ^ (n + 1) * Complex.exp (-z0 * (u : ℂ)) -
              ((n + 1 : ℂ) / z0) * ((u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))) := by
                rw [hcancel, mul_one, div_eq_mul_inv]
      exact h1.comp_ofReal
    have htend : Tendsto (fun x : ℝ => -z0⁻¹ * ((x : ℂ) ^ (n + 1) * Complex.exp (-z0 * (x : ℂ))))
        atTop (𝓝 0) := by
      simpa using (tendsto_complex_moment (n + 1)).const_mul (-z0⁻¹)
    have hsub_int : IntegrableOn
        (fun u : ℝ => (u : ℂ) ^ (n + 1) * Complex.exp (-z0 * (u : ℂ)) -
          (((n + 1 : ℂ) / z0) * ((u : ℂ) ^ n * Complex.exp (-z0 * (u : ℂ))))) (Ioi 0) :=
      (integrableOn_complex_moment (n + 1)).sub
        ((integrableOn_complex_moment n).const_mul ((n + 1 : ℂ) / z0))
    have h0 := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hsub_int htend
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero n), zero_mul, mul_zero,
      sub_self] at h0
    rw [integral_sub (integrableOn_complex_moment (n + 1))
        ((integrableOn_complex_moment n).const_mul _),
      integral_const_mul, sub_eq_zero] at h0
    rw [h0, ih]
    have hz := z0_ne_zero
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma z0_pow_four : z0 ^ 4 = (-4 : ℂ) := by
  simp only [z0]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma integral_u_pow_exp_sin_zero (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), u ^ (4 * k + 3) * Real.exp (-u) * Real.sin u = 0 := by
  have him : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (4 * k + 3) * Complex.exp (-z0 * (u : ℂ))).im =
      ∫ u in Ioi (0 : ℝ), ((u : ℂ) ^ (4 * k + 3) * Complex.exp (-z0 * (u : ℂ))).im := by
    exact (Complex.imCLM.integral_comp_comm (integrableOn_complex_moment (4 * k + 3))).symm
  have hcongr : ∫ u in Ioi (0 : ℝ), u ^ (4 * k + 3) * Real.exp (-u) * Real.sin u =
      ∫ u in Ioi (0 : ℝ), ((u : ℂ) ^ (4 * k + 3) * Complex.exp (-z0 * (u : ℂ))).im := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    have hexp : -z0 * (u : ℂ) = ((-u : ℝ) : ℂ) + (u : ℂ) * Complex.I := by
      simp [z0]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_pow]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hcongr, ← him, integral_complex_moment (4 * k + 3)]
  have hpow : z0 ^ (4 * k + 3 + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    have heq : 4 * k + 3 + 1 = 4 * (k + 1) := by ring
    rw [heq, pow_mul, z0_pow_four]
    push_cast
    rfl
  rw [hpow]
  have hreal : (((4 * k + 3).factorial : ℂ) / (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ)) =
      ((((4 * k + 3).factorial : ℝ) / (-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im]

lemma integral_t_pow_f_sin_zero (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ)) = 0 := by
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ => t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ))) (p := 4) (by norm_num)
  rw [← hsub]
  have hcongr :
      ∫ u in Ioi (0 : ℝ), (4 * u ^ (4 - 1 : ℝ)) •
        ((u ^ (4 : ℝ)) ^ k * f (u ^ (4 : ℝ)) * Real.sin ((u ^ (4 : ℝ)) ^ (1 / 4 : ℝ))) =
      ∫ u in Ioi (0 : ℝ), (1 / 6 : ℝ) * (u ^ (4 * k + 3) * Real.exp (-u) * Real.sin u) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    have hr1 : (u ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = u := by
      rw [← Real.rpow_mul hu0.le]
      norm_num
    have hr2 : (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have hr3 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    simp only [smul_eq_mul, f]
    rw [hr1, hr2, hr3, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul, pow_add]
    push_cast
    ring
  rw [hcongr, integral_const_mul, integral_u_pow_exp_sin_zero k, mul_zero]

lemma integrableOn_t_pow_f (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * f t) (Ioi 0) := by
  have ha : (· ^ (4 : ℝ)) '' (Ioi (0 : ℝ)) = Ioi (0 : ℝ) := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Real.rpow_pos_of_pos hy 4
    · intro hx
      refine ⟨x ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hx _, ?_⟩
      rw [← Real.rpow_mul (le_of_lt hx)]
      norm_num
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f := fun u : ℝ => u ^ (4 : ℝ)) (f' := fun u : ℝ => (4 : ℝ) * u ^ (4 - 1 : ℝ))
    (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn (by norm_num : (4 : ℝ) ≠ 0)).mono (Ioi_subset_Ici le_rfl))
    (fun t : ℝ => t ^ k * f t)
  rw [ha] at hiff
  rw [hiff]
  have hG : IntegrableOn (fun u : ℝ => (1 / 6 : ℝ) * (Real.exp (-u) * u ^ ((4 * k + 4 : ℝ) - 1)))
      (Ioi 0) :=
    (Real.GammaIntegral_convergent (s := (4 * k + 4 : ℝ)) (by positivity)).const_mul (1 / 6)
  refine hG.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  have hr1 : (u ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = u := by
    rw [← Real.rpow_mul hu0.le]
    norm_num
  have hr2 : (4 - 1 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  have hr3 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  have hr4 : ((4 * k + 4 : ℝ) - 1) = ((4 * k + 3 : ℕ) : ℝ) := by push_cast; ring
  rw [smul_eq_mul, abs_of_pos (by positivity)]
  simp only [f]
  rw [hr1, hr4, hr2, hr3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
    ← pow_mul, pow_add]
  push_cast
  ring

lemma integrableOn_t_pow_f_sin (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ))) (Ioi 0) := by
  refine (integrableOn_t_pow_f k).mono' ?_ ?_
  · have hmeas : ContinuousOn (fun t : ℝ => t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ))) (Ioi 0) := by
      have hr : ContinuousOn (fun t : ℝ => t ^ (1 / 4 : ℝ)) (Ioi 0) :=
        continuousOn_id.rpow_const (fun _ _ => Or.inr (by norm_num))
      exact ((continuousOn_id.pow k).mul
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hr.neg))).mul
        (Real.continuous_sin.comp_continuousOn hr)
    exact hmeas.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hfpos : 0 ≤ t ^ k * f t := by
      unfold f
      positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfpos]
    exact mul_le_of_le_one_right hfpos (Real.abs_sin_le_one _)

lemma integral_f_eq_one : ∫ t in Ioi (0 : ℝ), f t = 1 := by
  unfold f
  rw [integral_const_mul, integral_exp_neg_rpow (p := (1 / 4 : ℝ)) (by norm_num)]
  have h5 : 1 / (1 / 4 : ℝ) + 1 = ((4 : ℕ) + 1 : ℝ) := by norm_num
  rw [h5, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

lemma density_f : density f := by
  refine ⟨?_, integral_f_eq_one, integrableOn_t_pow_f⟩
  intro t _
  unfold f
  positivity

lemma integrableOn_t_pow_g (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * g t) (Ioi 0) := by
  have h := (integrableOn_t_pow_f k).add (integrableOn_t_pow_f_sin k)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, f, g]
  ring

lemma mom_f_eq_mom_g (k : ℕ) : mom f k = mom g k := by
  unfold mom
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ k * g t =
      ∫ t in Ioi (0 : ℝ), (t ^ k * f t + t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    unfold f g
    ring
  rw [hcongr, integral_add (integrableOn_t_pow_f k) (integrableOn_t_pow_f_sin k),
    integral_t_pow_f_sin_zero k, add_zero]

lemma density_g : density g := by
  refine ⟨?_, ?_, integrableOn_t_pow_g⟩
  · intro t _
    unfold g
    have h1 : 0 ≤ 1 + Real.sin (t ^ (1 / 4 : ℝ)) := by
      linarith [Real.neg_one_le_sin (t ^ (1 / 4 : ℝ))]
    positivity
  · have h0 := mom_f_eq_mom_g 0
    simp only [mom, pow_zero, one_mul] at h0
    rw [← h0, integral_f_eq_one]

lemma event_f_lt_event_g (k : ℕ) : event f k < event g k := by
  unfold event
  have hr : Continuous (fun t : ℝ => t ^ (1 / 4 : ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  have hcf : Continuous (fun t : ℝ => t ^ k * f t * (1 - t)) :=
    ((continuous_id.pow k).mul (continuous_const.mul (Real.continuous_exp.comp hr.neg))).mul
      (continuous_const.sub continuous_id)
  have hcg : Continuous (fun t : ℝ => t ^ k * g t * (1 - t)) :=
    ((continuous_id.pow k).mul
      ((continuous_const.mul (Real.continuous_exp.comp hr.neg)).mul
        (continuous_const.add (Real.continuous_sin.comp hr)))).mul
      (continuous_const.sub continuous_id)
  have hif : IntervalIntegrable (fun t : ℝ => t ^ k * f t * (1 - t)) volume 0 1 :=
    hcf.intervalIntegrable 0 1
  have hig : IntervalIntegrable (fun t : ℝ => t ^ k * g t * (1 - t)) volume 0 1 :=
    hcg.intervalIntegrable 0 1
  rw [← sub_pos, ← intervalIntegral.integral_sub hig hif]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hig.sub hif) ?_ zero_lt_one
  intro t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hdiff : t ^ k * g t * (1 - t) - t ^ k * f t * (1 - t) =
      t ^ k * f t * Real.sin (t ^ (1 / 4 : ℝ)) * (1 - t) := by
    unfold f g
    ring
  rw [hdiff]
  have hsin : 0 < Real.sin (t ^ (1 / 4 : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (Real.rpow_pos_of_pos ht0 _) ?_
    have hlt1 : t ^ (1 / 4 : ℝ) < 1 := by
      calc t ^ (1 / 4 : ℝ) < (1 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_lt_rpow ht0.le ht1 (by norm_num)
        _ = 1 := Real.one_rpow _
    linarith [Real.pi_gt_three]
  have hfpos : 0 < f t := by
    unfold f
    positivity
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  positivity

end OMA.P_mo_432348

theorem OMA.solution : type_of% @OMA.S_mo_432348.main :=
  ⟨OMA.P_mo_432348.f, OMA.P_mo_432348.g,
    OMA.P_mo_432348.density_f, OMA.P_mo_432348.density_g,
    OMA.P_mo_432348.mom_f_eq_mom_g, OMA.P_mo_432348.event_f_lt_event_g⟩
