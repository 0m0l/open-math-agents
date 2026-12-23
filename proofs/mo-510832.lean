import OMAStatements.S_mo_510832

namespace OMA.Mo510832

open MeasureTheory Filter
open scoped Topology

private theorem sqrt_exp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) = Complex.exp ((Real.log x : ℂ) * (1 / 2)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  push_cast
  rfl

private theorem cpow_exp {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = Complex.exp ((Real.log x : ℂ) * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]

private theorem normalization (x γ : ℝ) (hx : 0 < x) :
    (x : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (γ : ℂ)) / (Real.sqrt x : ℂ) =
      Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ)) := by
  rw [cpow_exp hx, sqrt_exp hx, mul_add, Complex.exp_add]
  rw [show (Real.log x : ℂ) * (Complex.I * (γ : ℂ)) =
    Complex.I * (γ : ℂ) * (Real.log x : ℂ) by ring]
  exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)

private theorem mode_norm (α γ u : ℝ) :
    ‖OMA.S_mo_510832.critMode α γ u‖ = Real.exp ((1 / 2 - α) * u) := by
  rw [OMA.S_mo_510832.critMode, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.add_re]

private theorem mode_unique (α γ : ℝ) :
    ((∀ u : ℝ, ‖OMA.S_mo_510832.critMode α γ u‖ = 1) ↔ α = 1 / 2) ∧
    ((∃ M : ℝ, ∀ u : ℝ, ‖OMA.S_mo_510832.critMode α γ u‖ ≤ M) ↔ α = 1 / 2) := by
  simp only [mode_norm]
  constructor
  · constructor
    · intro h
      have hh : Real.exp (1 / 2 - α) = Real.exp 0 := by
        simpa only [mul_one, Real.exp_zero] using h 1
      have := Real.exp_strictMono.injective hh
      linarith
    · rintro rfl u
      simp
  · constructor
    · rintro ⟨M, hM⟩
      by_contra hn
      have hc : (1 / 2 - α : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      have hm : 0 < M + 1 := by linarith [hM 0, Real.exp_pos ((1 / 2 - α) * 0)]
      have hh := hM (Real.log (M + 1) / (1 / 2 - α))
      rw [mul_div_cancel₀ _ hc, Real.exp_log hm] at hh
      linarith
    · rintro rfl
      exact ⟨1, fun u => by simp⟩

private theorem euler (x γ : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * (γ : ℂ) * (Real.log y : ℂ)))
      (Complex.I * (γ : ℂ) / (x : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (Real.log x : ℂ))) x := by
  have h := (Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul (Complex.I * (γ : ℂ))
  convert h.cexp using 1
  push_cast
  ring

private theorem positive_on {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.uIcc a b) : 0 < x := by
  rcases Set.mem_uIcc.mp hx with h | h
  · exact ha.trans_le h.1
  · exact hb.trans_le h.1

private theorem exp_subst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {F : ℝ → E}
    (hF : ContinuousOn F (Set.uIcc a b)) :
    (∫ u in Real.log a..Real.log b, Real.exp u • F (Real.exp u)) =
      ∫ x in a..b, F x := by
  have hm : Set.MapsTo Real.exp (Set.uIcc (Real.log a) (Real.log b)) (Set.uIcc a b) := by
    simpa only [Real.exp_log ha, Real.exp_log hb] using
      Real.exp_strictMono.monotone.mapsTo_uIcc (a := Real.log a) (b := Real.log b)
  simpa only [Real.exp_log ha, Real.exp_log hb, Function.comp_apply] using
    (intervalIntegral.integral_deriv_smul_comp' (f := Real.exp) (f' := Real.exp)
      (g := F) (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
      (hF.mono hm.image_subset))

private theorem haar (f : ℝ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    (∫ u in Real.log a..Real.log b, f (Real.exp u)) = ∫ x in a..b, f x / x := by
  have h := exp_subst ha hb
    (hf.div continuousOn_id (fun x hx => (positive_on ha hb hx).ne'))
  refine Eq.trans (intervalIntegral.integral_congr ?_) h
  intro u _
  change f (Real.exp u) = Real.exp u * (f (Real.exp u) / Real.exp u)
  field_simp [Real.exp_ne_zero]

private theorem mellin (g : ℝ → ℂ) (t a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hg : ContinuousOn g (Set.uIcc a b)) :
    (∫ u in Real.log a..Real.log b,
      g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) =
    ∫ x in a..b, g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) / (x : ℂ) := by
  let z : ℂ := -(1 / 2 : ℂ) - Complex.I * (t : ℂ)
  have hc : ContinuousOn (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * z)) (Set.uIcc a b) := by
    intro x hx
    have hl := Real.continuousAt_log (positive_on ha hb hx).ne'
    exact (Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp hl).mul continuousAt_const)).continuousWithinAt
  have hp : ContinuousOn (fun x : ℝ => (x : ℂ) ^ z) (Set.uIcc a b) :=
    hc.congr (fun x hx => cpow_exp (positive_on ha hb hx) z)
  have h := exp_subst ha hb ((hg.mul hp).div Complex.continuous_ofReal.continuousOn
    (fun x hx => by exact_mod_cast (positive_on ha hb hx).ne'))
  refine Eq.trans (intervalIntegral.integral_congr ?_) h
  intro u _
  change g (Real.exp u) / (Real.sqrt (Real.exp u) : ℂ) *
    Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) = Real.exp u •
      (g (Real.exp u) * (Real.exp u : ℂ) ^ z / (Real.exp u : ℂ))
  rw [Complex.real_smul, mul_div_cancel₀ _ (by exact_mod_cast Real.exp_ne_zero u)]
  rw [cpow_exp (Real.exp_pos u), sqrt_exp (Real.exp_pos u), Real.log_exp]
  rw [show (u : ℂ) * z = -((u : ℂ) * (1 / 2)) + -Complex.I * (t : ℂ) * (u : ℂ) by
    dsimp [z]
    ring, Complex.exp_add, Complex.exp_neg]
  simp only [div_eq_mul_inv, mul_assoc]

private noncomputable def wave (d u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (d : ℂ) * (u : ℂ))

private theorem wave_cont (d : ℝ) : Continuous (wave d) := by
  unfold wave
  fun_prop

private theorem wave_norm (d u : ℝ) : ‖wave d u‖ = 1 := by
  unfold wave
  rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

private theorem wave_deriv (d u : ℝ) :
    HasDerivAt (wave d) (wave d u * (Complex.I * (d : ℂ))) u := by
  have h := (hasDerivAt_id u).ofReal_comp.const_mul (Complex.I * (d : ℂ))
  have hh := h.cexp
  simp only [id_eq, Complex.ofReal_one, mul_one] at hh
  exact hh

private noncomputable def avg (d T : ℝ) : ℂ :=
  ((2 * T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, wave d u

private theorem avg_zero {T : ℝ} (hT : 0 < T) : avg 0 T = 1 := by
  have h : (fun u => wave 0 u) = fun _ => (1 : ℂ) := by
    funext u
    simp [wave]
  rw [avg, h, intervalIntegral.integral_const, Complex.real_smul, mul_one]
  rw [show T - -T = 2 * T by ring, inv_mul_cancel₀ (by exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) hT).ne')]

private theorem avg_nonzero {d : ℝ} (hd : d ≠ 0) : Tendsto (avg d) atTop (𝓝 0) := by
  let c : ℂ := Complex.I * (d : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hd)
  have hint (T : ℝ) :
      (∫ u in (-T)..T, wave d u) = wave d T / c - wave d (-T) / c := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => wave d u / c) ?_
      ((wave_cont d).intervalIntegrable _ _)
    intro u _
    have hh := (wave_deriv d u).div_const c
    change HasDerivAt (fun y => wave d y / c) (wave d u * c / c) u at hh
    rw [mul_div_cancel_right₀ _ hc] at hh
    exact hh
  have htop : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (htop.const_div_atTop (2 / ‖c‖))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hb : ‖wave d T / c - wave d (-T) / c‖ ≤ 2 / ‖c‖ := by
    calc
      _ ≤ ‖wave d T / c‖ + ‖wave d (-T) / c‖ := norm_sub_le _ _
      _ = _ := by rw [norm_div, norm_div, wave_norm, wave_norm, ← add_div]; norm_num
  rw [avg, hint, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * T)]
  simpa only [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))

private theorem avg_limit (d : ℝ) :
    Tendsto (avg d) atTop (𝓝 (if d = 0 then 1 else 0)) := by
  split_ifs with h
  · subst d
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (avg_zero hT).symm
  · exact avg_nonzero h

private noncomputable def denom (d : ℝ) : ℂ := 1 / 2 + Complex.I * (d : ℂ)

private noncomputable def coeff (d e τ : ℝ) : ℂ :=
  wave d τ / (denom d * starRingEnd ℂ (denom e))

private theorem wave_pair (d e τ u : ℝ) :
    (wave d (u + τ) / denom d) * starRingEnd ℂ (wave e u / denom e) =
      coeff d e τ * wave (d - e) u := by
  rw [map_div₀]
  have hs : starRingEnd ℂ (wave e u) = Complex.exp (-(Complex.I * (e : ℂ) * (u : ℂ))) := by
    unfold wave
    rw [← Complex.exp_conj]
    simp [map_mul]
  rw [hs, div_mul_div_comm, coeff]
  rw [← show wave (d - e) u * wave d τ =
      wave d (u + τ) * Complex.exp (-(Complex.I * (e : ℂ) * (u : ℂ))) by
    unfold wave
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring]
  ring

private theorem coeff_diag (d τ : ℝ) :
    coeff d d τ = wave d τ / ((1 / 4 : ℂ) + (d : ℂ) ^ 2) := by
  unfold coeff
  congr 1
  unfold denom
  simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal]
  linear_combination -(d : ℂ)^2 * Complex.I_sq

private theorem corr_expand (S : Finset ℝ) (T τ : ℝ) :
    OMA.S_mo_510832.autocorr (OMA.S_mo_510832.explicitSum S) T τ =
      ∑ d ∈ S, ∑ e ∈ S, coeff d e τ * avg (d - e) T := by
  have he (u : ℝ) : OMA.S_mo_510832.explicitSum S u =
      ∑ d ∈ S, wave d u / denom d := rfl
  have hp (u : ℝ) :
      OMA.S_mo_510832.explicitSum S (u + τ) *
          starRingEnd ℂ (OMA.S_mo_510832.explicitSum S u) =
        ∑ d ∈ S, ∑ e ∈ S, coeff d e τ * wave (d - e) u := by
    simp only [he, map_sum]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Finset.mul_sum, wave_pair]
  have hi (d e : ℝ) : IntervalIntegrable (fun u => coeff d e τ * wave (d - e) u)
      volume (-T) T :=
    (continuous_const.mul (wave_cont (d - e))).intervalIntegrable _ _
  unfold OMA.S_mo_510832.autocorr
  simp_rw [hp]
  have hs (d : ℝ) : Continuous (fun u => ∑ e ∈ S, coeff d e τ * wave (d - e) u) :=
    continuous_finsetSum _ (fun e _ => continuous_const.mul (wave_cont (d - e)))
  rw [intervalIntegral.integral_finsetSum (fun d _ => (hs d).intervalIntegrable _ _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [intervalIntegral.integral_finsetSum (fun e _ => hi d e), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [intervalIntegral.integral_const_mul, avg]
  ring

private theorem correlation (S : Finset ℝ) (τ : ℝ) :
    Tendsto (fun T => OMA.S_mo_510832.autocorr (OMA.S_mo_510832.explicitSum S) T τ) atTop
      (𝓝 (∑ d ∈ S, wave d τ / ((1 / 4 : ℂ) + (d : ℂ) ^ 2))) := by
  classical
  have h : Tendsto (fun T => ∑ d ∈ S, ∑ e ∈ S, coeff d e τ * avg (d - e) T) atTop
      (𝓝 (∑ d ∈ S, ∑ e ∈ S, coeff d e τ * (if d - e = 0 then 1 else 0))) :=
    tendsto_finsetSum _ (fun d _ => tendsto_finsetSum _ (fun e _ =>
      tendsto_const_nhds.mul (avg_limit (d - e))))
  have he : (∑ d ∈ S, ∑ e ∈ S, coeff d e τ * (if d - e = 0 then 1 else 0)) =
      ∑ d ∈ S, wave d τ / ((1 / 4 : ℂ) + (d : ℂ) ^ 2) := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_eq_single d]
    · simp [coeff_diag]
    · intro e _ hne
      simp [sub_ne_zero.mpr hne.symm]
    · exact fun hn => (hn hd).elim
  rw [he] at h
  simpa only [corr_expand] using h

end OMA.Mo510832

open OMA.Mo510832 in
theorem OMA.solution : type_of% @OMA.S_mo_510832.main :=
  ⟨⟨normalization, mode_unique⟩, ⟨haar, mellin, euler⟩, correlation⟩
