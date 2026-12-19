import OMAStatements.S_mo_321948

open scoped ContDiff

namespace HodgeCircleHarmonic

open OMA.S_mo_321948

noncomputable section

lemma harmonic_const (w : ℝ → ℝ) (c : ℝ) : Harmonic w (fun _ => c) := by
  constructor
  · exact ⟨contDiff_const, fun _ => rfl⟩
  · intro x
    simp

/-- A harmonic zero-form on the circle is constant. -/
theorem harmonic_iff_constant {w h : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hpos : ∀ x, 0 < w x) :
    Harmonic w h ↔ ∃ c : ℝ, h = fun _ => c := by
  constructor
  · rintro ⟨⟨hs, hper⟩, hflux⟩
    have hds : Differentiable ℝ (deriv h) := by
      have htwo : ContDiff ℝ (1 + 1) h := hs.of_le (by
        change (((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))
        exact WithTop.coe_le_coe.mpr le_top)
      exact htwo.deriv'.differentiable (by simp)
    have hdiff : Differentiable ℝ (fun x => deriv h x / w x) :=
      hds.div (hw.differentiable (by simp)) (fun x => (hpos x).ne')
    have hperiod : 0 < period := by
      unfold period
      positivity
    have hend : h 0 = h period := by
      simpa only [zero_add] using (hper 0).symm
    obtain ⟨y, _, hy⟩ := exists_deriv_eq_zero hperiod hs.continuous.continuousOn hend
    have hzero (x : ℝ) : deriv h x = 0 := by
      have hq := is_const_of_deriv_eq_zero hdiff hflux x y
      change deriv h x / w x = deriv h y / w y at hq
      rw [hy, zero_div] at hq
      exact (div_eq_zero_iff.mp hq).resolve_right (hpos x).ne'
    exact ⟨h 0, funext fun x => is_const_of_deriv_eq_zero
      (hs.differentiable (by simp)) hzero x 0⟩
  · rintro ⟨c, rfl⟩
    exact harmonic_const w c

end

end HodgeCircleHarmonic

namespace HodgeCircleIntegrals

open MeasureTheory

theorem cos_integral : (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x) = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_zero]

theorem cos_sq_integral : (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x ^ 2) = Real.pi := by
  rw [integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
  ring

theorem density_integral (a : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, 1 + a * Real.cos x) = 2 * Real.pi := by
  have hcos : Continuous (fun x : ℝ => a * Real.cos x) :=
    continuous_const.mul Real.continuous_cos
  rw [intervalIntegral.integral_add
    (continuous_const.intervalIntegrable (0 : ℝ) (2 * Real.pi))
    (hcos.intervalIntegrable 0 (2 * Real.pi))]
  rw [intervalIntegral.integral_const_mul, cos_integral]
  simp

theorem cos_density_integral (a : ℝ) :
    (∫ x in (0 : ℝ)..2 * Real.pi, Real.cos x * (1 + a * Real.cos x)) = a * Real.pi := by
  have he : (fun x : ℝ => Real.cos x * (1 + a * Real.cos x)) =
      fun x => Real.cos x + a * Real.cos x ^ 2 := by
    funext x
    ring
  have hcos : Continuous (fun x : ℝ => a * Real.cos x ^ 2) :=
    continuous_const.mul (Real.continuous_cos.pow 2)
  change (∫ x in (0 : ℝ)..2 * Real.pi,
    (fun y : ℝ => Real.cos y * (1 + a * Real.cos y)) x) = a * Real.pi
  rw [he, intervalIntegral.integral_add
    (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
    (hcos.intervalIntegrable 0 (2 * Real.pi))]
  rw [intervalIntegral.integral_const_mul, cos_integral, cos_sq_integral, zero_add]

end HodgeCircleIntegrals

open MeasureTheory HodgeCircleIntegrals

namespace OMA.S_mo_321948

noncomputable section

private def amplitude (t : ℝ) : ℝ := (t - 1/2) / 2

private def density (t x : ℝ) : ℝ := 1 + amplitude t * Real.cos x

private def projection (t _ : ℝ) : ℝ := amplitude t / 2

private theorem density_smooth (t : ℝ) : ContDiff ℝ ∞ (density t) := by
  unfold density
  fun_prop

private theorem density_positive (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    0 < density t x := by
  have hleft : -(1/4 : ℝ) ≤ amplitude t := by unfold amplitude; linarith [ht.1]
  have hright : amplitude t ≤ 1/4 := by unfold amplitude; linarith [ht.2]
  have habs : |amplitude t| ≤ 1/4 := abs_le.mpr ⟨hleft, hright⟩
  have hc : |Real.cos x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hb : |amplitude t * Real.cos x| ≤ 1/4 := by
    rw [abs_mul]
    simpa using mul_le_mul habs hc (abs_nonneg _) (by norm_num : 0 ≤ (1/4 : ℝ))
  unfold density
  linarith [neg_abs_le (amplitude t * Real.cos x)]

private theorem metrics : MetricFamily density := by
  constructor
  · unfold density amplitude Function.uncurry
    fun_prop
  · intro t ht
    refine ⟨?_, density_positive t ht⟩
    intro x
    change 1 + amplitude t * Real.cos (x + period) = 1 + amplitude t * Real.cos x
    rw [period, Real.cos_add_two_pi]

private theorem cos_smooth : SmoothCircle Real.cos := by
  refine ⟨Real.contDiff_cos, ?_⟩
  intro x
  simpa only [period] using Real.cos_add_two_pi x

private theorem smooth_constant (c : ℝ) : SmoothCircle (fun _ => c) :=
  ⟨contDiff_const, fun _ => rfl⟩

private theorem projection_orthogonal (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ProjectsHarmonically (density t) Real.cos (projection t) := by
  have hkernel := HodgeCircleHarmonic.harmonic_iff_constant (h := projection t)
    (density_smooth t) (density_positive t ht)
  refine ⟨hkernel.mpr ⟨amplitude t / 2, rfl⟩, ?_⟩
  intro h hh
  obtain ⟨k, rfl⟩ := (HodgeCircleHarmonic.harmonic_iff_constant
    (density_smooth t) (density_positive t ht)).mp hh
  unfold pairing
  have hcongr :
      (∫ x in (0 : ℝ)..period, (Real.cos x - projection t x) * k * density t x) =
      ∫ x in (0 : ℝ)..period,
        k * (Real.cos x * density t x - (amplitude t / 2) * density t x) := by
    apply intervalIntegral.integral_congr
    intro x _
    unfold projection
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]
  have hc : Continuous (fun x => Real.cos x * density t x) :=
    Real.continuous_cos.mul (density_smooth t).continuous
  have hd : Continuous (density t) := (density_smooth t).continuous
  have hp : Continuous (fun x : ℝ => (amplitude t / 2) * density t x) :=
    continuous_const.mul hd
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  change k * ((∫ x in (0 : ℝ)..2*Real.pi, Real.cos x * (1 + amplitude t * Real.cos x)) -
    amplitude t / 2 * (∫ x in (0 : ℝ)..2*Real.pi, 1 + amplitude t * Real.cos x)) = 0
  rw [cos_density_integral, density_integral]
  ring

private theorem base_mem : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> norm_num

private theorem base_orthogonal : HarmonicOrthogonal (density (1/2)) Real.cos := by
  intro h hh
  have h₁ := (projection_orthogonal (1/2) base_mem).2 h hh
  simpa [projection, amplitude] using h₁

private theorem velocity_not_orthogonal :
    ¬ HarmonicOrthogonal (density (1/2)) (fun _ => 1/4) := by
  intro hh
  have hconst : Harmonic (density (1/2)) (fun _ => 1) :=
    (HodgeCircleHarmonic.harmonic_iff_constant (density_smooth _) (density_positive _ base_mem)).mpr
      ⟨1, rfl⟩
  have h₁ := hh (fun _ => 1) hconst
  change (∫ x in (0 : ℝ)..period, (1/4 : ℝ) * 1 * density (1/2) x) = 0 at h₁
  simp only [mul_one, intervalIntegral.integral_const_mul] at h₁
  change (1/4 : ℝ) * (∫ x in (0 : ℝ)..2*Real.pi,
    1 + amplitude (1/2) * Real.cos x) = 0 at h₁
  rw [density_integral] at h₁
  linarith [Real.pi_pos]

private theorem projection_derivative (x : ℝ) :
    HasDerivAt (fun t => projection t x) (1/4) (1/2) := by
  unfold projection amplitude
  have hi : HasDerivAt (fun t : ℝ => t) 1 (1/2) := hasDerivAt_id _
  have hf : HasDerivAt (fun t : ℝ => (t - 1/2) / 2 / 2) ((1:ℝ) / 2 / 2) (1/2) :=
    (((hi.sub_const (1/2)).div_const 2).div_const 2)
  norm_num at hf ⊢
  exact hf

private theorem counterexample :
    ∃ (w : ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ) (u v : ℝ → ℝ) (t₀ : ℝ),
      MetricFamily w ∧ t₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ SmoothCircle u ∧ SmoothCircle v ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ProjectsHarmonically (w t) u (p t)) ∧
      (∀ t x, p t x - p t₀ x = (t - t₀) * v x) ∧
      (∀ x, HasDerivAt (fun t => p t x) (v x) t₀) ∧
      HarmonicOrthogonal (w t₀) u ∧ ¬ HarmonicOrthogonal (w t₀) v := by
  exact ⟨density, projection, Real.cos, fun _ => 1/4, 1/2, metrics,
    ⟨by norm_num, by norm_num⟩, cos_smooth, smooth_constant _, projection_orthogonal,
    (by intro t x; unfold projection amplitude; ring),
    projection_derivative, base_orthogonal, velocity_not_orthogonal⟩

end

end OMA.S_mo_321948

theorem OMA.solution : type_of% @OMA.S_mo_321948.main := by
  exact OMA.S_mo_321948.counterexample
