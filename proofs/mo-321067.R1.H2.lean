import OMAReductions.R_mo_321067_R1

-- Adapted from merged Apache-2.0 proofs/mo-321067.lean
open Complex MeasureTheory
open scoped InnerProductSpace ENNReal Topology

open OMA.S_mo_321067

noncomputable section


private theorem gaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => Real.exp (-b * ‖z‖^2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  simpa [Complex.norm_exp, Complex.mul_re, ← ofReal_pow] using h

private theorem polyGauss {b r : ℝ} (hb : 0 < b) :
    (1+r^2) * Real.exp (-(2*b) * r^2) ≤ (1+b⁻¹) * Real.exp (-b * r^2) := by
  have h₁ : 1 ≤ Real.exp (b*r^2) := Real.one_le_exp (by positivity)
  have h₂ : r^2 ≤ b⁻¹ * Real.exp (b*r^2) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hb]
    linarith [Real.add_one_le_exp (b*r^2)]
  calc
    _ ≤ ((1+b⁻¹) * Real.exp (b*r^2)) * Real.exp (-(2*b) * r^2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      linarith
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2 <;> ring

private theorem polyGaussInt {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ℂ => (1+‖z‖^2) * Real.exp (-b * ‖z‖^2)) := by
  apply ((gaussInt (show 0 < b/2 by positivity)).const_mul (1+(b/2)⁻¹)).mono'
    (by fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [show 2*(b/2) = b by ring] using
    (polyGauss (b := b/2) (r := ‖z‖) (by positivity))


private theorem gaussMoment {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, (‖z‖^2 : ℝ) * Real.exp (-a * ‖z‖^2)) = Real.pi / a^2 := by
  let F (t : ℝ) (z : ℂ) := Real.exp (-t * ‖z‖^2)
  let F' (t : ℝ) (z : ℂ) := -‖z‖^2 * F t z
  have hd (t : ℝ) (z : ℂ) : HasDerivAt (fun s : ℝ => F s z) (F' t z) t := by
    simpa [F, F', mul_comm] using (((hasDerivAt_id t).neg).mul_const (‖z‖^2)).exp
  have hb (t : ℝ) (ht : t ∈ Set.Ioi (a/2)) (z : ℂ) :
      ‖F' t z‖ ≤ (1+‖z‖^2) * Real.exp (-(a/2) * ‖z‖^2) := by
    have ht' : a/2 ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (Real.exp_pos _).le)]
    change -(-‖z‖^2 * Real.exp (-t * ‖z‖^2)) ≤ _
    rw [neg_mul, neg_neg]
    gcongr
    linarith
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure ℂ)) (F := F) (F' := F') (s := Set.Ioi (a/2))
    (x₀ := a) (Ioi_mem_nhds (by linarith))
    (Filter.Eventually.of_forall fun t => (by unfold F; fun_prop)) (gaussInt ha)
    (show AEStronglyMeasurable (F' a) by unfold F' F; fun_prop)
    (Filter.Eventually.of_forall fun z t ht => hb t ht z)
    (polyGaussInt (show 0 < a/2 by positivity))
    (Filter.Eventually.of_forall fun z t _ => hd t z)).2
  have hf : (fun t => ∫ z, F t z) =ᶠ[𝓝 a] (fun t => Real.pi / t) := by
    filter_upwards [Ioi_mem_nhds ha] with t ht
    simpa [F, Complex.finrank_real_complex] using
      (GaussianFourier.integral_rexp_neg_mul_sq_norm (V := ℂ) (b := t) ht)
  have hh : HasDerivAt (fun t : ℝ => Real.pi / t) (- (Real.pi / a^2)) a := by
    have h := (hasDerivAt_const a Real.pi).div (hasDerivAt_id a) ha.ne'
    convert h using 1 <;> first | rfl | (simp [id] <;> ring)
  have he := (hdiff.congr_of_eventuallyEq hf.symm).unique hh
  simp only [F', neg_mul, integral_neg, neg_inj] at he
  exact he


theorem OMA.solution : OMA.R_mo_321067_R1.H2 := by
  intro a ha
  dsimp only
  have ha2 : 0 < a / 2 := by positivity
  have ha4 : 0 < a / 4 := by positivity
  have hpi : 0 < a / Real.pi := div_pos ha Real.pi_pos
  have hG_le : ∀ z : ℂ,
      (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤
      (a / Real.pi) * (1 + (a / 4)⁻¹) * Real.exp (-(a / 4) * ‖z‖ ^ 2) := by
    intro z
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hpi.le
    simpa only [show 2 * (a / 4) = a / 2 by ring] using polyGauss (b := a / 4) (r := ‖z‖) ha4
  have hG_nonneg : ∀ z : ℂ, 0 ≤ (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2) :=
    fun z => by positivity
  have hG_int : Integrable (fun z : ℂ => (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)) := by
    simpa [mul_assoc] using (polyGaussInt ha2).const_mul (a / Real.pi)
  have hC : ∃ C : ℝ, ∀ z : ℂ, (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2) ≤ C := by
    refine ⟨(a / Real.pi) * (1 + (a / 4)⁻¹), fun z => (hG_le z).trans ?_⟩
    have hexp : Real.exp (-(a / 4) * ‖z‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
    calc (a / Real.pi) * (1 + (a / 4)⁻¹) * Real.exp (-(a / 4) * ‖z‖ ^ 2)
        ≤ (a / Real.pi) * (1 + (a / 4)⁻¹) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (a / Real.pi) * (1 + (a / 4)⁻¹) := mul_one _
  have hG_lp : MemLp (fun z : ℂ => (a / Real.pi) * (1 + ‖z‖ ^ 2) * Real.exp (-(a / 2) * ‖z‖ ^ 2)) 2 := by
    obtain ⟨C, hCz⟩ := hC
    have hC0 : 0 ≤ C := (hG_nonneg 0).trans (hCz 0)
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (hG_int.const_mul C).mono' (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right (hCz z) (hG_nonneg z)
  exact ⟨hG_int, hG_lp, hC, gaussMoment ha⟩

end
