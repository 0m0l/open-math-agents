import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R1

open MeasureTheory Set

private lemma exp_neg_le_inv_cube {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 6 / y^3 := by
  apply (le_div_iff₀ (pow_pos hy 3)).2
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos y)).2
  have h := Real.pow_div_factorial_le_exp y hy.le 3
  norm_num [Nat.factorial] at h
  linarith only [h]

private lemma log_gamma_env (m : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
  have hf : Integrable (fun t : ℝ ↦ Real.exp (s*t - Real.exp t)) := by
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x) * x^(s-1)
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
      (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
      Real.exp_injective.injOn f
    rw [image_univ, Real.range_exp, integrableOn_univ] at h
    refine (h.mp (Real.GammaIntegral_convergent hs)).congr (ae_of_all _ fun t ↦ ?_)
    simp only [f, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have he : (fun u : Fin m → ℝ ↦ ∏ i, Real.exp (s*u i - Real.exp (u i))) =
      (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
    funext u
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← he, volume_pi]
  exact Integrable.fintype_prod (fun _ : Fin m ↦ hf)

set_option maxHeartbeats 750000 in
/-- The log-gamma profile is a positive scale mixture of the exponential profile.
The inverse scale in the L¹ bound is integrable against the mixing weight. -/
private lemma exp_integrable_implies_gamma_integrable (m : ℕ) {a : ℕ → ℂ} (ha : a 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^3))
    (hsmall : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n*x)) : ℂ)) (Ioc 0 1)) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * Complex.ofReal (∫ u : Fin m → ℝ,
      Real.exp (-((n*x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))) (Ioc 0 1) := by
  let w (n : ℕ) : ℝ := ‖a n‖ / (n : ℝ)^3
  let f (n : ℕ) (x : ℝ) : ℂ := a n * (Real.exp (-(n*x)) : ℂ)
  let F (x : ℝ) : ℂ := ∑' n, f n x
  have fcont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have Fmeas : Measurable F := Measurable.tsum fun n ↦ (fcont n).measurable
  have fbound {x : ℝ} (hx : 0 < x) (n : ℕ) : ‖f n x‖ ≤ (6 / x^3) * w n := by
    by_cases hn : n = 0
    · simp [hn, f, w, ha]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show ‖f n x‖ = ‖a n‖ * Real.exp (-(n*x)) by
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
    calc
      _ ≤ ‖a n‖ * (6 / (n*x)^3) := mul_le_mul_of_nonneg_left
        (exp_neg_le_inv_cube (mul_pos hn' hx)) (norm_nonneg _)
      _ = _ := by dsimp [w]; field_simp [hx.ne', hn'.ne'] <;> ring
  have htail : IntegrableOn F (Ioi 1) := by
    let C := 6 * ∑' n, w n
    have hi : IntegrableOn (fun x : ℝ ↦ C * x^(-3 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul C
    refine hi.mono' Fmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hd : Summable (fun n ↦ (6 / x^3) * w n) := hs.mul_left _
    have hnorm : Summable (fun n ↦ ‖f n x‖) :=
      hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fbound hx0)
    calc
      ‖F x‖ ≤ ∑' n, ‖f n x‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n, (6/x^3) * w n := hnorm.tsum_le_tsum (fbound hx0) hd
      _ = _ := by rw [tsum_mul_left, Real.rpow_neg hx0.le, Real.rpow_ofNat]; dsimp [C]; ring
  have hFin : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
    exact ⟨hsmall, htail⟩
  let A (u : Fin m → ℝ) := Real.exp (-(∑ i, u i))
  let B (u : Fin m → ℝ) := Real.exp (-(∑ i, Real.exp (u i)))
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := by dsimp [B]; fun_prop
  have hApos (u : Fin m → ℝ) : 0 < A u := Real.exp_pos _
  have hBpos (u : Fin m → ℝ) : 0 < B u := Real.exp_pos _
  let G (x : ℝ) (u : Fin m → ℝ) : ℂ := (B u : ℂ) * F (A u * x)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hGmeas : Measurable (Function.uncurry G) := by
    change Measurable (fun z : ℝ × (Fin m → ℝ) ↦ (B z.2 : ℂ) * F (A z.2 * z.1))
    exact ((Complex.continuous_ofReal.comp (hBc.comp continuous_snd)).measurable).mul
      (Fmeas.comp (((hAc.comp continuous_snd).mul continuous_fst).measurable))
  have hGint : Integrable (Function.uncurry G) (μ.prod volume) := by
    apply (integrable_prod_iff' hGmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun u ↦ ?_), ?_⟩
    · have hscale : IntegrableOn (fun x ↦ F (A u*x)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff F 0 (hApos u)).mpr (by simpa only [mul_zero] using hFin)
      exact hscale.const_mul (B u : ℂ)
    · refine ((log_gamma_env m 1 zero_lt_one).mul_const (∫ x, ‖F x‖ ∂μ)).congr
        (ae_of_all _ fun u ↦ ?_)
      have he (x : ℝ) : ‖G x u‖ = B u * ‖F (A u * x)‖ := by
        dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hBpos u).le]
      change _ = ∫ x, ‖G x u‖ ∂μ
      simp_rw [he]
      rw [integral_const_mul]
      change _ = B u * (∫ x in Ioi (0:ℝ), ‖F (A u * x)‖)
      rw [integral_comp_mul_left_Ioi (fun x ↦ ‖F x‖) 0 (hApos u)]
      simp only [mul_zero, smul_eq_mul, one_mul, A, B, Real.exp_neg, inv_inv, sub_eq_add_neg, Real.exp_add]
      ring
  have hmix : IntegrableOn (fun x : ℝ ↦ ∫ u, G x u) (Ioi 0) := hGint.integral_prod_left
  refine (hmix.mono_set Ioc_subset_Ioi_self).congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with x hx
  have hx0 : 0 < x := hx.1
  let g (n : ℕ) (u : Fin m → ℝ) : ℂ := (B u : ℂ) * f n (A u * x)
  let v (u : Fin m → ℝ) : ℝ := Real.exp (3 * (∑ i, u i) - ∑ i, Real.exp (u i))
  have hv : Integrable v := log_gamma_env m 3 (by norm_num)
  have gb (n : ℕ) (u : Fin m → ℝ) : ‖g n u‖ ≤ ((6/x^3) * w n) * v u := by
    rw [show ‖g n u‖ = B u * ‖f n (A u * x)‖ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hBpos u).le]]
    calc
      _ ≤ B u * ((6 / (A u*x)^3) * w n) :=
        mul_le_mul_of_nonneg_left (fbound (mul_pos (hApos u) hx0) n) (hBpos u).le
      _ = _ := by
        let U : ℝ := ∑ i, u i
        let V : ℝ := ∑ i, Real.exp (u i)
        change Real.exp (-V) * ((6 / (Real.exp (-U)*x)^3) * w n) =
          ((6/x^3) * w n) * Real.exp (3*U - V)
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg U,
          show Real.exp (3*U) = Real.exp U ^ 3 from Real.exp_nat_mul U 3]
        field_simp [hx0.ne', (Real.exp_pos U).ne'] <;> ring
  have gi (n : ℕ) : Integrable (g n) := by
    refine (hv.const_mul _).mono' (show Continuous (g n) from
      (Complex.continuous_ofReal.comp hBc).mul ((fcont n).comp (hAc.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ (gb n))
  have gsum : Summable (fun n ↦ ∫ u, ‖g n u‖) := by
    apply ((hs.mul_left (6/x^3)).mul_right (∫ u, v u)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [← integral_const_mul]
    exact integral_mono (gi n).norm (hv.const_mul _) (gb n)
  have hgts (u : Fin m → ℝ) : (∑' n, g n u) = G x u := by simp only [G, F, g, tsum_mul_left]
  have hint := integral_tsum_of_summable_integral_norm gi gsum
  simp_rw [hgts] at hint
  refine hint.symm.trans (tsum_congr fun n ↦ ?_)
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  have harg : (n : ℝ) * (A u*x) = ((n : ℝ)*x) * A u := by ring
  change (B u : ℂ) * (a n * (Real.exp (-((n : ℝ) * (A u*x))) : ℂ)) =
    a n * (Real.exp (-((n*x) * A u + ∑ i, Real.exp (u i))) : ℂ)
  rw [harg, neg_add, Real.exp_add, Complex.ofReal_mul,
    ← show B u = Real.exp (-(∑ i, Real.exp (u i))) from rfl]
  ring

/-- A weak absolute Euler-coefficient bound, used only for smoothed interchange. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Summable (fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ)^3)

/-- At zero it suffices to control the ordinary one-variable exponential series. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (Real.exp (-(n*x)) : ℂ)) (Ioc 0 1)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro habs hsmall K _ _ _ E _
  exact exp_integrable_implies_gamma_integrable (Module.finrank ℚ K - 1)
    (a := fun n ↦ (E.LFunction n : ℂ)) (by simp) (habs K E) (hsmall K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R1
