import OMAStatements.S_mo_238755

open scoped ContDiff Matrix

namespace OMA.Counterexample238755

open OMA.S_mo_238755 MeasureTheory Metric Set

noncomputable def profile (t : ℝ) : ℝ := Real.smoothTransition (1 - 4 * t)

lemma profile_smooth : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 1 - 4 * t)

noncomputable def primitive (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, profile s

lemma primitive_derivative (t : ℝ) : HasDerivAt primitive (profile t) t := by
  have hc := profile_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma primitive_smooth : ContDiff ℝ ∞ primitive := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (primitive_derivative t).differentiableAt, ?_⟩
  rw [show deriv primitive = profile from funext fun t => (primitive_derivative t).deriv]
  exact profile_smooth

lemma profile_deriv_smooth : ContDiff ℝ ∞ (deriv profile) :=
  (contDiff_infty_iff_deriv.mp profile_smooth).2

lemma profile_deriv_bounded : ∃ C : ℝ, ∀ t, |deriv profile t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := (1 / 4 : ℝ))).exists_bound_of_continuousOn
    profile_deriv_smooth.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg (deriv profile 0)).trans (hC 0 ⟨le_rfl, by norm_num⟩)
  refine ⟨C, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) (1 / 4)
  · simpa only [Real.norm_eq_abs] using hC t ht
  have hzero : deriv profile t = 0 := by
    rcases lt_or_ge t 0 with ht0 | ht0
    · have he : profile =ᶠ[nhds t] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        exact Real.smoothTransition.one_of_one_le (by change s < 0 at hs; linarith)
      simpa using he.deriv_eq
    · have ht1 : 1 / 4 < t := lt_of_not_ge (fun hs => ht ⟨ht0, hs⟩)
      have he : profile =ᶠ[nhds t] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        exact Real.smoothTransition.zero_of_nonpos (by change 1 / 4 < s at hs; linarith)
      simpa using he.deriv_eq
  simpa [hzero] using hC0

noncomputable def coefficient (ε t : ℝ) : ℝ := ε / 2 * deriv profile t

lemma exists_coefficient : ∃ ε : ℝ, 0 < ε ∧ ∀ t, |coefficient ε t| < 1 := by
  obtain ⟨C, hC⟩ := profile_deriv_bounded
  let D := max C 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D⁻¹, inv_pos.mpr hD, fun t => ?_⟩
  rw [coefficient, abs_mul, abs_of_pos (half_pos (inv_pos.mpr hD))]
  have ht : |deriv profile t| ≤ D := (hC t).trans (le_max_left _ _)
  calc
    D⁻¹ / 2 * |deriv profile t| ≤ D⁻¹ / 2 * D :=
      mul_le_mul_of_nonneg_left ht (half_pos (inv_pos.mpr hD)).le
    _ = 1 / 2 := by field_simp
    _ < 1 := by norm_num

noncomputable def metric (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -a, 0; -a, 1, 0; 0, 0, 1 - a ^ 2]

noncomputable def conductivity (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, 0; a, 1, 0; 0, 0, 1]

lemma metric_symm (a : ℝ) (i j : Fin 3) : metric a i j = metric a j i := by
  fin_cases i <;> fin_cases j <;> rfl

lemma factor_pos {a : ℝ} (ha : |a| < 1) : 0 < 1 - a ^ 2 := by
  obtain ⟨hl, hr⟩ := abs_lt.mp ha
  nlinarith [mul_pos (show 0 < 1 - a by linarith) (show 0 < 1 + a by linarith)]

lemma metric_posDef {a : ℝ} (ha : |a| < 1) : (metric a).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i j => ?_) ?_
  · simpa only [star_trivial] using metric_symm a j i
  intro v hv
  have hq : star v ⬝ᵥ (metric a *ᵥ v) =
      (v 0 - a * v 1) ^ 2 + (1 - a ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, metric]
    ring
  rw [hq]
  by_cases h1 : v 1 = 0
  · by_cases h2 : v 2 = 0
    · have h0 : v 0 ≠ 0 := by
        intro hz
        apply hv
        funext i
        fin_cases i <;> assumption
      simpa [h1, h2] using sq_pos_of_ne_zero h0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (factor_pos ha) (by simpa [h1] using sq_pos_of_ne_zero h2))
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (factor_pos ha) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _)))

lemma metric_det (a : ℝ) : (metric a).det = (1 - a ^ 2) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp [metric]
  ring

lemma metric_mul_conductivity (a : ℝ) :
    metric a * conductivity a = (1 - a ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, metric, conductivity] <;> ring

lemma scaled_inverse {a : ℝ} (ha : |a| < 1) (i j : Fin 3) :
    Real.sqrt (metric a).det * (metric a)⁻¹ i j = conductivity a i j := by
  have hd := factor_pos ha
  have hi : (metric a)⁻¹ = (1 - a ^ 2)⁻¹ • conductivity a := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, metric_mul_conductivity, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  rw [metric_det, Real.sqrt_sq hd.le, hi, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hd.ne', one_mul]

noncomputable abbrev coordinate (i : Fin 3) : E 3 →L[ℝ] ℝ := EuclideanSpace.proj i

@[local simp] lemma coordinate_apply (i : Fin 3) (x : E 3) : coordinate i x = x i := rfl

noncomputable def directional (i : Fin 3) (u : E 3 → ℝ) (x : E 3) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

lemma directional_coordinate (i j : Fin 3) (x : E 3) :
    directional j (fun y : E 3 => y i) x = if i = j then 1 else 0 := by
  change directional j (coordinate i) x = _
  rw [directional, (coordinate i).hasFDerivAt.fderiv]
  exact PiLp.single_apply 2 ℝ j 1 i

noncomputable def coefficients (ε : ℝ) (i j : Fin 3) (x : E 3) : ℝ :=
  metric (coefficient ε (x 2)) i j

lemma coefficients_smooth (ε : ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (coefficients ε i j) := by
  have h : ContDiff ℝ ∞ (fun x : E 3 => coefficient ε (x 2)) :=
    contDiff_const.mul (profile_deriv_smooth.comp (coordinate 2).contDiff)
  fin_cases i <;> fin_cases j <;>
    first | exact contDiff_const | exact h.neg | exact contDiff_const.sub (h.pow 2)

noncomputable def shear (u : E 3 → ℝ) (x : E 3) : E 3 := WithLp.toLp 2 ![x 0, x 1, u x]

lemma shear_first (u : E 3 → ℝ) (x : E 3) : shear u x 0 = x 0 := rfl
lemma shear_second (u : E 3 → ℝ) (x : E 3) : shear u x 1 = x 1 := rfl
lemma shear_third (u : E 3 → ℝ) (x : E 3) : shear u x 2 = u x := rfl

lemma shear_smooth {u : E 3 → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (shear u) := by
  refine contDiff_piLp' 2 (fun i => ?_)
  fin_cases i
  · exact (coordinate 0).contDiff
  · exact (coordinate 1).contDiff
  · exact hu

lemma shear_det {u : E 3 → ℝ} (hu : ContDiff ℝ ∞ u) (x : E 3) :
    LinearMap.det (fderiv ℝ (shear u) x).toLinearMap = directional 2 u x := by
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  have hentry (i j : Fin 3) :
      LinearMap.toMatrix b b (fderiv ℝ (shear u) x).toLinearMap i j =
        directional j (fun y => shear u y i) x := by
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ (shear u) x (b j)) i = _
    rw [show b j = EuclideanSpace.single j 1 from PiLp.basisFun_apply _ _ _ _]
    have h := (coordinate i).hasFDerivAt.comp x ((shear_smooth hu).differentiable
      (by simp) x).hasFDerivAt
    change _ = directional j ((coordinate i) ∘ shear u) x
    rw [directional, h.fderiv]
    rfl
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  norm_num [hentry, shear_first, shear_second, shear_third, directional_coordinate, Fin.ext_iff]

noncomputable def height (ε : ℝ) (x : E 3) : ℝ := -(x 0 * x 1) + ε * primitive (x 2)

noncomputable def correction (ε : ℝ) (x : E 3) : ℝ := ε / 4 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1)

lemma height_smooth (ε : ℝ) : ContDiff ℝ ∞ (height ε) :=
  ((coordinate 0).contDiff.mul (coordinate 1).contDiff).neg.add
    (contDiff_const.mul (primitive_smooth.comp (coordinate 2).contDiff))

lemma correction_smooth (ε : ℝ) : ContDiff ℝ ∞ (correction ε) :=
  contDiff_const.mul ((((coordinate 0).contDiff.pow 2).add
    ((coordinate 1).contDiff.pow 2)).add ((coordinate 2).contDiff.pow 2) |>.sub contDiff_const)

lemma directional_height (ε : ℝ) (i : Fin 3) (x : E 3) :
    directional i (height ε) x = ![-x 1, -x 0, ε * profile (x 2)] i := by
  have h := (((coordinate 0).hasFDerivAt (x := x)).mul
    ((coordinate 1).hasFDerivAt (x := x))).neg.add
    (((primitive_derivative (x 2)).comp_hasFDerivAt x (coordinate 2).hasFDerivAt).const_mul ε)
  change HasFDerivAt (height ε) _ x at h
  rw [directional, h.fderiv]
  fin_cases i <;>
    simp [smul_eq_mul]

lemma directional_corrected_height (ε : ℝ) (x : E 3) :
    directional 2 (fun y => height ε y + correction ε y) x =
      ε * profile (x 2) + ε * x 2 / 2 := by
  have hd0 := (height_smooth ε).differentiable (by simp) x
  have h0 := ((coordinate 0).hasFDerivAt (x := x)).pow 2
  have h1 := ((coordinate 1).hasFDerivAt (x := x)).pow 2
  have h2 := ((coordinate 2).hasFDerivAt (x := x)).pow 2
  have hc := (((h0.add h1).add h2).sub_const 1).const_mul (ε / 4)
  change HasFDerivAt (correction ε) _ x at hc
  have hd := hd0.hasFDerivAt.add hc
  change HasFDerivAt (fun y => height ε y + correction ε y) _ x at hd
  rw [directional, hd.fderiv, add_apply]
  change directional 2 (height ε) x + _ = _
  rw [directional_height]
  simp [smul_eq_mul]
  ring

lemma flux (ε : ℝ) (hε : ∀ t, |coefficient ε t| < 1) (i k : Fin 3) :
    (fun y => Real.sqrt (metricMatrix (coefficients ε) y).det *
      ∑ j : Fin 3, (metricMatrix (coefficients ε) y)⁻¹ i j *
        directional j (fun z => shear (height ε) z k) y) =
    (fun y => (![![1, coefficient ε (y 2), 0], ![coefficient ε (y 2), 1, 0],
      ![-y 1 - coefficient ε (y 2) * y 0, -y 0 - coefficient ε (y 2) * y 1,
        ε * profile (y 2)]] : Fin 3 → Fin 3 → ℝ) k i) := by
  funext y
  have hm : metricMatrix (coefficients ε) y = metric (coefficient ε (y 2)) := rfl
  rw [Finset.mul_sum]
  simp only [← mul_assoc, hm, scaled_inverse (hε (y 2)), Fin.sum_univ_three]
  fin_cases k <;> fin_cases i <;>
    simp [shear, directional_coordinate, directional_height, conductivity] <;> ring

lemma harmonic (ε : ℝ) (hε : ∀ t, |coefficient ε t| < 1) (x : E 3) (k : Fin 3) :
    scaledLaplaceBeltrami (coefficients ε) (fun y => shear (height ε) y k) x = 0 := by
  change (∑ i : Fin 3, directional i (fun y =>
    Real.sqrt (metricMatrix (coefficients ε) y).det *
      ∑ j : Fin 3, (metricMatrix (coefficients ε) y)⁻¹ i j *
        directional j (fun z => shear (height ε) z k) y) x) = 0
  simp_rw [flux ε hε]
  rw [Fin.sum_univ_three]
  have hcoef := ((profile_deriv_smooth.differentiable (by simp) (x 2)).hasDerivAt
    |>.const_mul (ε / 2)).comp_hasFDerivAt x (coordinate 2).hasFDerivAt
  change HasFDerivAt (fun y : E 3 => coefficient ε (y 2)) _ x at hcoef
  have hp := ((profile_smooth.differentiable (by simp) (x 2)).hasDerivAt
    |>.const_mul ε).comp_hasFDerivAt x (coordinate 2).hasFDerivAt
  have hs0 := ((coordinate 1).hasFDerivAt (x := x)).neg.sub
    (hcoef.mul (coordinate 0).hasFDerivAt)
  have hs1 := ((coordinate 0).hasFDerivAt (x := x)).neg.sub
    (hcoef.mul (coordinate 1).hasFDerivAt)
  change HasFDerivAt (fun y => ε * profile (y 2)) _ x at hp
  change HasFDerivAt (fun y => -y 1 - coefficient ε (y 2) * y 0) _ x at hs0
  change HasFDerivAt (fun y => -y 0 - coefficient ε (y 2) * y 1) _ x at hs1
  fin_cases k
  · change directional 0 (fun _ => 1) x +
      directional 1 (fun y => coefficient ε (y 2)) x + directional 2 (fun _ => 0) x = 0
    simp [directional, hcoef.fderiv]
  · change directional 0 (fun y => coefficient ε (y 2)) x +
      directional 1 (fun _ => 1) x + directional 2 (fun _ => 0) x = 0
    simp [directional, hcoef.fderiv]
  · change directional 0 (fun y => -y 1 - coefficient ε (y 2) * y 0) x +
      directional 1 (fun y => -y 0 - coefficient ε (y 2) * y 1) x +
      directional 2 (fun y => ε * profile (y 2)) x = 0
    unfold directional
    rw [hs0.fderiv, hs1.fderiv, hp.fderiv]
    simp [coefficient, smul_eq_mul]
    ring

lemma corrected_pos {ε : ℝ} (hε : 0 < ε) {x : E 3} (hx : x ∈ closedBall 0 1) :
    0 < LinearMap.det (fderiv ℝ (shear (fun y => height ε y + correction ε y)) x).toLinearMap := by
  rw [shear_det ((height_smooth ε).add (correction_smooth ε)), directional_corrected_height]
  rcases le_or_gt (x 2) 0 with hz | hz
  · have hbound : |x 2| ≤ 1 :=
      (PiLp.norm_apply_le x 2).trans (mem_closedBall_zero_iff.mp hx)
    have hlow := (abs_le.mp hbound).1
    have hprofile : profile (x 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hprofile]
    nlinarith [mul_nonneg hε.le (show 0 ≤ x 2 + 1 by linarith)]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg hε.le (Real.smoothTransition.nonneg _)) (div_pos (mul_pos hε hz) two_pos)

lemma agrees (ε : ℝ) (x : E 3) (hx : x ∈ sphere 0 1) :
    shear (height ε) x = shear (fun y => height ε y + correction ε y) x := by
  have hn := mem_sphere_zero_iff_norm.mp hx
  have hsq := EuclideanSpace.real_norm_sq_eq x
  rw [hn, Fin.sum_univ_three, one_pow] at hsq
  simp [shear, correction, ← hsq]

lemma positive_singular_volume (ε : ℝ) :
    0 < volume {x : E 3 | x ∈ ball (0 : E 3) 1 ∧
      LinearMap.det (fderiv ℝ (shear (height ε)) x).toLinearMap = 0} := by
  let U : Set (E 3) := ball 0 1 ∩ (coordinate 2) ⁻¹' Ioi (1 / 4)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_Ioi.preimage (coordinate 2).continuous)
  have hne : U.Nonempty := by
    refine ⟨EuclideanSpace.single 2 (1 / 2), ?_, ?_⟩
    · rw [mem_ball_zero_iff, PiLp.norm_single]
      norm_num
    · change 1 / 4 < EuclideanSpace.single 2 (1 / 2 : ℝ) (2 : Fin 3)
      norm_num [PiLp.single_apply]
  refine (hU.measure_pos volume hne).trans_le (measure_mono fun x hx => ⟨hx.1, ?_⟩)
  have hz : 1 / 4 < x 2 := hx.2
  rw [shear_det (height_smooth ε), directional_height]
  have hz' : profile (x 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [hz']

end OMA.Counterexample238755

open OMA.Counterexample238755

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main) := by
  intro h
  obtain ⟨ε, hε, hcoef⟩ := exists_coefficient
  have hw := shear_smooth (height_smooth ε)
  have hz := h 3 (coefficients ε) (shear (fun y => height ε y + correction ε y))
    (shear (height ε)) (coefficients_smooth ε) (fun i j x => metric_symm _ i j)
    (fun x _ => metric_posDef (hcoef (x 2)))
    (shear_smooth ((height_smooth ε).add (correction_smooth ε)))
    (fun _ hx => corrected_pos hε hx) hw.continuous.continuousOn
    (hw.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffOn (fun x _ k => harmonic ε hcoef x k) (agrees ε)
  exact (ne_of_gt (OMA.Counterexample238755.positive_singular_volume ε)) hz
