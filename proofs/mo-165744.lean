import OMAStatements.S_mo_165744
import Mathlib

/-
Disproof. Counterexample: n = 2, the domain is the whole plane, f = the Euclidean norm.
The norm is convex and smooth away from the origin. For a direction a put
g_a(x) = <a, x> / |x| (the derivative of the norm along a) and
h_{a,b}(x) = <a, b> / |x| - <a, x> <x, b> / |x|^3 (the derivative of g_a along b).
g_a is bounded and |h_{a,b}(x)| <= 2 |a| |b| / |x|, which is locally integrable in dimension 2
(polar coordinates, integrableOn_fun_norm_addHaar). Integration by parts along a direction v is
obtained from the Mathlib statement for everywhere line-differentiable functions, applied to
the function cut off to zero on the line R v (a null set, invariant under translation by v):
every other line parallel to v misses the origin. Two integrations by parts give
int |x| d_b d_a phi = int h_{b,a} phi for every test function phi, so the hypothesis of the
statement holds, while the norm is not differentiable at the origin.
-/

open MeasureTheory

abbrev Mo165744E : Type := EuclideanSpace ℝ (Fin 2)

lemma mo165744_span_null (v : Mo165744E) :
    (volume : Measure Mo165744E) ((Submodule.span ℝ {v} : Submodule ℝ Mo165744E) : Set Mo165744E) = 0 := by
  apply Measure.addHaar_submodule
  intro h
  have h1 := finrank_span_le_card (R := ℝ) ({v} : Set Mo165744E)
  rw [h] at h1
  simp at h1

lemma mo165744_ibp (u w : Mo165744E → ℝ) (v : Mo165744E)
    (hu : ∀ x, x ≠ 0 → HasLineDerivAt ℝ u (w x) x v) (φ : Mo165744E → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hu_li : LocallyIntegrable u volume)
    (hw_li : LocallyIntegrable w volume) :
    ∫ x, u x * fderiv ℝ φ x v = - ∫ x, w x * φ x := by
  classical
  set S : Set Mo165744E := ((Submodule.span ℝ {v} : Submodule ℝ Mo165744E) : Set Mo165744E) with hS
  have hSnull : volume S = 0 := mo165744_span_null v
  have hvS : ∀ (x : Mo165744E) (t : ℝ), x + t • v ∈ S ↔ x ∈ S := by
    intro x t
    have hv : t • v ∈ (Submodule.span ℝ {v} : Submodule ℝ Mo165744E) :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    exact Submodule.add_mem_iff_left _ hv
  have hmem : ∀ᵐ x ∂(volume : Measure Mo165744E), x ∈ Sᶜ := compl_mem_ae_iff.mpr hSnull
  have hae : Sᶜ.indicator u =ᵐ[volume] u := by
    filter_upwards [hmem] with x hx
    simp [Set.indicator_of_mem hx]
  have hae' : Sᶜ.indicator w =ᵐ[volume] w := by
    filter_upwards [hmem] with x hx
    simp [Set.indicator_of_mem hx]
  have hline : ∀ x, HasLineDerivAt ℝ (Sᶜ.indicator u) (Sᶜ.indicator w x) x v := by
    intro x
    by_cases hx : x ∈ S
    · have h1 : (fun t : ℝ => Sᶜ.indicator u (x + t • v)) = fun _ => 0 := by
        funext t
        have : x + t • v ∈ S := (hvS x t).mpr hx
        simp [this]
      have h0 : Sᶜ.indicator w x = 0 := by simp [hx]
      rw [HasLineDerivAt, h1, h0]
      exact hasDerivAt_const _ _
    · have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx (Submodule.zero_mem _)
      have h1 : (fun t : ℝ => Sᶜ.indicator u (x + t • v)) = fun t => u (x + t • v) := by
        funext t
        have : x + t • v ∉ S := fun h => hx ((hvS x t).mp h)
        simp [this]
      have h0 : Sᶜ.indicator w x = w x := by simp [hx]
      rw [HasLineDerivAt, h1, h0]
      exact hu x hx0
  have hφ' : ∀ x, HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v := fun x =>
    ((hφ.differentiable (by norm_num)) x).hasFDerivAt.hasLineDerivAt v
  have hcont : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ φ x v) := hφc.fderiv_apply ℝ v
  have i1 : Integrable (fun x => w x * φ x) volume := by
    simpa [smul_eq_mul] using hw_li.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have i2 : Integrable (fun x => u x * fderiv ℝ φ x v) volume := by
    simpa [smul_eq_mul] using hu_li.integrable_smul_right_of_hasCompactSupport hcont hcs
  have i3 : Integrable (fun x => u x * φ x) volume := by
    simpa [smul_eq_mul] using hu_li.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have e1 : (fun x => Sᶜ.indicator w x * φ x) =ᵐ[volume] fun x => w x * φ x := by
    filter_upwards [hae'] with x hx
    rw [hx]
  have e2 : (fun x => Sᶜ.indicator u x * fderiv ℝ φ x v) =ᵐ[volume]
      fun x => u x * fderiv ℝ φ x v := by
    filter_upwards [hae] with x hx
    rw [hx]
  have e3 : (fun x => Sᶜ.indicator u x * φ x) =ᵐ[volume] fun x => u x * φ x := by
    filter_upwards [hae] with x hx
    rw [hx]
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Mo165744E))
    (f := Sᶜ.indicator u) (f' := Sᶜ.indicator w) (g := φ) (g' := fun x => fderiv ℝ φ x v) (v := v)
    (B := ContinuousLinearMap.mul ℝ ℝ) ?_ ?_ ?_ (fun x _ => hline x) (fun x _ => hφ' x)
  · simp only [ContinuousLinearMap.mul_apply'] at key
    rw [integral_congr_ae e1, integral_congr_ae e2] at key
    exact key
  · simp only [ContinuousLinearMap.mul_apply']
    exact i1.congr e1.symm
  · simp only [ContinuousLinearMap.mul_apply']
    exact i2.congr e2.symm
  · simp only [ContinuousLinearMap.mul_apply']
    exact i3.congr e3.symm

lemma mo165744_norm_fderiv {x : Mo165744E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Mo165744E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 : HasFDerivAt (fun y : Mo165744E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.sqrt (by positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp
  field_simp

noncomputable def mo165744_g (a : Mo165744E) (x : Mo165744E) : ℝ := ‖x‖⁻¹ * inner ℝ a x

noncomputable def mo165744_h (a b : Mo165744E) (x : Mo165744E) : ℝ :=
  ‖x‖⁻¹ * inner ℝ a b - inner ℝ a x * ((‖x‖ ^ 2)⁻¹ * (‖x‖⁻¹ * inner ℝ x b))

lemma mo165744_g_fderiv (a : Mo165744E) {x : Mo165744E} (hx : x ≠ 0) :
    HasFDerivAt (mo165744_g a)
      (‖x‖⁻¹ • innerSL ℝ a + (inner ℝ a x) • (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x))) x := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := mo165744_norm_fderiv hx
  have h2 : HasFDerivAt (fun y : Mo165744E => ‖y‖⁻¹) (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    (hasDerivAt_inv hx').comp_hasFDerivAt x h1
  have h3 : HasFDerivAt (fun y : Mo165744E => inner ℝ a y) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt
  exact h2.mul h3

lemma mo165744_norm_line (a : Mo165744E) {x : Mo165744E} (hx : x ≠ 0) :
    HasLineDerivAt ℝ (fun y : Mo165744E => ‖y‖) (mo165744_g a x) x a := by
  have := (mo165744_norm_fderiv hx).hasLineDerivAt a
  simpa [mo165744_g, real_inner_comm] using this

lemma mo165744_g_line (a b : Mo165744E) {x : Mo165744E} (hx : x ≠ 0) :
    HasLineDerivAt ℝ (mo165744_g a) (mo165744_h a b x) x b := by
  have := (mo165744_g_fderiv a hx).hasLineDerivAt b
  have e : mo165744_h a b x = (‖x‖⁻¹ • innerSL ℝ a
      + (inner ℝ a x) • (-(‖x‖ ^ 2)⁻¹ • (‖x‖⁻¹ • innerSL ℝ x))) b := by
    simp [mo165744_h]
    ring
  rw [e]
  exact this

lemma mo165744_g_bound (a x : Mo165744E) : ‖mo165744_g a x‖ ≤ ‖(‖a‖ : ℝ)‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mo165744_g]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [mo165744_g, norm_mul, norm_inv, norm_norm, norm_norm, Real.norm_eq_abs]
    calc ‖x‖⁻¹ * |inner ℝ a x| ≤ ‖x‖⁻¹ * (‖a‖ * ‖x‖) := by
          gcongr
          exact abs_real_inner_le_norm a x
      _ = ‖a‖ := by field_simp

lemma mo165744_g_locInt (a : Mo165744E) : LocallyIntegrable (mo165744_g a) volume := by
  refine (locallyIntegrable_const (‖a‖ : ℝ)).mono ?_ (ae_of_all _ (mo165744_g_bound a))
  exact (by unfold mo165744_g; fun_prop : Measurable (mo165744_g a)).aestronglyMeasurable

lemma mo165744_h_bound (a b x : Mo165744E) :
    ‖mo165744_h a b x‖ ≤ ‖((2 * ‖a‖ * ‖b‖) • fun y : Mo165744E => ‖y‖⁻¹) x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mo165744_h]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hi : 0 < ‖x‖⁻¹ := inv_pos.mpr hx'
    have h1 : |inner ℝ a b| ≤ ‖a‖ * ‖b‖ := abs_real_inner_le_norm a b
    have h2 : |inner ℝ a x| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm a x
    have h3 : |inner ℝ x b| ≤ ‖x‖ * ‖b‖ := abs_real_inner_le_norm x b
    have e1 : mo165744_h a b x = ‖x‖⁻¹ * inner ℝ a b
        - ‖x‖⁻¹ * ((inner ℝ a x * ‖x‖⁻¹) * (‖x‖⁻¹ * inner ℝ x b)) := by
      unfold mo165744_h
      field_simp
    have h4 : |inner ℝ a x * ‖x‖⁻¹| ≤ ‖a‖ := by
      rw [abs_mul, abs_of_pos hi]
      calc |inner ℝ a x| * ‖x‖⁻¹ ≤ ‖a‖ * ‖x‖ * ‖x‖⁻¹ := by gcongr
        _ = ‖a‖ := by field_simp
    have h5 : |‖x‖⁻¹ * inner ℝ x b| ≤ ‖b‖ := by
      rw [abs_mul, abs_of_pos hi]
      calc ‖x‖⁻¹ * |inner ℝ x b| ≤ ‖x‖⁻¹ * (‖x‖ * ‖b‖) := by gcongr
        _ = ‖b‖ := by field_simp
    have h6 : |(inner ℝ a x * ‖x‖⁻¹) * (‖x‖⁻¹ * inner ℝ x b)| ≤ ‖a‖ * ‖b‖ := by
      rw [abs_mul]
      gcongr
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [e1, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ‖a‖ * ‖b‖ * ‖x‖⁻¹)]
    calc |‖x‖⁻¹ * inner ℝ a b - ‖x‖⁻¹ * ((inner ℝ a x * ‖x‖⁻¹) * (‖x‖⁻¹ * inner ℝ x b))|
        ≤ |‖x‖⁻¹ * inner ℝ a b| + |‖x‖⁻¹ * ((inner ℝ a x * ‖x‖⁻¹) * (‖x‖⁻¹ * inner ℝ x b))| :=
          abs_sub _ _
      _ ≤ ‖x‖⁻¹ * (‖a‖ * ‖b‖) + ‖x‖⁻¹ * (‖a‖ * ‖b‖) := by
          rw [abs_mul, abs_mul ‖x‖⁻¹, abs_of_pos hi]
          gcongr
      _ = 2 * ‖a‖ * ‖b‖ * ‖x‖⁻¹ := by ring

lemma mo165744_inv_locInt : LocallyIntegrable (fun x : Mo165744E => ‖x‖⁻¹) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball (0 : Mo165744E)
  refine IntegrableOn.mono_set ?_ hr
  rw [integrableOn_fun_norm_addHaar (μ := (volume : Measure Mo165744E)) (f := fun y : ℝ => y⁻¹)]
  have hfin : Module.finrank ℝ Mo165744E = 2 := by simp
  rw [hfin]
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 0 r) volume :=
    ((continuous_const (y := (1 : ℝ))).locallyIntegrable.integrableOn_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := r))).mono_set Set.Ioo_subset_Icc_self
  refine hc.congr_fun ?_ measurableSet_Ioo
  intro y hy
  have hy0 : y ≠ 0 := hy.1.ne'
  simp
  field_simp

lemma mo165744_h_locInt (a b : Mo165744E) : LocallyIntegrable (mo165744_h a b) volume := by
  refine (mo165744_inv_locInt.smul (2 * ‖a‖ * ‖b‖)).mono ?_ (ae_of_all _ (mo165744_h_bound a b))
  exact (by unfold mo165744_h; fun_prop : Measurable (mo165744_h a b)).aestronglyMeasurable

lemma mo165744_identity (a b : Mo165744E) (φ : Mo165744E → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, ‖x‖ * fderiv ℝ (fun y => fderiv ℝ φ y a) x b = ∫ x, mo165744_h b a x * φ x := by
  have hψ : ContDiff ℝ 1 (fun y => fderiv ℝ φ y a) :=
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hψc : HasCompactSupport (fun y => fderiv ℝ φ y a) := hφc.fderiv_apply ℝ a
  have s1 := mo165744_ibp (fun x => ‖x‖) (mo165744_g b) b (fun x hx => mo165744_norm_line b hx)
    _ hψ hψc continuous_norm.locallyIntegrable (mo165744_g_locInt b)
  have s2 := mo165744_ibp (mo165744_g b) (mo165744_h b a) a
    (fun x hx => mo165744_g_line b a hx) φ (hφ.of_le (by norm_num)) hφc
    (mo165744_g_locInt b) (mo165744_h_locInt b a)
  rw [s1, s2, neg_neg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  intro H
  have key := H 2 Set.univ (fun x => ‖x‖) isOpen_univ convex_univ convexOn_univ_norm ?_
  · have hd : DifferentiableAt ℝ (fun x : Mo165744E => ‖x‖) 0 :=
      (key.differentiableOn (by simp)).differentiableAt Filter.univ_mem
    exact not_differentiableAt_norm_zero Mo165744E hd
  · intro i j
    refine ⟨mo165744_h (OMA.S_mo_165744.e j) (OMA.S_mo_165744.e i),
      (mo165744_h_locInt _ _).locallyIntegrableOn _, ?_⟩
    intro φ hφ hφc _
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by decide)
    simp only [Measure.restrict_univ]
    exact mo165744_identity (OMA.S_mo_165744.e i) (OMA.S_mo_165744.e j) φ hφ2 hφc
