import OMAStatements.S_mo_373545

open OMA.S_mo_373545
open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace MO373545

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def phi {n : ℕ} (x : E n) : ℝ := ‖x‖ ^ 2

lemma phi_eq_inner {n : ℕ} (x : E n) : phi x = inner ℝ x x :=
  (real_inner_self_eq_norm_sq x).symm

lemma phi_smooth {n : ℕ} : ContDiff ℝ ⊤ (@phi n) := by
  simp only [show @phi n = (fun x : E n => inner ℝ x x) from funext phi_eq_inner]
  exact (contDiff_id : ContDiff ℝ ⊤ (id : E n → E n)).inner ℝ contDiff_id

lemma phi_grad {n : ℕ} (x : E n) : gradient phi x = (2 : ℝ) • x := by
  apply HasGradientAt.gradient
  change HasFDerivAt phi ((InnerProductSpace.toDual ℝ (E n)) ((2 : ℝ) • x)) x
  have he : (InnerProductSpace.toDual ℝ (E n)) ((2 : ℝ) • x) =
      fderivInnerCLM ℝ (x, x) ∘SL
        (ContinuousLinearMap.id ℝ (E n)).prod (ContinuousLinearMap.id ℝ (E n)) := by
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_comm v x, two_mul]
  rw [he, show @phi n = (fun x : E n => inner ℝ x x) from funext phi_eq_inner]
  exact (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)

lemma grad_cont {n : ℕ} {f : E n → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp
    (hf.continuous_fderiv (by decide))

lemma int_cont {n : ℕ} {f : E n → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball 0 1) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E n) 1)).mono_set
    ball_subset_closedBall

lemma int_mul {n : ℕ} {f g : E n → ℝ} (hf : IntegrableOn f (ball 0 1) volume)
    (hg : Continuous g) : IntegrableOn (fun x => f x * g x) (ball 0 1) volume := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : E n) 1).bddAbove_image hg.norm.continuousOn
  have hh : ∀ᵐ x ∂(volume.restrict (ball (0 : E n) 1)), ‖g x‖ ≤ C := by
    refine (ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall ?_)
    exact fun x hx => hC ⟨x, ball_subset_closedBall hx, rfl⟩
  change Integrable _ _
  simpa only [mul_comm] using hf.bdd_mul hg.aestronglyMeasurable hh

lemma inv_int (n : ℕ) (hn : 3 ≤ n) :
    IntegrableOn (fun x : E n => (‖x‖ ^ 2)⁻¹) (ball 0 1) volume := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [integrableOn_fun_norm_addHaar (E := E n) volume
    (f := fun y : ℝ => (y ^ 2)⁻¹)]
  have he : Module.finrank ℝ (E n) - 1 = n - 3 + 2 := by
    simp
    omega
  have hi : IntegrableOn (fun y : ℝ => y ^ (n - 3)) (Ioo 0 1) volume :=
    ((continuous_id.pow (n - 3)).continuousOn.integrableOn_compact
      (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).mono_set Ioo_subset_Icc_self
  apply hi.congr
  refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall ?_)
  intro x hx
  have h0 : x ≠ 0 := ne_of_gt hx.1
  change x ^ (n - 3) = x ^ (Module.finrank ℝ (E n) - 1) * (x ^ 2)⁻¹
  rw [he, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), mul_one]

lemma tangent {a b p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) :
    a ^ p / p + a ^ (p - 1) * (b - a) ≤ |b| ^ p / p := by
  have hp0 : 0 < p := by linarith
  have hd := Real.hasDerivAt_rpow_const (x := a) (Or.inr hp.le)
  have hc := convexOn_rpow hp.le
  have hb : |b| ∈ Ici (0 : ℝ) := abs_nonneg b
  have h : p * a ^ (p - 1) * (|b| - a) ≤ |b| ^ p - a ^ p := by
    rcases lt_trichotomy a |b| with hlt | he | hgt
    · have h' := hc.le_slope_of_hasDerivAt (show a ∈ Ici 0 from ha) hb hlt hd
      rw [slope_def_field] at h'
      exact (le_div_iff₀ (sub_pos.mpr hlt)).mp h'
    · simp [he]
    · have h' := hc.slope_le_of_hasDerivAt hb (show a ∈ Ici 0 from ha) hgt hd
      rw [slope_def_field] at h'
      have h'' := (div_le_iff₀ (sub_pos.mpr hgt)).mp h'
      linarith only [h'']
  have hb' : a ^ (p - 1) * (b - a) ≤ a ^ (p - 1) * (|b| - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_abs_self b) _) (Real.rpow_nonneg ha _)
  apply le_trans (add_le_add_right hb' _)
  apply (le_div_iff₀ hp0).2
  rw [add_mul, div_mul_cancel₀ _ hp0.ne']
  nlinarith only [h]

lemma directional_ibp {n : ℕ} (f : E n → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (v : E n) (hv : ‖v‖ = 1) :
    (∫ x, inner ℝ v x * fderiv ℝ f x v) = -(∫ x, f x) := by
  let L : E n →L[ℝ] ℝ := innerSL ℝ v
  have hc : Continuous (fun x : E n => fderiv ℝ f x v) :=
    (hf.continuous_fderiv (by decide)).clm_apply continuous_const
  have hsc : HasCompactSupport (fun x : E n => fderiv ℝ f x v) :=
    (hs.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ => T v) (by simp)
  have hi {g : E n → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
      Integrable g volume := by
    exact hg.integrable_of_hasCompactSupport hgs
  have h := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (E n))) (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
    (f := fun x => L x) (g := f) (f' := fun _ => L) (g' := fderiv ℝ f)
    (hi (continuous_const.mul hf.continuous) hs.mul_left)
    (hi (L.continuous.mul hc) hsc.mul_left)
    (hi (L.continuous.mul hf.continuous) hs.mul_left)
    (fun _ _ => L.hasFDerivAt)
    (fun x _ => (hf.differentiable (by decide) x).hasFDerivAt)
  have hL : L v = 1 := by
    change inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  simpa [L, hL, show inner ℝ v v = 1 from hL] using h

lemma gradient_fderiv {n : ℕ} (f : E n → ℝ) (x v : E n) :
    inner ℝ (gradient f x) v = fderiv ℝ f x v :=
  InnerProductSpace.toDual_symm_apply

lemma grad_add {n : ℕ} {f g : E n → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : E n) :
    gradient (f + g) x = gradient f x + gradient g x := by
  change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (f + g) x) = _
  rw [fderiv_add (hf x) (hg x), map_add]
  rfl

lemma ball_ibp {n : ℕ} (f : E n → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (hU : tsupport f ⊆ ball 0 1) :
    (∫ x in ball (0 : E n) 1,
      (inner ℝ (gradient phi x) (gradient f x) + (2 * (n : ℝ)) * f x)) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hc (i : Fin n) : Continuous (fun x : E n =>
        inner ℝ (b i) x * fderiv ℝ f x (b i)) :=
      (innerSL ℝ (b i)).continuous.mul
        ((hf.continuous_fderiv (by decide)).clm_apply continuous_const)
    have hcs (i : Fin n) : HasCompactSupport (fun x : E n =>
        inner ℝ (b i) x * fderiv ℝ f x (b i)) := by
      have hh := (hs.fderiv ℝ).comp_left (g := fun T : E n →L[ℝ] ℝ => T (b i)) (by simp)
      exact hh.mul_left
    have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hs
    have hbi (i : Fin n) : Integrable (fun x : E n =>
        inner ℝ (b i) x * fderiv ℝ f x (b i)) volume :=
      (hc i).integrable_of_hasCompactSupport (hcs i)
    have he (x : E n) : inner ℝ (gradient phi x) (gradient f x) =
        2 * ∑ i, inner ℝ (b i) x * fderiv ℝ f x (b i) := by
      rw [phi_grad, real_inner_smul_left]
      congr 1
      rw [← b.sum_inner_mul_inner x (gradient f x)]
      apply Finset.sum_congr rfl
      intro i _
      rw [← gradient_fderiv, real_inner_comm x (b i)]
      rw [real_inner_comm (gradient f x) (b i), real_inner_comm (b i) (gradient f x)]
    simp_rw [he]
    rw [integral_add, integral_const_mul, integral_finsetSum, integral_const_mul]
    · simp [directional_ibp f hf hs _ (b.norm_eq_one _)]
      ring
    · exact fun i _ => hbi i
    · exact (integrable_finsetSum _ (fun i _ => hbi i)).const_mul _
    · exact hfi.const_mul _
  · intro x hx
    have hxs : x ∉ tsupport f := fun h => hx (hU h)
    have hz : f x = 0 := Function.notMem_support.mp (fun h => hxs (subset_tsupport f h))
    have hg : gradient f x = 0 := by
      change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ f x) = 0
      rw [fderiv_of_notMem_tsupport ℝ hxs, map_zero]
    simp [hz, hg]

noncomputable def density {n : ℕ} (p : ℝ) (R f : E n → ℝ) (x : E n) : ℝ :=
  (1 / 2 : ℝ) * (‖gradient f x‖ ^ 2 + R x * (f x) ^ 2) + |f x| ^ p / p

noncomputable def variation {n : ℕ} (p : ℝ) (R f : E n → ℝ) (x : E n) : ℝ :=
  inner ℝ (gradient phi x) (gradient f x) +
    R x * phi x * f x + (phi x) ^ (p - 1) * f x

lemma dens_int {n : ℕ} {p : ℝ} (hp : 0 ≤ p) {R f : E n → ℝ}
    (hR : IntegrableOn R (ball 0 1) volume) (hf : ContDiff ℝ 1 f) :
    IntegrableOn (density p R f) (ball 0 1) volume := by
  have h1 := int_cont ((grad_cont hf).norm.pow 2)
  have h2 := int_mul hR (hf.continuous.pow 2)
  have h3 := int_cont ((Real.continuous_rpow_const hp).comp hf.continuous.abs)
  exact ((h1.add h2).const_mul (1 / 2)).add (h3.div_const p)

lemma var_int {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {R f : E n → ℝ}
    (hR : IntegrableOn R (ball 0 1) volume) (hf : ContDiff ℝ 1 f) :
    IntegrableOn (variation p R f) (ball 0 1) volume := by
  have hφ : Continuous (@phi n) := phi_smooth.continuous
  have hφg : Continuous (gradient (@phi n)) :=
    grad_cont (phi_smooth.of_le le_top)
  have h1 := int_cont (hφg.inner (grad_cont hf))
  have h2 := int_mul (int_mul hR hφ) hf.continuous
  have h3 := int_cont (((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp hφ).mul
    hf.continuous)
  exact (h1.add h2).add h3

lemma dens_le {n : ℕ} {p : ℝ} (hp : 1 < p) {R f : E n → ℝ}
    (hf : Differentiable ℝ f) (x : E n) (hR : 0 ≤ R x) :
    density p R phi x + variation p R f x ≤ density p R (phi + f) x := by
  have ha : 0 ≤ phi x := sq_nonneg _
  have ht := tangent (b := phi x + f x) ha hp
  rw [add_sub_cancel_left] at ht
  have hg := sq_nonneg ‖gradient f x‖
  have hr := mul_nonneg hR (sq_nonneg (f x))
  unfold density variation
  rw [abs_of_nonneg ha, grad_add (phi_smooth.differentiable (by simp)) hf,
    norm_add_sq_real, Pi.add_apply]
  nlinarith only [ht, hg, hr]

lemma minimum {n : ℕ} {p : ℝ} (hp : 1 < p) {R f : E n → ℝ}
    (hR : IntegrableOn R (ball 0 1) volume) (hR₀ : ∀ x ∈ ball 0 1, 0 ≤ R x)
    (hf : ContDiff ℝ 1 f) (hvar : (∫ x in ball 0 1, variation p R f x) = 0) :
    (∫ x in ball 0 1, density p R phi x) ≤ ∫ x in ball 0 1, density p R (phi + f) x := by
  have hs : ContDiff ℝ 1 (@phi n) := phi_smooth.of_le le_top
  have h0 := dens_int (le_trans zero_le_one hp.le) hR hs
  have h1 := dens_int (le_trans zero_le_one hp.le) hR (hs.add hf)
  have hv := var_int hp.le hR hf
  have h := integral_mono_ae (h0.add hv) h1
    ((ae_restrict_iff' measurableSet_ball).2
      (Filter.Eventually.of_forall (fun x hx =>
        dens_le hp (hf.differentiable (by decide)) x (hR₀ x hx))))
  simp only [Pi.add_apply] at h
  rwa [integral_add h0 hv, hvar, add_zero] at h

lemma no_lower {n : ℕ} :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ᵐ x ∂(volume.restrict (ball (0 : E n) 1)), c ≤ phi x := by
  rintro ⟨c, hc, h⟩
  let V : Set (E n) := {x | phi x < c} ∩ ball 0 1
  have hv : IsOpen V := (isOpen_lt phi_smooth.continuous continuous_const).inter isOpen_ball
  have h0 : (0 : E n) ∈ V := by
    exact ⟨by simpa [phi] using hc, mem_ball_self zero_lt_one⟩
  have hm := hv.measure_pos (volume : Measure (E n)) ⟨0, h0⟩
  have hz : volume V = 0 := by
    have hh := (ae_restrict_iff' measurableSet_ball).1 h
    apply measure_mono_null _ (ae_iff.mp hh)
    exact fun x hx hx' => (not_le_of_gt hx.1) (hx' hx.2)
  exact hm.ne' hz

end MO373545

open MO373545

theorem OMA.solution : type_of% @OMA.S_mo_373545.main := by
  intro n hn
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let p : ℝ := (2 * (n : ℝ)) / ((n : ℝ) - 2)
  have hp : 2 < p := by
    apply (lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 2)).2
    linarith
  have hp' : 1 < p := by linarith
  let R : E n → ℝ := fun x => (2 * (n : ℝ)) * (phi x)⁻¹ - (phi x) ^ (p - 2)
  have hφ : Continuous (@phi n) := phi_smooth.continuous
  have hR : IntegrableOn R (ball 0 1) volume :=
    ((inv_int n hn).const_mul (2 * (n : ℝ))).sub
      (int_cont ((Real.continuous_rpow_const (sub_nonneg.mpr hp.le)).comp hφ))
  have hφ_le (x : E n) (hx : x ∈ closedBall 0 1) : phi x ≤ 1 := by
    have hh := mem_closedBall_zero_iff.mp hx
    dsimp [phi]
    nlinarith [norm_nonneg x]
  have hR₀ (x : E n) (hx : x ∈ ball 0 1) : 0 ≤ R x := by
    have hφ₀ : 0 ≤ phi x := sq_nonneg _
    by_cases h : x = 0
    · simp [R, h, phi, Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
    · have ha : 0 < phi x := pow_pos (norm_pos_iff.mpr h) _
      have hle := hφ_le x (ball_subset_closedBall hx)
      have hi : 1 ≤ (phi x)⁻¹ := (one_le_inv₀ ha).2 hle
      have hr := Real.rpow_le_one hφ₀ hle (sub_nonneg.mpr hp.le)
      have hj := mul_le_mul_of_nonneg_left hi (show 0 ≤ (2 * (n : ℝ)) by positivity)
      dsimp [R]
      linarith
  have he (x : E n) (h : x ≠ 0) : R x * phi x + (phi x) ^ (p - 1) = 2 * (n : ℝ) := by
    have ha : 0 < phi x := pow_pos (norm_pos_iff.mpr h) _
    have hr : (phi x) ^ (p - 1) = (phi x) ^ (p - 2) * phi x := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ha, Real.rpow_one]
    dsimp [R]
    rw [hr, sub_mul, mul_assoc (2 * (n : ℝ)), inv_mul_cancel₀ ha.ne', mul_one]
    ring
  have hweak (f : E n → ℝ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
      (hU : tsupport f ⊆ ball 0 1) :
      (∫ x in ball 0 1, variation p R f x) = 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hz : ∀ᵐ x ∂(volume : Measure (E n)), x ≠ 0 := by
      rw [ae_iff]
      simp
    rw [← ball_ibp f hf hs hU]
    apply integral_congr_ae
    filter_upwards [hz.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    unfold variation
    rw [add_assoc, ← add_mul, he x hx]
  have hcoef : ((n : ℝ) - 2) / (2 * (n : ℝ)) = 1 / p := by
    simp [p, div_eq_mul_inv]
  have hdens (f : E n → ℝ) : energy n R f = ∫ x in ball 0 1, density p R f x := by
    unfold energy density
    rw [hcoef]
    simp only [p, div_eq_mul_inv, one_mul, mul_comm]
  refine ⟨R, phi, hR, fun x hx => (by linarith [hR₀ x hx]), phi_smooth, ?_, ?_,
    hweak, ?_, no_lower⟩
  · exact fun x hx => ⟨sq_nonneg _, hφ_le x hx⟩
  · intro x hx
    have hh : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
    simp [phi, hh]
  · intro f hf hs hU
    rw [hdens, hdens]
    exact minimum hp' hR hR₀ hf (hweak f hf hs hU)
