import OMAStatements.S_mo_126323

/- Crux. For every n : ℕ, i j k l : Fin n, and r R : ℝ with 0 < r ≤ R,
the Lebesgue integral over {z : Space n | r ≤ ‖z‖ ∧ ‖z‖ < R} of
z_l times the second coordinate derivative ∂_k ∂_j of z ↦ z_i / ‖z‖^n
vanishes. -/

open OMA.S_mo_126323
open Filter MeasureTheory Set Metric
open scoped NNReal Topology BigOperators Pointwise ENNReal

namespace MO126323

private abbrev punctured (n : ℕ) : Set (Space n) := {0}ᶜ

private theorem isOpen_punctured (n : ℕ) : IsOpen (punctured n) :=
  isClosed_singleton.isOpen_compl

private theorem partial_smooth {n : ℕ} {m : WithTop ℕ∞} {g : Space n → ℝ}
    (h : ContDiffOn ℝ (m + 1) g (punctured n)) (v : Space n) :
    ContDiffOn ℝ m (fun z => fderiv ℝ g z v) (punctured n) :=
  (h.fderiv_of_isOpen (isOpen_punctured n) le_rfl).clm_apply contDiffOn_const

private theorem partial_scale {n : ℕ} {g : Space n → ℝ} {a c : ℝ}
    (ha : a ≠ 0) (h : ∀ z ≠ 0, g (a • z) = c * g z)
    {z : Space n} (hz : z ≠ 0) (v : Space n) :
    fderiv ℝ g (a • z) v = c / a * fderiv ℝ g z v := by
  have he : (fun x => g (a • x)) =ᶠ[𝓝 z] c • g := by
    filter_upwards [(isOpen_punctured n).mem_nhds (show z ∈ punctured n from hz)]
      with x hx
    exact h x hx
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_const_smul_field] at hh
  have hv := congrArg (fun L : Space n →L[ℝ] ℝ => L v) hh
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hv
  calc
    _ = (c * fderiv ℝ g z v) / a := (eq_div_iff ha).mpr (by simpa [mul_comm] using hv)
    _ = _ := by ring

private theorem kernel_smooth {n : ℕ} (i : Fin n) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (kernelComponent i) (punctured n) := by
  have hc : ContDiffOn ℝ m (fun z : Space n => z i) (punctured n) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn
  have hn : ContDiffOn ℝ m (fun z : Space n => ‖z‖ ^ n) (punctured n) :=
    (contDiffOn_id.norm ℝ fun _ hz => hz).pow n
  exact hc.div hn (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr hz))

private theorem kernel_scale {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 < a)
    (z : Space n) : kernelComponent i (a • z) = (a / a ^ n) * kernelComponent i z := by
  unfold kernelComponent
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  change a * z i / (a ^ n * ‖z‖ ^ n) = _
  rw [div_mul_div_comm]

private theorem partial1_scale {n : ℕ} (i j : Fin n) {a : ℝ} (ha : 0 < a)
    {z : Space n} (hz : z ≠ 0) :
    coordinateDerivative j (kernelComponent i) (a • z) =
      (a ^ n)⁻¹ * coordinateDerivative j (kernelComponent i) z := by
  unfold coordinateDerivative
  rw [partial_scale ha.ne' (fun x _ => kernel_scale i ha x) hz]
  congr 1
  field_simp

private theorem continuous_mul_off_zero {n : ℕ} {f g : Space n → ℝ}
    (hf : ContinuousOn f (punctured n)) (hg : Continuous g)
    (h0 : g =ᶠ[𝓝 0] 0) :
    Continuous (fun z => f z * g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [h0] with x hx
    simp [show g x = 0 from hx]
  · exact (hf.continuousAt ((isOpen_punctured n).mem_nhds (show z ∈ punctured n from hz))).mul
      hg.continuousAt

-- Integration by parts transfers the derivative onto the two scaled cutoffs.
-- Homogeneity and the volume scaling make their contributions equal.
private theorem cutoff_integral_zero {n : ℕ} {G χ : Space n → ℝ}
    (hG : ContDiffOn ℝ 1 G (punctured n))
    (hom : ∀ a : ℝ, 0 < a → ∀ z ≠ 0, G (a • z) = (a / a ^ n) * G z)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (hχ0 : χ =ᶠ[𝓝 0] 1) (v : Space n) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    (∫ z : Space n, fderiv ℝ G z v * (χ (R⁻¹ • z) - χ (r⁻¹ • z))) = 0 := by
  let χs (s : ℝ) (z : Space n) := χ (s⁻¹ • z)
  have hc (s : ℝ) : ContDiff ℝ 1 (χs s) := hχ.comp (contDiff_id.const_smul _)
  have hcs (s : ℝ) (hs : 0 < s) : HasCompactSupport (χs s) :=
    hχc.comp_smul (inv_ne_zero hs.ne')
  have he (s : ℝ) : χs s =ᶠ[𝓝 0] 1 := by
    have ht : Tendsto (fun z : Space n => s⁻¹ • z) (𝓝 0) (𝓝 0) :=
      by
        have h : Continuous (fun z : Space n => s⁻¹ • z) := by fun_prop
        simpa only [smul_zero] using (h.continuousAt (x := (0 : Space n))).tendsto
    exact ht.eventually hχ0
  let b := χs R - χs r
  have hb : ContDiff ℝ 1 b := (hc R).sub (hc r)
  have hbc : HasCompactSupport b := (hcs R hR).sub (hcs r hr)
  have hb0 : b =ᶠ[𝓝 0] 0 := by
    filter_upwards [he R, he r] with z h1 h2
    change χs R z - χs r z = 0
    rw [show χs R z = 1 from h1, show χs r z = 1 from h2, sub_self]
  have hbd0 : (fun z => fderiv ℝ b z v) =ᶠ[𝓝 0] 0 := by
    filter_upwards [hb0.fderiv (𝕜 := ℝ)] with z hz
    change fderiv ℝ b z = fderiv ℝ (fun _ : Space n => (0 : ℝ)) z at hz
    rw [hz]
    simp
  have hpart : ContinuousOn (fun z => fderiv ℝ G z v) (punctured n) :=
    (partial_smooth (m := 0) (by simpa using hG) v).continuousOn
  have hbd : Continuous (fun z => fderiv ℝ b z v) :=
    (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdis : ∀ z ∈ tsupport b, DifferentiableAt ℝ G z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr hb0) hz
    exact (hG.differentiableOn one_ne_zero).differentiableAt ((isOpen_punctured n).mem_nhds hz0)
  have hp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    ((continuous_mul_off_zero hpart hb.continuous hb0).integrable_of_hasCompactSupport
      hbc.mul_left)
    ((continuous_mul_off_zero hG.continuousOn hbd hbd0).integrable_of_hasCompactSupport
      (hbc.fderiv_apply ℝ v).mul_left)
    ((continuous_mul_off_zero hG.continuousOn hb.continuous hb0).integrable_of_hasCompactSupport
      hbc.mul_left)
    hdis (fun z _ => hb.differentiable one_ne_zero z)
  let D (s : ℝ) (z : Space n) := G z * fderiv ℝ (χs s) z v
  have hDi (s : ℝ) (hs : 0 < s) : Integrable (D s) := by
    apply (continuous_mul_off_zero hG.continuousOn
      (((hc s).continuous_fderiv one_ne_zero).clm_apply continuous_const) ?_).integrable_of_hasCompactSupport
      ((hcs s hs).fderiv_apply ℝ v).mul_left
    filter_upwards [(he s).fderiv (𝕜 := ℝ)] with z hz
    change fderiv ℝ (χs s) z = fderiv ℝ (fun _ : Space n => (1 : ℝ)) z at hz
    rw [hz]
    simp
  have hscale (s : ℝ) (hs : 0 < s) : (∫ z, D s z) = ∫ z, G z * fderiv ℝ χ z v := by
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n)) (D s) s
      (hR := hs.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have hpt (z : Space n) : D s (s • z) = (s ^ n)⁻¹ * (G z * fderiv ℝ χ z v) := by
      unfold D χs
      rw [fderiv_comp_smul, ContinuousLinearMap.smul_apply, inv_smul_smul₀ hs.ne', smul_eq_mul]
      by_cases hz : z = 0
      · subst z
        have hχd : fderiv ℝ χ (0 : Space n) = 0 := by
          rw [hχ0.fderiv_eq (𝕜 := ℝ)]
          simp
        simp [hχd]
      · rw [hom s hs z hz]
        field_simp
    simp_rw [hpt, integral_const_mul] at hcomp
    exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hs.ne')) hcomp).symm
  have hzero : (∫ z : Space n, G z * fderiv ℝ b z v) = 0 := by
    have heq (z : Space n) : G z * fderiv ℝ b z v = D R z - D r z := by
      change G z * fderiv ℝ (χs R - χs r) z v = _
      rw [fderiv_sub ((hc R).differentiable one_ne_zero z) ((hc r).differentiable one_ne_zero z)]
      simp [D, mul_sub]
    simp_rw [heq]
    rw [integral_sub (hDi R hR) (hDi r hr), hscale R hR, hscale r hr, sub_self]
  change (∫ z : Space n, fderiv ℝ G z v * b z) = 0
  rw [hzero] at hp
  exact neg_eq_zero.mp hp.symm


private abbrev annulus {n : ℕ} (r R : ℝ) : Set (Space n) :=
  {z | r ≤ ‖z‖ ∧ ‖z‖ < R}

private theorem measurableSet_annulus {n : ℕ} (r R : ℝ) :
    MeasurableSet (annulus (n := n) r R) :=
  (measurableSet_le measurable_const continuous_norm.measurable).inter
    (measurableSet_lt continuous_norm.measurable measurable_const)

private theorem integrableOn_shell {n : ℕ} {g : Space n → ℝ}
    (hg : ContinuousOn g (punctured n)) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
  have hclosed : IsClosed {z : Space n | r ≤ ‖z‖} :=
    isClosed_le continuous_const continuous_norm
  have hcompact : IsCompact {z : Space n | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    have h : {z : Space n | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} =
        closedBall 0 R ∩ {z : Space n | r ≤ ‖z‖} := by
      ext z; simp [and_comm]
    rw [h]
    exact (isCompact_closedBall _ _).inter_right hclosed
  apply (hg.mono ?_).integrableOn_compact hcompact
  intro z hz
  exact norm_ne_zero_iff.mp (hr.trans_le hz.1).ne'

private theorem integrableOn_annulus {n : ℕ} {g : Space n → ℝ}
    (hg : ContinuousOn g (punctured n)) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn g (annulus r R) :=
  (integrableOn_shell hg hr).mono_set (fun _ hz => ⟨hz.1, hz.2.le⟩)

-- Smooth cutoffs approaching the open balls recover the half-open annulus.
set_option maxHeartbeats 800000 in
private theorem derivative_annulus_zero {n : ℕ} {G : Space n → ℝ}
    (hG : ContDiffOn ℝ 1 G (punctured n))
    (hom : ∀ a : ℝ, 0 < a → ∀ z ≠ 0, G (a • z) = (a / a ^ n) * G z)
    (v : Space n) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ z in annulus r R, fderiv ℝ G z v) = 0 := by
  classical
  let t (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1 + 1)
  have t_half (m : ℕ) : (1 / 2 : ℝ) ≤ t m := by
    unfold t
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hh : (1 : ℝ) / ((m : ℝ) + 1 + 1) ≤ 1 / 2 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have t_lt (m : ℕ) : t m < 1 := sub_lt_self _ (by positivity)
  have ht : Tendsto t atTop (𝓝 1) := by
    have hk := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [t, Function.comp_def, Nat.cast_add] using (tendsto_const_nhds (x := (1 : ℝ))).sub hk
  let χ (m : ℕ) : ContDiffBump (0 : Space n) :=
    ⟨t m, 1, (by norm_num : (0 : ℝ) < 1/2).trans_le (t_half m), t_lt m⟩
  let D (z : Space n) := fderiv ℝ G z v
  let V (m : ℕ) (z : Space n) := D z * (χ m (R⁻¹ • z) - χ m (r⁻¹ • z))
  have hR := hr.trans_le hrR
  have hD : ContinuousOn D (punctured n) :=
    (partial_smooth (m := 0) (by simpa using hG) v).continuousOn
  have hDm : Measurable D := hD.measurable_of_countable_compl (by simp [punctured])
  have hone (s : ℝ) (hs : 0 < s) (m : ℕ) (z : Space n) (hz : ‖z‖ / s ≤ t m) :
      χ m (s⁻¹ • z) = 1 := by
    apply (χ m).one_of_mem_closedBall
    simpa [χ, norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_eq_inv_mul] using hz
  have hzero (s : ℝ) (hs : 0 < s) (m : ℕ) (z : Space n) (hz : s ≤ ‖z‖) :
      χ m (s⁻¹ • z) = 0 := by
    apply (χ m).zero_of_le_dist
    simpa [χ, norm_smul, Real.norm_eq_abs, abs_of_pos hs, div_eq_inv_mul] using
      (le_div_iff₀ hs).mpr (by simpa using hz : 1 * s ≤ ‖z‖)
  have hlim (s : ℝ) (hs : 0 < s) (z : Space n) :
      ∀ᶠ m in atTop, χ m (s⁻¹ • z) = if ‖z‖ < s then 1 else 0 := by
    by_cases hz : ‖z‖ < s
    · have hh : ‖z‖ / s < 1 := (div_lt_iff₀ hs).mpr (by simpa using hz)
      filter_upwards [ht.eventually (Ioi_mem_nhds hh)] with m hm
      exact (hone s hs m z (le_of_lt hm)).trans (if_pos hz).symm
    · exact Eventually.of_forall fun m => (hzero s hs m z (le_of_not_gt hz)).trans (if_neg hz).symm
  let B : Set (Space n) := {z | r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hbound : Integrable (B.indicator fun z => ‖D z‖) :=
    (integrable_indicator_iff hB).mpr (integrableOn_shell hD.norm (by positivity : 0 < r / 2))
  have hdom : Tendsto (fun m => ∫ z, V m z) atTop (𝓝 (∫ z, (annulus r R).indicator D z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (B.indicator fun z => ‖D z‖)
    · refine Eventually.of_forall fun m => ?_
      have hh (s : ℝ) : Continuous (fun z : Space n => χ m (s⁻¹ • z)) :=
        (χ m).continuous.comp (by fun_prop)
      exact (hDm.mul (((hh R).sub (hh r)).measurable)).aestronglyMeasurable
    · refine Eventually.of_forall fun m => Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ B
      · rw [indicator_of_mem hz, show V m z =
          D z * (χ m (R⁻¹ • z) - χ m (r⁻¹ • z)) from rfl, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(χ m).nonneg (x := R⁻¹ • z), (χ m).nonneg (x := r⁻¹ • z),
          (χ m).le_one (x := R⁻¹ • z), (χ m).le_one (x := r⁻¹ • z)]
      · rw [indicator_of_notMem hz]
        change ¬ (r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R) at hz
        rcases not_and_or.mp hz with hlo | hhi
        · have hn (s : ℝ) (hs : r ≤ s) : ‖z‖ / s ≤ t m := by
            apply le_trans _ (t_half m)
            apply (div_le_iff₀ (hr.trans_le hs)).mpr
            linarith [lt_of_not_ge hlo]
          simp [V, hone R hR m z (hn R hrR), hone r hr m z (hn r le_rfl)]
        · have hh : R ≤ ‖z‖ := (lt_of_not_ge hhi).le
          simp [V, hzero R hR m z hh, hzero r hr m z (hrR.trans hh)]
    · exact hbound
    · refine Eventually.of_forall fun z => ?_
      have hconst : Tendsto (fun _ : ℕ => (annulus r R).indicator D z) atTop
          (𝓝 ((annulus r R).indicator D z)) := tendsto_const_nhds
      apply hconst.congr'
      filter_upwards [hlim R hR z, hlim r hr z] with m h1 h2
      change (annulus r R).indicator D z = D z * (χ m (R⁻¹ • z) - χ m (r⁻¹ • z))
      rw [h1, h2]
      by_cases hzr : ‖z‖ < r
      · simp [annulus, hzr, hzr.trans_le hrR, not_le_of_gt hzr]
      · by_cases hzR : ‖z‖ < R <;> simp [annulus, hzr, hzR, le_of_not_gt hzr]
  have hz (m : ℕ) : (∫ z, V m z) = 0 :=
    cutoff_integral_zero hG hom (χ m).contDiff (χ m).hasCompactSupport
      (χ m).eventuallyEq_one v hr hR
  simp_rw [hz] at hdom
  rw [integral_indicator (measurableSet_annulus r R)] at hdom
  exact tendsto_nhds_unique hdom tendsto_const_nhds

private noncomputable abbrev hessian {n : ℕ} (i j k : Fin n) (z : Space n) :=
  coordinateDerivative k (coordinateDerivative j (kernelComponent i)) z

private theorem hessian_smooth {n : ℕ} (i j k : Fin n) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (hessian i j k) (punctured n) :=
  partial_smooth (partial_smooth (kernel_smooth i (m + 1 + 1)) _) _

private theorem kernel_annulus_zero {n : ℕ} (i j k l : Fin n) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    (∫ z : Space n in annulus r R, z l * hessian i j k z) = 0 := by
  let e := EuclideanSpace.single k (1 : ℝ)
  let P := coordinateDerivative j (kernelComponent i)
  let L := EuclideanSpace.proj (𝕜 := ℝ) l
  have hP : ContDiffOn ℝ 1 P (punctured n) := partial_smooth (kernel_smooth i (1 + 1)) _
  have hzP :
      (∫ z in annulus r R, P z) = 0 :=
    derivative_annulus_zero (kernel_smooth i 1) (fun a ha z _ => kernel_scale i ha z)
      (EuclideanSpace.single j 1) hr hrR
  let G (z : Space n) := L z * P z
  have hG : ContDiffOn ℝ 1 G (punctured n) :=
    L.contDiff.contDiffOn.mul hP
  have hGscale (a : ℝ) (ha : 0 < a) (z : Space n) (hz : z ≠ 0) :
      G (a • z) = (a / a ^ n) * G z := by
    unfold G P
    rw [map_smul, smul_eq_mul, partial1_scale i j ha hz, div_eq_mul_inv]
    ring
  have hcancel := derivative_annulus_zero hG hGscale e hr hrR
  have hderiv (z : Space n) (hz : z ∈ annulus r R) :
      fderiv ℝ G z e = z l * hessian i j k z + L e * P z := by
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hr.trans_le hz.1).ne'
    have hp := (hP.differentiableOn one_ne_zero).differentiableAt ((isOpen_punctured n).mem_nhds hz0)
    change fderiv ℝ (⇑L * P) z e = _
    rw [(L.hasFDerivAt.mul hp.hasFDerivAt).fderiv]
    simp [e, P, L, coordinateDerivative, mul_comm, add_comm]
  have h1 : IntegrableOn (fun z => z l * hessian i j k z) (annulus r R) :=
    integrableOn_annulus (L.continuous.continuousOn.mul (hessian_smooth i j k 0).continuousOn) hr
  have h2 : IntegrableOn (fun z => L e * P z) (annulus r R) :=
    (integrableOn_annulus hP.continuousOn hr).const_mul _
  rw [setIntegral_congr_fun (measurableSet_annulus r R) hderiv,
    integral_add h1 h2, integral_const_mul, hzP, mul_zero, add_zero] at hcancel
  exact hcancel


private theorem hessian_scale {n : ℕ} (i j k : Fin n) {a : ℝ} (ha : 0 < a)
    {z : Space n} (hz : z ≠ 0) :
    hessian i j k (a • z) = (a ^ (n + 1))⁻¹ * hessian i j k z := by
  change fderiv ℝ (coordinateDerivative j (kernelComponent i)) (a • z)
    (EuclideanSpace.single k 1) = _
  have h := partial_scale ha.ne' (fun x hx => partial1_scale i j ha hx) hz
    (EuclideanSpace.single k 1)
  rw [pow_succ, mul_inv]
  simpa [hessian, coordinateDerivative, div_eq_mul_inv] using h

private theorem homogeneous_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : Space n → E} (hg : ContinuousOn g (punctured n)) (p : ℕ)
    (hs : ∀ a : ℝ, 0 < a → ∀ z ≠ 0, g (a • z) = (a ^ p)⁻¹ • g z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≠ 0, ‖g z‖ ≤ C * ‖z‖ ^ (-(p : ℝ)) := by
  have hsub : sphere (0 : Space n) 1 ⊆ punctured n := by
    intro z hz
    have hh : ‖z‖ = 1 := by simpa using hz
    exact norm_ne_zero_iff.mp (hh.trans_ne one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Space n) 1).exists_bound_of_continuousOn (hg.mono hsub)
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  let u := ‖z‖⁻¹ • z
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hun : ‖u‖ = 1 := by
    simp [u, norm_smul, Real.norm_eq_abs, abs_of_pos hzn, hzn.ne']
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (hun.trans_ne one_ne_zero)
  have hzu : ‖z‖ • u = z := smul_inv_smul₀ hzn.ne' z
  have hh := congrArg norm (hs ‖z‖ hzn u hu)
  change ‖g (‖z‖ • u)‖ = ‖((‖z‖ ^ p)⁻¹ : ℝ) • g u‖ at hh
  rw [hzu, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hh
  rw [hh, Real.rpow_neg hzn.le, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((hC u (by simpa using hun)).trans (le_max_left _ _)) (by positivity)

private theorem hessian_bounds {n : ℕ} (i j k : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ z ≠ 0, ‖hessian i j k z‖ ≤ C * ‖z‖ ^ (-(n : ℝ) - 1)) ∧
      (∀ z w : Space n, z ≠ 0 → ‖w - z‖ ≤ ‖z‖ / 2 →
        ‖hessian i j k w - hessian i j k z‖ ≤
          C * ‖w - z‖ * ‖z‖ ^ (-(n : ℝ) - 2)) := by
  let H := hessian i j k
  obtain ⟨C₀, hC₀, h0⟩ := homogeneous_bound (hessian_smooth i j k 0).continuousOn
    (n + 1) (fun a ha z hz => hessian_scale i j k ha hz)
  have hD : ContinuousOn (fderiv ℝ H) (punctured n) :=
    ((hessian_smooth i j k (0 + 1)).fderiv_of_isOpen (isOpen_punctured n) (m := 0)
      le_rfl).continuousOn
  have hs (a : ℝ) (ha : 0 < a) (z : Space n) (hz : z ≠ 0) :
      fderiv ℝ H (a • z) = (a ^ (n + 2))⁻¹ • fderiv ℝ H z := by
    ext v
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
      partial_scale ha.ne' (fun x hx => hessian_scale i j k ha hx) hz v]
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ a (n + 1), pow_succ a n,
      mul_inv, mul_inv, div_eq_mul_inv]
    simp only [H, mul_inv]
  obtain ⟨C₁, hC₁, h1⟩ := homogeneous_bound hD (n + 2) hs
  let C₂ : ℝ := C₁ * 2 ^ ((n : ℝ) + 2)
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨C₀ + C₂, add_nonneg hC₀ hC₂, ?_, ?_⟩
  · intro z hz
    calc
      _ ≤ C₀ * ‖z‖ ^ (-(n : ℝ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one, neg_add_eq_sub] using h0 z hz
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro z w hz hw
    have hzn := norm_pos_iff.mpr hz
    let S := closedBall z (‖z‖ / 2)
    have hzS : z ∈ S := mem_closedBall_self (by positivity)
    have hwS : w ∈ S := by simpa [S, dist_eq_norm] using hw
    have hwlow (u : Space n) (hu : u ∈ S) : ‖z‖ / 2 ≤ ‖u‖ := by
      have he : ‖z‖ ≤ ‖u‖ + ‖u - z‖ := by
        have heq : u + (z - u) = z := by abel
        simpa only [heq, norm_sub_rev z u] using norm_add_le u (z - u)
      have ht : ‖u - z‖ ≤ ‖z‖ / 2 := by simpa [S, dist_eq_norm] using hu
      linarith
    have hne (u : Space n) (hu : u ∈ S) : u ≠ 0 :=
      norm_ne_zero_iff.mp ((by positivity : 0 < ‖z‖ / 2).trans_le (hwlow u hu)).ne'
    have hder (u : Space n) (hu : u ∈ S) : DifferentiableAt ℝ H u :=
      ((hessian_smooth i j k 1).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_punctured n).mem_nhds (hne u hu))
    have hbd (u : Space n) (hu : u ∈ S) :
        ‖fderiv ℝ H u‖ ≤ C₂ * ‖z‖ ^ (-(n : ℝ) - 2) := by
      calc
        _ ≤ C₁ * ‖u‖ ^ (-(n : ℝ) - 2) := by
          simpa [Nat.cast_add, neg_add_eq_sub] using h1 u (hne u hu)
        _ ≤ C₁ * (‖z‖ / 2) ^ (-(n : ℝ) - 2) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (hwlow u hu) (by linarith [Nat.cast_nonneg (α := ℝ) n] : -(n : ℝ) - 2 ≤ 0))
            hC₁
        _ = _ := by
          rw [Real.div_rpow hzn.le (by norm_num), show (-(n : ℝ) - 2) = -((n : ℝ) + 2) by ring,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          simp [C₂, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
    calc
      _ ≤ (C₂ * ‖z‖ ^ (-(n : ℝ) - 2)) * ‖w - z‖ :=
        (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le hder hbd hzS hwS
      _ ≤ _ := by
        rw [mul_right_comm C₂]
        gcongr
        linarith

private theorem linear_annulus_zero {n : ℕ} (i j k : Fin n) (L : Space n →L[ℝ] ℝ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ z in annulus r R, hessian i j k z * L z) = 0 := by
  classical
  have hsum (z : Space n) : ∑ l : Fin n, z l * L (EuclideanSpace.single l 1) = L z := by
    have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z)
    simpa using h
  have heq : (fun z : Space n => hessian i j k z * L z) =
      (fun z : Space n => ∑ l : Fin n, hessian i j k z * (z l * L (EuclideanSpace.single l 1))) :=
    funext fun z => by rw [← Finset.mul_sum, hsum]
  rw [heq, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro l _
    have h (z : Space n) : hessian i j k z * (z l * L (EuclideanSpace.single l 1)) =
        L (EuclideanSpace.single l 1) * (z l * hessian i j k z) := by ring
    simp_rw [h, integral_const_mul, kernel_annulus_zero i j k l hr hrR, mul_zero]
  · intro l _
    have hcoord : Continuous (fun z : Space n => z l) :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).continuous
    apply integrableOn_annulus _ hr
    exact (hessian_smooth i j k 0).continuousOn.mul
      (hcoord.continuousOn.mul continuousOn_const)

private theorem taylor_bound {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Space n → E} (hW : Differentiable ℝ W) {γ : ℝ≥0} {C : ℝ≥0}
    (hD : HolderWith C γ (fderiv ℝ W)) (x y : Space n) :
    ‖W y - W x - fderiv ℝ W x (y - x)‖ ≤
      (C : ℝ) * ‖y - x‖ ^ ((γ : ℝ) + 1) := by
  let L := fderiv ℝ W x
  let V (z : Space n) := W z - (W x + L (z - x))
  let S := closedBall x ‖y - x‖
  have hV (z : Space n) : HasFDerivAt V (fderiv ℝ W z - L) z := by
    exact (hW z).hasFDerivAt.sub ((L.hasFDerivAt.comp z (hasFDerivAt_sub_const x)).const_add (W x))
  have hbd (z : Space n) (hz : z ∈ S) : ‖fderiv ℝ W z - L‖ ≤ (C : ℝ) * ‖y - x‖ ^ (γ : ℝ) :=
    by simpa [dist_eq_norm, L] using hD.dist_le_of_le (show dist z x ≤ ‖y - x‖ from hz)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hV z).hasFDerivWithinAt) hbd (mem_closedBall_self (norm_nonneg _))
    (show y ∈ S by simp [S, dist_eq_norm])
  rw [Real.rpow_add_one' (norm_nonneg _) (by positivity : (γ : ℝ) + 1 ≠ 0), ← mul_assoc]
  simpa [V, L, sub_add_eq_sub_sub] using h


private abbrev exterior {n : ℕ} (r : ℝ) : Set (Space n) := {z | r ≤ ‖z‖}

private theorem measurableSet_exterior {n : ℕ} (r : ℝ) :
    MeasurableSet (exterior (n := n) r) :=
  measurableSet_le measurable_const continuous_norm.measurable

private theorem measurable_norm_rpow {n : ℕ} (p : ℝ) :
    Measurable (fun z : Space n => ‖z‖ ^ p) :=
  (continuous_norm.continuousOn.rpow_const
    (fun _ hz => Or.inl (norm_ne_zero_iff.mpr hz)) :
      ContinuousOn (fun z : Space n => ‖z‖ ^ p) (punctured n)).measurable_of_countable_compl
    (by simp [punctured])

private theorem integrableOn_ball_power {n : ℕ} (hn : 0 < n) {p r : ℝ} (hp : -(n : ℝ) < p) :
    IntegrableOn (fun z : Space n => ‖z‖ ^ p) (ball 0 r) := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := -p) (by rw [finrank_euclideanSpace_fin]; omega) ?_ ?_
    (measurable_norm_rpow p).aestronglyMeasurable
  · simp only [finrank_euclideanSpace_fin]; linarith
  · exact Eventually.of_forall fun z => by
      rw [neg_neg, one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private theorem integrableOn_exterior_power {n : ℕ} (hn : 0 < n) {p r : ℝ}
    (hp : p < -(n : ℝ)) (hr : 0 < r) :
    IntegrableOn (fun z : Space n => ‖z‖ ^ p) (exterior r) := by
  letI : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  rw [← integrable_indicator_iff (measurableSet_exterior r)]
  have heq (z : Space n) : (exterior r).indicator (fun z : Space n => ‖z‖ ^ p) z =
      (Ici r).indicator (fun t : ℝ => t ^ p) ‖z‖ := by
    by_cases hz : r ≤ ‖z‖
    · rw [indicator_of_mem (show z ∈ exterior r from hz),
        indicator_of_mem (show ‖z‖ ∈ Ici r from hz)]
    · rw [indicator_of_notMem (show z ∉ exterior r from hz),
        indicator_of_notMem (show ‖z‖ ∉ Ici r from hz)]
  rw [show (exterior r).indicator (fun z : Space n => ‖z‖ ^ p) =
    (fun z => (Ici r).indicator (fun t : ℝ => t ^ p) ‖z‖) from funext heq]
  rw [integrable_fun_norm_addHaar (volume : Measure (Space n))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  have h : IntegrableOn (fun t : ℝ => t ^ ((n : ℝ) - 1 + p)) (Ici r) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (integrableOn_Ioi_rpow_of_lt (by linarith) hr)
  have hz : Integrable (fun t => (Ici r).indicator (fun t : ℝ => t ^ ((n : ℝ) - 1 + p)) t) :=
    (integrable_indicator_iff measurableSet_Ici).2 h
  refine hz.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  by_cases htr : r ≤ t
  · simp only [mem_Ici, htr, indicator_of_mem]
    rw [← Real.rpow_natCast t (n - 1), ← Real.rpow_add ht]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
  · dsimp only
    rw [indicator_of_notMem (show t ∉ Ici r from htr),
      indicator_of_notMem (show t ∉ Ici r from htr), mul_zero]

private theorem integral_power_scale {n : ℕ} (S : Set (Space n)) {r : ℝ}
    (hr : 0 < r) (p : ℝ) :
    (∫ z in r • S, ‖z‖ ^ p) = (∫ z in S, ‖z‖ ^ p) * r ^ ((n : ℝ) + p) := by
  have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Space n))
    (fun z : Space n => ‖z‖ ^ p) S hr
  simp only [finrank_euclideanSpace_fin, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_eq_mul] at h
  simp_rw [Real.mul_rpow hr.le (norm_nonneg _), integral_const_mul] at h
  rw [Real.rpow_add hr, Real.rpow_natCast]
  calc
    _ = r ^ n * ((r ^ n)⁻¹ * ∫ z in r • S, ‖z‖ ^ p) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr.ne'), one_mul]
    _ = _ := by rw [← h]; ring

private theorem smul_ball_unit {n : ℕ} {r : ℝ} (hr : 0 < r) :
    r • ball (0 : Space n) 1 = ball 0 r := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr, inv_mul_eq_div, div_lt_iff₀ hr]

private theorem smul_exterior_unit {n : ℕ} {r : ℝ} (hr : 0 < r) :
    r • exterior (n := n) 1 = exterior r := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp [exterior, norm_smul, Real.norm_eq_abs, abs_of_pos hr, inv_mul_eq_div, le_div_iff₀ hr]

private theorem integral_ball_power {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℝ) :
    (∫ z : Space n in ball 0 r, ‖z‖ ^ p) =
      (∫ z : Space n in ball 0 1, ‖z‖ ^ p) * r ^ ((n : ℝ) + p) := by
  rw [← smul_ball_unit hr, integral_power_scale _ hr p]

private theorem integral_exterior_power {n : ℕ} {r : ℝ} (hr : 0 < r) (p : ℝ) :
    (∫ z : Space n in exterior r, ‖z‖ ^ p) =
      (∫ z : Space n in exterior 1, ‖z‖ ^ p) * r ^ ((n : ℝ) + p) := by
  rw [← smul_exterior_unit hr, integral_power_scale _ hr p]

private theorem tendsto_of_truncation_bound {U : ℝ → ℝ} {D γ : ℝ} (hγ : 0 < γ)
    (h : ∀ e r : ℝ, 0 < e → e ≤ r → ‖U e - U r‖ ≤ D * r ^ γ) :
    ∃ F : ℝ, Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 F) ∧
      ∀ r > 0, ‖F - U r‖ ≤ D * r ^ γ := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hsmall (a : ℝ) (ha : 0 < a) : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < a := by
    exact hpos.and
      (nhdsWithin_le_nhds (Iio_mem_nhds ha))
  have hD : Tendsto (fun r : ℝ => D * r ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (hi.rpow_const_nhds_zero hγ).const_mul D
  obtain ⟨F, hF⟩ : ∃ F : ℝ, Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 F) := by
    apply cauchy_map_iff_exists_tendsto.mp
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun δ hδ => ?_⟩
    have hδ' : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), D * r ^ γ < δ :=
      hD.eventually (Iio_mem_nhds hδ)
    let S := {r : ℝ | 0 < r ∧ D * r ^ γ < δ}
    have hS : S ∈ 𝓝[>] (0 : ℝ) := hpos.and hδ'
    refine ⟨U '' S, image_mem_map hS, ?_⟩
    rintro _ ⟨e, he, rfl⟩ _ ⟨r, hr, rfl⟩
    rw [dist_eq_norm]
    rcases le_total e r with hle | hle
    · exact (h e r he.1 hle).trans_lt hr.2
    · rw [norm_sub_rev]
      exact (h r e hr.1 hle).trans_lt he.2
  refine ⟨F, hF, fun r hr => ?_⟩
  apply le_of_tendsto ((hF.sub tendsto_const_nhds).norm)
  filter_upwards [hsmall r hr] with e he
  exact h e r he.1 he.2.le


private theorem reflection_embedding {n : ℕ} (x : Space n) :
    MeasurableEmbedding (fun y : Space n => x - y) := by
  let e : Space n ≃ₜ Space n :=
    { toFun := fun y => x - y
      invFun := fun y => x - y
      left_inv := fun y => sub_sub_cancel x y
      right_inv := fun y => sub_sub_cancel x y
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  exact e.measurableEmbedding

private theorem support_radius {n : ℕ} {f : Space n → ℝ} (hf : HasCompactSupport f)
    (x : Space n) : ∃ R : ℝ, ∀ z : Space n, R ≤ ‖z‖ → f (x - z) = 0 := by
  obtain ⟨R, hR⟩ := hf.exists_bound_of_continuousOn (f := fun y => x - y)
    (continuous_const.sub continuous_id).continuousOn
  refine ⟨R + 1, fun z hz => image_eq_zero_of_notMem_tsupport (fun h => ?_)⟩
  have hh := hR (x - z) h
  rw [sub_sub_cancel] at hh
  linarith

private noncomputable def remainderInput {n : ℕ}
    (W f : Space n → ℝ) (x z : Space n) :=
  (W x - W (x - z)) * f (x - z)

private theorem remainder_input_bound {n : ℕ} {W f : Space n → ℝ}
    {A : Space n → Space n →L[ℝ] ℝ} {γ M H T B : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hW : ∀ x y, ‖W x - W y‖ ≤ M * ‖x - y‖)
    (hf : ∀ x y, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ γ)
    (hA : ∀ x y, ‖W y - W x - A x (y - x)‖ ≤ T * ‖y - x‖ ^ (1 + γ))
    (hbf : ∀ x, ‖f x‖ ≤ B) {x z : Space n} (hz : z ≠ 0) :
    ‖remainderInput W f x z - (f x • A x) z‖ ≤ (M * H + T * B) * ‖z‖ ^ (1 + γ) := by
  have heq : x - (x - z) = z := sub_sub_cancel x z
  have hf' := hf (x - z) x
  rw [norm_sub_rev (x - z) x, heq] at hf'
  have hW' := hW x (x - z)
  rw [heq] at hW'
  have hA' := hA x (x - z)
  rw [show x - z - x = -z by abel, map_neg, norm_neg,
    show W (x - z) - W x - -A x z = -(W x - W (x - z) - A x z) by ring,
    norm_neg] at hA'
  rw [remainderInput, ContinuousLinearMap.smul_apply, smul_eq_mul,
    show (W x - W (x - z)) * f (x - z) - f x * A x z =
      (W x - W (x - z)) * (f (x - z) - f x) +
        (W x - W (x - z) - A x z) * f x by ring]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (M * ‖z‖) * (H * ‖z‖ ^ γ) + (T * ‖z‖ ^ (1 + γ)) * B := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hW' hf' (norm_nonneg _) (by positivity))
        (mul_le_mul hA' (hbf x) (norm_nonneg _) (by positivity))
    _ = _ := by
      rw [Real.rpow_add (norm_pos_iff.mpr hz), Real.rpow_one]
      ring

private theorem truncation_integrable {n : ℕ} {K W f : Space n → ℝ}
    (hK : ContinuousOn K (punctured n)) (hW : Continuous W) (hfc : Continuous f)
    (hf : HasCompactSupport f) (x : Space n) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z => K z * remainderInput W f x z) (exterior r) := by
  obtain ⟨R, hR⟩ := support_radius hf x
  have hc : Continuous (remainderInput W f x) :=
    (continuous_const.sub (hW.comp (continuous_const.sub continuous_id))).mul
      (hfc.comp (continuous_const.sub continuous_id))
  apply IntegrableOn.of_ae_sdiff_eq_zero
    (integrableOn_annulus (r := r) (R := R) (hK.mul hc.continuousOn) hr) (measurableSet_exterior r).nullMeasurableSet
  filter_upwards [] with z hz
  have h₂ : R ≤ ‖z‖ := le_of_not_gt (fun hl => hz.2 ⟨hz.1, hl⟩)
  simp [remainderInput, hR z h₂]

private theorem integral_norm_bound_subset {n : ℕ} {G P : Space n → ℝ}
    {s t : Set (Space n)} (hs : MeasurableSet s) (hst : s ⊆ t)
    (hP : IntegrableOn P t) (hn : ∀ z, 0 ≤ P z)
    (h : ∀ z ∈ s, ‖G z‖ ≤ P z) :
    ‖∫ z in s, G z‖ ≤ ∫ z in t, P z := by
  apply le_trans (norm_integral_le_of_norm_le (hP.mono_set hst) ((ae_restrict_iff' hs).2 ?_))
    (setIntegral_mono_set hP (Eventually.of_forall hn) hst.eventuallyLE)
  exact Eventually.of_forall h

-- Cancel the linear Taylor term before integrating the remainder.
private theorem truncation_difference {n : ℕ} (hn : 0 < n) (i j k : Fin n)
    {W f : Space n → ℝ} {γ C B : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hW : Continuous W) (hfc : Continuous f) (hf : HasCompactSupport f)
    (hK : ∀ z ≠ 0, ‖hessian i j k z‖ ≤ C * ‖z‖ ^ (-(n : ℝ) - 1))
    (L : Space n → Space n →L[ℝ] ℝ)
    (hL : ∀ x z, z ≠ 0 → ‖remainderInput W f x z - L x z‖ ≤ B * ‖z‖ ^ (1 + γ))
    (x : Space n) {e r : ℝ} (he : 0 < e) (her : e ≤ r) :
    ‖(∫ z in exterior e, hessian i j k z * remainderInput W f x z) -
      (∫ z in exterior r, hessian i j k z * remainderInput W f x z)‖ ≤
      (C * B * ∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))) * r ^ γ := by
  let K := hessian i j k
  let I := remainderInput W f x
  have hKs := (hessian_smooth i j k 0).continuousOn
  have hsub : exterior (n := n) r ⊆ exterior e := fun z hz => her.trans hz
  have heq : exterior (n := n) e \ exterior r = annulus e r := by
    ext z
    simp [exterior, annulus, not_le]
  have hi := truncation_integrable hKs hW hfc hf x he
  rw [← setIntegral_sdiff (measurableSet_exterior r) hi hsub, heq]
  have hIL : IntegrableOn (fun z => K z * L x z) (annulus e r) :=
    integrableOn_annulus (hKs.mul (L x).continuous.continuousOn) he
  have hIA : IntegrableOn (fun z => K z * I z) (annulus e r) :=
    hi.mono_set (fun z hz => hz.1)
  have hcancel : (∫ z in annulus e r, K z * L x z) = 0 := linear_annulus_zero i j k (L x) he her
  have hrewrite : (∫ z in annulus e r, K z * (I z - L x z)) =
      ∫ z in annulus e r, K z * I z := by
    simp_rw [mul_sub]
    rw [integral_sub hIA hIL, hcancel, sub_zero]
  change ‖∫ z in annulus e r, K z * I z‖ ≤ _
  rw [← hrewrite]
  have hp := integrableOn_ball_power hn (r := r) (p := γ - (n : ℝ)) (by linarith)
  calc
    _ ≤ ∫ z : Space n in ball 0 r, C * B * ‖z‖ ^ (γ - (n : ℝ)) := by
      apply integral_norm_bound_subset (measurableSet_annulus e r)
        (fun z hz => by simpa using hz.2) (hp.const_mul (C * B)) (fun _ => by positivity)
      intro z hz
      have hz' : z ≠ 0 := norm_ne_zero_iff.mp (he.trans_le hz.1).ne'
      rw [norm_mul]
      calc
        _ ≤ (C * ‖z‖ ^ (-(n : ℝ) - 1)) * (B * ‖z‖ ^ (1 + γ)) :=
          mul_le_mul (hK z hz') (hL x z hz') (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_mul_mul_comm, ← Real.rpow_add (norm_pos_iff.mpr hz')]
          congr 2
          ring
    _ = _ := by
      rw [integral_const_mul, integral_ball_power (he.trans_le her),
        show (n : ℝ) + (γ - (n : ℝ)) = γ by ring]
      ring

private abbrev centeredAnnulus {n : ℕ} (x : Space n) (r R : ℝ) :=
  (fun y => x - y) ⁻¹' annulus r R

private theorem centered_integral {n : ℕ} (x : Space n) (P : Space n → ℝ)
    (s : Set (Space n)) :
    (∫ y in (fun y => x - y) ⁻¹' s, P (x - y)) = ∫ z in s, P z :=
  (volume.measurePreserving_sub_left x).setIntegral_preimage_emb (reflection_embedding x) P s

private theorem centered_integrable {n : ℕ} (x : Space n) {P : Space n → ℝ}
    {s : Set (Space n)} (h : IntegrableOn P s) :
    IntegrableOn (fun y => P (x - y)) ((fun y => x - y) ⁻¹' s) :=
  ((volume.measurePreserving_sub_left x).integrableOn_comp_preimage
    (reflection_embedding x)).2 h

private theorem annulus_power_small {n : ℕ} (hn : 0 < n) {γ b d : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hb : 0 < b) (hd : 0 ≤ d) :
    (∫ z : Space n in annulus b (b + d), ‖z‖ ^ (γ - (n : ℝ))) ≤
      (∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))) * d ^ γ := by
  let P := fun z : Space n => ‖z‖ ^ (γ - (n : ℝ))
  have he : annulus (n := n) b (b + d) = ball 0 (b + d) \ ball 0 b := by
    ext z
    simp [annulus, not_lt, and_comm]
  have hi : IntegrableOn P (ball 0 (b + d)) :=
    integrableOn_ball_power hn (by linarith)
  have hsub := ball_subset_ball (show b ≤ b + d by linarith) (x := (0 : Space n))
  let J := ∫ z : Space n in ball 0 1, P z
  have hJ : 0 ≤ J := integral_nonneg fun _ => by dsimp [P]; positivity
  have hp : (n : ℝ) + (γ - ↑n) = γ := by ring
  change (∫ z in annulus b (b + d), P z) ≤ J * d ^ γ
  rw [he, setIntegral_sdiff measurableSet_ball hi hsub]
  dsimp only [P, J]
  rw [integral_ball_power (by linarith : 0 < b + d), integral_ball_power hb, hp, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hJ
  have hh := Real.rpow_add_le_add_rpow (a := b) (b := d) hb.le hd hγ.le hγ₁
  linarith

private theorem annulus_mismatch {n : ℕ} (x w : Space n) {a R d : ℝ}
    (hd : ‖x - w‖ ≤ d) {y : Space n}
    (hy : y ∈ centeredAnnulus x a R \ centeredAnnulus w a R) :
    y ∈ centeredAnnulus x a (a + d) ∨ y ∈ centeredAnnulus x (R - d) R := by
  have h₁ : a ≤ ‖x - y‖ ∧ ‖x - y‖ < R := hy.1
  have h₂ : ¬(a ≤ ‖w - y‖ ∧ ‖w - y‖ < R) := hy.2
  have h₃ := norm_sub_norm_le (x - y) (w - y)
  have h₄ := norm_sub_norm_le (w - y) (x - y)
  rw [show x - y - (w - y) = x - w by abel] at h₃
  rw [show w - y - (x - y) = w - x by abel, norm_sub_rev w x] at h₄
  by_cases h : a ≤ ‖w - y‖
  · exact Or.inr ⟨by linarith [le_of_not_gt (fun hh => h₂ ⟨h, hh⟩)], h₁.2⟩
  · exact Or.inl ⟨h₁.1, by linarith [lt_of_not_ge h]⟩

private theorem norm_integral_boundary {n : ℕ} (hn : 0 < n) {γ a R d C : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (ha : 0 < a) (hRd : 0 < R - d) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (x w : Space n) (hxw : ‖x - w‖ ≤ d) {G : Space n → ℝ}
    (hi : IntegrableOn G (centeredAnnulus x a R))
    (hG : ∀ y ∈ centeredAnnulus x a R, ‖G y‖ ≤ C * ‖x - y‖ ^ (γ - (n : ℝ))) :
    ‖∫ y in centeredAnnulus x a R \ centeredAnnulus w a R, G y‖ ≤
      2 * C * (∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))) * d ^ γ := by
  let S := centeredAnnulus x a R \ centeredAnnulus w a R
  let A := centeredAnnulus x a (a + d)
  let B := centeredAnnulus x (R - d) R
  let P (z : Space n) := C * ‖z‖ ^ (γ - (n : ℝ))
  have hm (b c : ℝ) (u : Space n) : MeasurableSet (centeredAnnulus u b c) :=
    (measurableSet_annulus b c).preimage (continuous_const.sub continuous_id).measurable
  have hS : MeasurableSet S := (hm a R x).diff (hm a R w)
  have hA : MeasurableSet A := hm a (a + d) x
  have hsubset : S \ A ⊆ B := fun y hy =>
    (annulus_mismatch x w hxw hy.1).resolve_left hy.2
  have hP (b c : ℝ) : IntegrableOn (fun y => P (x - y)) (centeredAnnulus x b c) := by
    apply centered_integrable
    apply IntegrableOn.mono_set (t := ball 0 c)
      ((integrableOn_ball_power hn (p := γ - (n : ℝ)) (by linarith)).const_mul C)
    intro z hz
    simpa using hz.2
  have hsmall (b : ℝ) (hb : 0 < b) :
      (∫ y in centeredAnnulus x b (b + d), P (x - y)) ≤
        C * ((∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))) * d ^ γ) := by
    rw [centered_integral x P (annulus b (b + d)), show P = (fun z => C * ‖z‖ ^ (γ - (n : ℝ))) from rfl,
      integral_const_mul]
    exact mul_le_mul_of_nonneg_left (annulus_power_small hn hγ hγ₁ hb hd) hC
  have hBsmall : (∫ y in B, P (x - y)) ≤
      C * ((∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))) * d ^ γ) := by
    simpa [B, show R - d + d = R by ring] using hsmall (R - d) hRd
  have hpos (y : Space n) : 0 ≤ P (x - y) := by dsimp [P]; positivity
  change ‖∫ y in S, G y‖ ≤ _
  rw [← integral_inter_add_sdiff (μ := volume) (f := G) (s := S) (t := A) hA
    (hi.mono_set (fun y hy => hy.1))]
  have h₁ := integral_norm_bound_subset (hS.inter hA) (fun y hy => hy.2) (hP a (a + d))
    hpos (fun y hy => hG y hy.1.1)
  have h₂ := integral_norm_bound_subset (hS.diff hA) hsubset (hP (R - d) R)
    hpos (fun y hy => hG y hy.1.1)
  exact (norm_add_le _ _).trans (by
    apply le_trans (add_le_add (h₁.trans (hsmall a ha)) (h₂.trans hBsmall))
    apply le_of_eq
    ring)

private noncomputable def adjusted {n : ℕ}
    (K W f : Space n → ℝ) (L : Space n →L[ℝ] ℝ) (x y : Space n) : ℝ :=
  K (x - y) * (remainderInput W f x (x - y) - L (x - y))

private theorem input_increment_bound {n : ℕ} {W f : Space n → ℝ}
    {A : Space n → Space n →L[ℝ] ℝ} {γ M H T B : ℝ}
    (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hW : ∀ x y, ‖W x - W y‖ ≤ M * ‖x - y‖)
    (hf : ∀ x y, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ γ)
    (hA : ∀ x y, ‖W y - W x - A x (y - x)‖ ≤ T * ‖y - x‖ ^ (1 + γ))
    (hbf : ∀ x, ‖f x‖ ≤ B)
    {x w y : Space n} (hd : 0 < ‖w - x‖) (hds : ‖w - x‖ ≤ ‖x - y‖) :
    ‖(W w - W x) * f y - (f x • A x) (w - x)‖ ≤
      (M * H + T * B) * ‖w - x‖ * ‖x - y‖ ^ γ := by
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul,
    show (W w - W x) * f y - f x * A x (w - x) =
      (W w - W x) * (f y - f x) + (W w - W x - A x (w - x)) * f x by ring]
  have hy := hf y x
  rw [norm_sub_rev y x] at hy
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ (M * ‖w - x‖) * (H * ‖x - y‖ ^ γ) +
        (T * ‖w - x‖ ^ (1 + γ)) * B := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul (hW w x) hy (norm_nonneg _) (by positivity))
        (mul_le_mul (hA x w) (hbf x) (norm_nonneg _) (by positivity))
    _ ≤ _ := by
      rw [Real.rpow_add hd, Real.rpow_one]
      have hp := Real.rpow_le_rpow hd.le hds hγ
      calc
        _ ≤ (M * ‖w - x‖) * (H * ‖x - y‖ ^ γ) +
            (T * (‖w - x‖ * ‖x - y‖ ^ γ)) * B := by gcongr
        _ = _ := by ring

private theorem input_delta_eq {n : ℕ} (W f : Space n → ℝ) (L : Space n →L[ℝ] ℝ)
    (x w y : Space n) :
    remainderInput W f w (w - y) - L (w - y) =
      (remainderInput W f x (x - y) - L (x - y)) +
        ((W w - W x) * f y - L (w - x)) := by
  have hh := L.map_add (x - y) (w - x)
  rw [show x - y + (w - x) = w - y by abel] at hh
  simp only [remainderInput, sub_sub_cancel, hh]
  ring

private theorem negative_power_of_half {s t p : ℝ} (hs : 0 < s) (ht : s / 2 ≤ t)
    (hp : p ≤ 0) : t ^ p ≤ 2 ^ (-p) * s ^ p := by
  calc
    _ ≤ (s / 2) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity) ht hp
    _ = _ := by
      rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      simp [div_eq_mul_inv, mul_comm]

private theorem positive_power_of_twice {s t p : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s ≤ 2 * t) (hp : 0 ≤ p) : s ^ p ≤ 2 ^ p * t ^ p :=
  (Real.rpow_le_rpow hs hst hp).trans_eq (Real.mul_rpow (by norm_num) ht)

private theorem adjusted_bounds {n : ℕ} {K W f : Space n → ℝ}
    {L : Space n → Space n →L[ℝ] ℝ} {γ B C : ℝ}
    (hγ : 0 < γ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : ∀ z ≠ 0, ‖K z‖ ≤ C * ‖z‖ ^ (-(n : ℝ) - 1))
    (hΔK : ∀ z w : Space n, z ≠ 0 → ‖w - z‖ ≤ ‖z‖ / 2 →
      ‖K w - K z‖ ≤ C * ‖w - z‖ * ‖z‖ ^ (-(n : ℝ) - 2))
    (hL : ∀ x z, z ≠ 0 → ‖remainderInput W f x z - L x z‖ ≤ B * ‖z‖ ^ (1 + γ))
    (hInc : ∀ x w y, 0 < ‖w - x‖ → ‖w - x‖ ≤ ‖x - y‖ →
      ‖(W w - W x) * f y - L x (w - x)‖ ≤ B * ‖w - x‖ * ‖x - y‖ ^ γ) :
    ∃ E D : ℝ, 0 ≤ E ∧ 0 ≤ D ∧
      (∀ x w y, 0 < ‖w - x‖ → 2 * ‖w - x‖ ≤ ‖w - y‖ →
        ‖adjusted K W f (L x) w y‖ ≤ E * ‖w - y‖ ^ (γ - (n : ℝ))) ∧
      (∀ x y, x ≠ y →
        ‖adjusted K W f (L x) x y‖ ≤ E * ‖x - y‖ ^ (γ - (n : ℝ))) ∧
      (∀ x w y, 0 < ‖w - x‖ → 2 * ‖w - x‖ ≤ ‖x - y‖ →
        ‖adjusted K W f (L x) w y - adjusted K W f (L x) x y‖ ≤
          D * ‖w - x‖ * ‖x - y‖ ^ (γ - (n : ℝ) - 1)) := by
  let U : ℝ := 2 ^ (1 + γ) + 2 ^ γ
  let V : ℝ := 2 ^ ((n : ℝ) + 1)
  have hU : 1 ≤ U := by
    have h₁ : 1 ≤ (2 : ℝ) ^ (1 + γ) := Real.one_le_rpow (by norm_num) (by positivity)
    have h₂ : 0 ≤ (2 : ℝ) ^ γ := by positivity
    dsimp [U]
    linarith
  refine ⟨C * B * U, C * B * (1 + V), by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x w y hd ht
    let s := ‖x - y‖
    let t := ‖w - y‖
    let d := ‖w - x‖
    have hst := norm_sub_norm_le (x - y) (w - y)
    have hts := norm_sub_norm_le (w - y) (x - y)
    rw [show x - y - (w - y) = x - w by abel, norm_sub_rev x w] at hst
    rw [show w - y - (x - y) = w - x by abel] at hts
    have hds : d ≤ s := by change t - s ≤ d at hts; linarith
    have hst' : s ≤ 2 * t := by change s - t ≤ d at hst; linarith
    have ht' : 0 < t := by linarith
    have hs' : 0 < s := hd.trans_le hds
    have hLp := hL x (x - y) (norm_ne_zero_iff.mp hs'.ne')
    have hIp := hInc x w y hd hds
    have h₁ := positive_power_of_twice hs'.le ht'.le hst' (by positivity : 0 ≤ 1 + γ)
    have h₂ := positive_power_of_twice hs'.le ht'.le hst' hγ.le
    have hI : ‖remainderInput W f w (w - y) - L x (w - y)‖ ≤ B * U * t ^ (1 + γ) := by
      rw [input_delta_eq W f (L x) x w y]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ B * s ^ (1 + γ) + B * d * s ^ γ := add_le_add hLp hIp
        _ ≤ B * (2 ^ (1 + γ) * t ^ (1 + γ)) +
            B * t * (2 ^ γ * t ^ γ) := by
          have hdt : d ≤ t := by linarith
          gcongr
        _ = _ := by
          rw [Real.rpow_add ht', Real.rpow_one]
          dsimp [U]
          ring
    rw [adjusted, norm_mul]
    calc
      _ ≤ (C * t ^ (-(n : ℝ) - 1)) * (B * U * t ^ (1 + γ)) :=
        mul_le_mul (hK _ (norm_ne_zero_iff.mp ht'.ne')) hI (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm C, ← Real.rpow_add ht',
          show -(n : ℝ) - 1 + (1 + γ) = γ - (n : ℝ) by ring]
        ring
  · intro x y hxy
    have hs : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    rw [adjusted, norm_mul]
    calc
      _ ≤ (C * ‖x - y‖ ^ (-(n : ℝ) - 1)) * (B * ‖x - y‖ ^ (1 + γ)) :=
        mul_le_mul (hK _ (sub_ne_zero.mpr hxy)) (hL _ _ (sub_ne_zero.mpr hxy))
          (norm_nonneg _) (by positivity)
      _ = C * B * ‖x - y‖ ^ (γ - (n : ℝ)) := by
        rw [mul_mul_mul_comm, ← Real.rpow_add hs]
        congr 2
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hU) (by positivity)
  · intro x w y hd hh
    let s := ‖x - y‖
    let t := ‖w - y‖
    let d := ‖w - x‖
    have hs : 0 < s := by change 2 * d ≤ s at hh; linarith
    have ht := norm_sub_norm_le (x - y) (w - y)
    rw [show x - y - (w - y) = x - w by abel, norm_sub_rev x w] at ht
    change s - t ≤ d at ht
    have ht' : s / 2 ≤ t := by change 2 * d ≤ s at hh; linarith
    have htpos : 0 < t := by linarith
    have hds : d ≤ s := by change 2 * d ≤ s at hh; linarith
    have hKd := hΔK (x - y) (w - y) (norm_ne_zero_iff.mp hs.ne')
    rw [show w - y - (x - y) = w - x by abel] at hKd
    have hK' : ‖K (w - y)‖ ≤ C * V * s ^ (-(n : ℝ) - 1) := by
      have hp := negative_power_of_half hs ht' (show -(n : ℝ) - 1 ≤ 0 by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [show -(-(n : ℝ) - 1) = (n : ℝ) + 1 by ring] at hp
      exact (hK _ (norm_ne_zero_iff.mp htpos.ne')).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hp hC)
    let X := remainderInput W f x (x - y) - L x (x - y)
    let I := (W w - W x) * f y - L x (w - x)
    have heq : adjusted K W f (L x) w y - adjusted K W f (L x) x y =
        (K (w - y) - K (x - y)) * X + K (w - y) * I := by
      unfold adjusted
      rw [input_delta_eq W f (L x) x w y]
      dsimp [X, I]
      ring
    rw [heq]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ (C * d * s ^ (-(n : ℝ) - 2)) * (B * s ^ (1 + γ)) +
          (C * V * s ^ (-(n : ℝ) - 1)) * (B * d * s ^ γ) := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (hKd (by change 2 * d ≤ s at hh; change d ≤ s / 2; linarith))
            (hL _ _ (norm_ne_zero_iff.mp hs.ne')) (norm_nonneg _) (by positivity))
          (mul_le_mul hK' (hInc x w y hd hds) (norm_nonneg _) (by positivity))
      _ = _ := by
        rw [mul_mul_mul_comm (C * d), mul_mul_mul_comm (C * V), ← Real.rpow_add hs,
          ← Real.rpow_add hs, show -(n : ℝ) - 2 + (1 + γ) = γ - (n : ℝ) - 1 by ring,
          show -(n : ℝ) - 1 + γ = γ - (n : ℝ) - 1 by ring]
        ring

private noncomputable def scalarCutoff {n : ℕ} (K W f : Space n → ℝ)
    (x : Space n) (r : ℝ) : ℝ :=
  ∫ z in exterior r, K z * remainderInput W f x z

private theorem adjusted_integrable {n : ℕ} {K W f : Space n → ℝ}
    (hK : ContinuousOn K (punctured n)) (hW : Continuous W) (hf : Continuous f)
    (L : Space n →L[ℝ] ℝ) (x : Space n) {a R : ℝ} (ha : 0 < a) :
    IntegrableOn (adjusted K W f L x) (centeredAnnulus x a R) := by
  apply centered_integrable x (P := fun z => K z * (remainderInput W f x z - L z))
    (s := annulus a R)
  have hc : Continuous (remainderInput W f x) :=
    (continuous_const.sub (hW.comp (continuous_const.sub continuous_id))).mul
      (hf.comp (continuous_const.sub continuous_id))
  exact integrableOn_annulus (hK.mul (hc.sub L.continuous).continuousOn) ha

-- Compact support permits a finite outer radius at either center.
-- The same linear map can be subtracted at both centers by cancellation.
private theorem integral_adjusted_eq {n : ℕ} (i j k : Fin n) {W f : Space n → ℝ}
    (hW : Continuous W) (hfc : Continuous f) (hf : HasCompactSupport f)
    (L : Space n →L[ℝ] ℝ) (x : Space n) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R)
    (hR : ∀ z : Space n, R ≤ ‖z‖ → f (x - z) = 0) :
    (∫ y in centeredAnnulus x a R, adjusted (hessian i j k) W f L x y) =
      scalarCutoff (hessian i j k) W f x a := by
  let K := hessian i j k
  let I := remainderInput W f x
  have hK := (hessian_smooth i j k 0).continuousOn
  have hi := truncation_integrable hK hW hfc hf x ha
  have hsub : annulus (n := n) a R ⊆ exterior a := fun z hz => hz.1
  have h₁ : IntegrableOn (fun z => K z * I z) (annulus a R) := hi.mono_set hsub
  have h₂ : IntegrableOn (fun z => K z * L z) (annulus a R) :=
    integrableOn_annulus (hK.mul L.continuous.continuousOn) ha
  have hzero : (∫ z in annulus a R, K z * L z) = 0 := linear_annulus_zero i j k L ha haR
  unfold adjusted
  change (∫ y in centeredAnnulus x a R, (fun z => K z * (I z - L z)) (x - y)) = _
  rw [centered_integral x (fun z => K z * (I z - L z)) (annulus a R)]
  simp_rw [mul_sub]
  rw [integral_sub h₁ h₂, hzero, sub_zero, scalarCutoff]
  symm
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_exterior a).nullMeasurableSet hsub
  filter_upwards [] with z hz
  have hh : R ≤ ‖z‖ := le_of_not_gt (fun h => hz.2 ⟨hz.1, h⟩)
  simp [I, remainderInput, hR z hh]

-- The common region uses the kernel difference. Each unmatched region
-- lies in two thin annuli, one at each radial boundary.
private theorem truncated_holder_bound {n : ℕ} (hn : 0 < n) (i j k : Fin n)
    {W f : Space n → ℝ} {L : Space n → Space n →L[ℝ] ℝ} {γ E D : ℝ}
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hW : Continuous W) (hfc : Continuous f) (hf : HasCompactSupport f)
    (hsize' : ∀ x w y : Space n, 0 < ‖w - x‖ → 2 * ‖w - x‖ ≤ ‖w - y‖ →
      ‖adjusted (hessian i j k) W f (L x) w y‖ ≤ E * ‖w - y‖ ^ (γ - (n : ℝ)))
    (hsize : ∀ x y : Space n, x ≠ y →
      ‖adjusted (hessian i j k) W f (L x) x y‖ ≤ E * ‖x - y‖ ^ (γ - (n : ℝ)))
    (hdiff : ∀ x w y : Space n, 0 < ‖w - x‖ → 2 * ‖w - x‖ ≤ ‖x - y‖ →
      ‖adjusted (hessian i j k) W f (L x) w y -
        adjusted (hessian i j k) W f (L x) x y‖ ≤
        D * ‖w - x‖ * ‖x - y‖ ^ (γ - (n : ℝ) - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x w : Space n, w ≠ x →
      ‖scalarCutoff (hessian i j k) W f w (2 * ‖w - x‖) -
        scalarCutoff (hessian i j k) W f x (2 * ‖w - x‖)‖ ≤ C * ‖w - x‖ ^ γ := by
  let K := hessian i j k
  let J := ∫ z : Space n in ball 0 1, ‖z‖ ^ (γ - (n : ℝ))
  let Q := ∫ z : Space n in exterior 1, ‖z‖ ^ (γ - (n : ℝ) - 1)
  have hJ : 0 ≤ J := integral_nonneg (fun z => by positivity)
  have hQ : 0 ≤ Q := integral_nonneg (fun z => by positivity)
  refine ⟨4 * E * J + D * Q * 2 ^ (γ - 1), by positivity, fun x w hxw => ?_⟩
  let d := ‖w - x‖
  let a := 2 * d
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
  have ha : 0 < a := by positivity
  obtain ⟨R₁, hR₁⟩ := support_radius hf x
  obtain ⟨R₂, hR₂⟩ := support_radius hf w
  let R := max (max R₁ R₂) (a + d)
  have hR : a + d ≤ R := le_max_right _ _
  have haR : a ≤ R := by linarith
  have hRd : 0 < R - d := by linarith
  let S := centeredAnnulus x a R
  let T := centeredAnnulus w a R
  let G := adjusted K W f (L x) x
  let G' := adjusted K W f (L x) w
  have hK := (hessian_smooth i j k 0).continuousOn
  have hS : MeasurableSet S :=
    (measurableSet_annulus a R).preimage (continuous_const.sub continuous_id).measurable
  have hT : MeasurableSet T :=
    (measurableSet_annulus a R).preimage (continuous_const.sub continuous_id).measurable
  have hiS : IntegrableOn G S := adjusted_integrable hK hW hfc (L x) x ha
  have hiT : IntegrableOn G' T := adjusted_integrable hK hW hfc (L x) w ha
  have hTx : ‖∫ y in T \ S, G' y‖ ≤ 2 * E * J * d ^ γ := by
    apply norm_integral_boundary hn hγ hγ₁.le ha hRd hd.le hE w x le_rfl hiT
    exact fun y hy => hsize' x w y hd hy.1
  have hSx : ‖∫ y in S \ T, G y‖ ≤ 2 * E * J * d ^ γ := by
    apply norm_integral_boundary hn hγ hγ₁.le ha hRd hd.le hE x w
      (by rw [norm_sub_rev]) hiS
    intro y hy
    exact hsize x y (sub_ne_zero.mp (norm_ne_zero_iff.mp (ha.trans_le hy.1).ne'))
  have hI : ‖∫ y in S ∩ T, G' y - G y‖ ≤ D * Q * 2 ^ (γ - 1) * d ^ γ := by
    let P (z : Space n) := D * d * ‖z‖ ^ (γ - (n : ℝ) - 1)
    have hp : IntegrableOn P (exterior a) :=
      (integrableOn_exterior_power hn (r := a) (p := γ - (n : ℝ) - 1) (by linarith) ha).const_mul (D * d)
    calc
      _ ≤ ∫ y in (fun y => x - y) ⁻¹' exterior a, P (x - y) :=
        integral_norm_bound_subset (hS.inter hT) (fun y hy => hy.1.1)
          (centered_integrable x hp) (fun y => by dsimp [P]; positivity)
          (fun y hy => hdiff x w y hd hy.1.1)
      _ = _ := by
        rw [centered_integral x P (exterior a)]
        dsimp only [P]
        rw [integral_const_mul, integral_exterior_power ha,
          show (n : ℝ) + (γ - ↑n - 1) = γ - 1 by ring]
        change D * d * (Q * (2 * d) ^ (γ - 1)) = _
        rw [Real.mul_rpow (by norm_num) hd.le]
        calc
          _ = D * Q * 2 ^ (γ - 1) * (d ^ (γ - 1) * d ^ (1 : ℝ)) := by
            rw [Real.rpow_one]
            ring
          _ = _ := by rw [← Real.rpow_add hd, sub_add_cancel]
  have heqS : (∫ y in S, G y) = scalarCutoff K W f x a :=
    integral_adjusted_eq i j k hW hfc hf (L x) x ha haR
      (fun z hz => hR₁ z ((le_max_left R₁ R₂).trans ((le_max_left _ _).trans hz)))
  have heqT : (∫ y in T, G' y) = scalarCutoff K W f w a :=
    integral_adjusted_eq i j k hW hfc hf (L x) w ha haR
      (fun z hz => hR₂ z ((le_max_right R₁ R₂).trans ((le_max_left _ _).trans hz)))
  change ‖scalarCutoff K W f w a - scalarCutoff K W f x a‖ ≤ _
  rw [← heqT, ← heqS, ← integral_inter_add_sdiff hS hiT,
    ← integral_inter_add_sdiff hT hiS, inter_comm T S]
  let A := ∫ y in S ∩ T, G' y
  let B := ∫ y in S ∩ T, G y
  let U := ∫ y in T \ S, G' y
  let V := ∫ y in S \ T, G y
  change ‖(A + U) - (B + V)‖ ≤ _
  have hh : ‖A - B‖ ≤ D * Q * 2 ^ (γ - 1) * d ^ γ := by
    exact (integral_sub (hiT.mono_set inter_subset_right) (hiS.mono_set inter_subset_left)) ▸ hI
  rw [show (A + U) - (B + V) = (A - B) + (U - V) by abel]
  have hh' := (norm_add_le (A - B) (U - V)).trans
    (add_le_add hh ((norm_sub_le U V).trans (add_le_add hTx hSx)))
  exact hh'.trans_eq (by ring)

private theorem holder_of_norm_bound {n : ℕ} {F : Space n → ℝ} {γ : ℝ≥0}
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y, ‖F x - F y‖ ≤ C * ‖x - y‖ ^ (γ : ℝ)) :
    HolderWith (NNReal.mk C hC) γ F := by
  intro x y
  rw [edist_dist (F x) (F y), edist_dist x y, ← ENNReal.ofReal_eq_coe_nnreal hC]
  have hd : dist (F x) (F y) ≤ C * dist x y ^ (γ : ℝ) := by
    simpa only [dist_eq_norm] using h x y
  have he : ENNReal.ofReal (dist x y) ^ (γ : ℝ) =
      ENNReal.ofReal (dist x y ^ (γ : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg γ.2
  calc
    _ ≤ ENNReal.ofReal (C * dist x y ^ (γ : ℝ)) := ENNReal.ofReal_le_ofReal hd
    _ = _ := (ENNReal.ofReal_mul hC).trans (congrArg (ENNReal.ofReal C * ·) he.symm)

private theorem scalar_pv {n : ℕ} (i j k : Fin n) {γ : ℝ≥0}
    (hγ : 0 < γ) (hγ₁ : γ < 1) {Y : Space n → Space n} {f : Space n → ℝ}
    (hf : HasCompactSupport f) {H T : ℝ≥0} (hfc : HolderWith H γ f)
    (hY : Differentiable ℝ Y) {M : ℝ} (hM : ∀ x, ‖fderiv ℝ Y x‖ ≤ M)
    (hT : HolderWith T γ (fderiv ℝ Y)) :
    ∃ F : Space n → ℝ, (∀ x, Tendsto
      (scalarCutoff (hessian i j k) (fun x => Y x k) f x) (𝓝[>] (0 : ℝ)) (𝓝 (F x))) ∧
      ∃ C : ℝ≥0, HolderWith C γ F := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hγ' : 0 < (γ : ℝ) := by exact_mod_cast hγ
  have hγ₁' : (γ : ℝ) < 1 := by exact_mod_cast hγ₁
  let K := hessian i j k
  let W (x : Space n) := Y x k
  let A (x : Space n) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).comp (fderiv ℝ Y x)
  let L (x : Space n) := f x • A x
  have hMc : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hWc : Continuous W := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp hY.continuous
  have hW (x y : Space n) : ‖W x - W y‖ ≤ M * ‖x - y‖ := by
    have hh := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (f := Y) (fun z _ => hY z) (fun z _ => hM z) (mem_univ y) (mem_univ x)
    exact (PiLp.norm_apply_le (Y x - Y y) k).trans hh
  have hA (x y : Space n) :
      ‖W y - W x - A x (y - x)‖ ≤ (T : ℝ) * ‖y - x‖ ^ (1 + (γ : ℝ)) := by
    rw [add_comm]
    exact (PiLp.norm_apply_le (Y y - Y x - fderiv ℝ Y x (y - x)) k).trans
      (taylor_bound hY hT x y)
  have hfh (x y : Space n) : ‖f x - f y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (γ : ℝ) := by
    simpa only [dist_eq_norm] using hfc.dist_le x y
  have hfc' := hfc.continuous hγ
  obtain ⟨B₀, hB₀⟩ := hf.exists_bound_of_continuous hfc'
  have hB₀' : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  let B := M * (H : ℝ) + (T : ℝ) * B₀
  have hB : 0 ≤ B := by positivity
  have hrem (x z : Space n) (hz : z ≠ 0) :
      ‖remainderInput W f x z - L x z‖ ≤ B * ‖z‖ ^ (1 + (γ : ℝ)) :=
    remainder_input_bound hMc H.2 T.2 hB₀' hW hfh hA hB₀ hz
  have hinc (x w y : Space n) (hd : 0 < ‖w - x‖) (hds : ‖w - x‖ ≤ ‖x - y‖) :
      ‖(W w - W x) * f y - L x (w - x)‖ ≤ B * ‖w - x‖ * ‖x - y‖ ^ (γ : ℝ) :=
    input_increment_bound hγ'.le hMc T.2 hB₀' hW hfh hA hB₀ hd hds
  obtain ⟨C, hC, hK, hΔK⟩ := hessian_bounds i j k
  let J := ∫ z : Space n in ball 0 1, ‖z‖ ^ ((γ : ℝ) - (n : ℝ))
  let D := C * B * J
  have hJ : 0 ≤ J := integral_nonneg (fun _ => by positivity)
  have hD : 0 ≤ D := by positivity
  have hlim (x : Space n) := tendsto_of_truncation_bound (U := scalarCutoff K W f x) hγ'
    (D := D) (fun e r he her =>
      truncation_difference hn i j k hγ' hC hB hWc hfc' hf hK L hrem x he her)
  choose F hF hnear using hlim
  obtain ⟨E, P, hE, hP, hsize', hsize, hdiff⟩ := adjusted_bounds hγ' hB hC hK hΔK hrem hinc
  obtain ⟨Q, hQ, hfar⟩ :=
    truncated_holder_bound hn i j k hγ' hγ₁' hE hP hWc hfc' hf hsize' hsize hdiff
  let N : ℝ := 2 * D * 2 ^ (γ : ℝ) + Q
  have hN : 0 ≤ N := by positivity
  refine ⟨F, hF, NNReal.mk N hN, holder_of_norm_bound hN ?_⟩
  intro w x
  by_cases hwx : w = x
  · subst w
    simpa using mul_nonneg hN (Real.rpow_nonneg (norm_nonneg (x - x)) (γ : ℝ))
  let d := ‖w - x‖
  let a := 2 * d
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hwx)
  have ha : 0 < a := by positivity
  let V := scalarCutoff K W f w a
  let U := scalarCutoff K W f x a
  rw [show F w - F x = (F w - V) + ((V - U) + (U - F x)) by abel]
  calc
    _ ≤ ‖F w - V‖ + (‖V - U‖ + ‖U - F x‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ D * a ^ (γ : ℝ) + (Q * d ^ (γ : ℝ) + D * a ^ (γ : ℝ)) := by
      rw [norm_sub_rev U]
      exact add_le_add (hnear w a ha) (add_le_add (hfar x w hwx) (hnear x a ha))
    _ = _ := by
      dsimp only [a, N]
      rw [Real.mul_rpow (by norm_num) hd.le]
      ring

end MO126323

open MO126323 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_126323.main := by
  classical
  intro n i j γ hγ hγ₁ Y f hf hfc hY hM hT
  obtain ⟨H, hH⟩ := hfc
  obtain ⟨M, hM⟩ := hM
  obtain ⟨T, hT⟩ := hT
  have h (k : Fin n) := scalar_pv i j k hγ hγ₁ hf hH hY hM hT
  choose F hF hhold using h
  choose C hC using hhold
  refine ⟨fun x => ∑ k, F k x, ?_, ?_⟩
  · intro x
    have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
    have hsum := tendsto_finsetSum (s := Finset.univ)
      (fun k (_ : k ∈ Finset.univ) => hF k x)
    apply hsum.congr'
    filter_upwards [hpos] with r hr
    symm
    unfold truncatedIntegral
    have hs : {y : Space n | r ≤ ‖x - y‖} = (fun y => x - y) ⁻¹' exterior r := rfl
    rw [hs]
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k hk
      let W (u : Space n) := Y u k
      simpa only [scalarCutoff, remainderInput, sub_sub_cancel, W, hessian, mul_assoc] using
        centered_integral x (fun z => hessian i j k z * remainderInput W f x z) (exterior r)
    · intro k hk
      let W (u : Space n) := Y u k
      have hW : Continuous W := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) k).comp hY.continuous
      have hi := truncation_integrable (hessian_smooth i j k 0).continuousOn
        hW (hH.continuous hγ) hf x hr
      have he := centered_integrable x hi
      simpa only [IntegrableOn, hessian, remainderInput, sub_sub_cancel, mul_assoc, W] using he
  · have hfinite (s : Finset (Fin n)) :
        HolderWith (∑ k ∈ s, C k) γ (fun x => ∑ k ∈ s, F k x) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact holderWith_zero_iff.mpr fun _ _ => rfl
      | insert k s hk ih =>
        intro x y
        simpa only [Finset.sum_insert hk, Pi.add_apply] using ((hC k).add ih) x y
    exact ⟨_, hfinite Finset.univ⟩
