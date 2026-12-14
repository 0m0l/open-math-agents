import OMAStatements.S_mo_165744
import Mathlib

/-!
# Counterexample to MathOverflow 165744

We refute `OMA.S_mo_165744.main` in dimension `n = 2` on `Ω = Set.univ` using
`f(x) = ‖x‖`. This convex function is not differentiable at `0` (hence not `C¹`),
while its distributional Hessian coincides with the locally integrable function
`h_{ij}(x) = (δ_{ij} ‖x‖² - x_i x_j) / ‖x‖³`.
-/

namespace OMA.P165744

open MeasureTheory Set Filter Topology RealInnerProductSpace
open OMA.S_mo_165744

private abbrev E := EuclideanSpace ℝ (Fin 2)

private lemma inner_e_left (i : Fin 2) (x : E) : ⟪e i, x⟫ = x i := by
  rw [e, EuclideanSpace.inner_single_left]
  norm_num

private lemma inner_right_e (x : E) (i : Fin 2) : ⟪x, e i⟫ = x i := by
  rw [real_inner_comm, inner_e_left]

private lemma inner_e_e (i j : Fin 2) : ⟪e i, e j⟫ = if i = j then (1 : ℝ) else 0 := by
  rw [inner_e_left, e]
  fin_cases i <;> fin_cases j <;> simp

private lemma norm_e (i : Fin 2) : ‖e i‖ = 1 := by
  have hsq : ‖e i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_e_e, if_pos rfl]
  nlinarith [norm_nonneg (e i)]

private lemma norm_sq_eq (x : E) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma coord_abs_le_norm (x : E) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private noncomputable def p2E (a b : ℝ) : E :=
  a • e 0 + b • e 1

@[simp]
private lemma p2E_zero (a b : ℝ) : p2E a b 0 = a := by
  simp [p2E, e]

@[simp]
private lemma p2E_one (a b : ℝ) : p2E a b 1 = b := by
  simp [p2E, e]

private lemma p2E_coords (x : E) : p2E (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> simp

private noncomputable def E2 : E ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma E2_mp : MeasurePreserving E2 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

private lemma E2_apply (x : E) : E2 x = (x 0, x 1) := rfl

private lemma E2_symm_apply (p : ℝ × ℝ) : E2.symm p = p2E p.1 p.2 := by
  apply E2.injective
  rw [E2.apply_symm_apply, E2_apply]
  ext <;> simp

private lemma continuous_E2_symm : Continuous (fun p : ℝ × ℝ => E2.symm p) := by
  have h : (fun p : ℝ × ℝ => E2.symm p) = (fun p : ℝ × ℝ => p.1 • e 0 + p.2 • e 1) := by
    funext p
    rw [E2_symm_apply, p2E]
  rw [h]
  fun_prop

private lemma coord_continuous (i : Fin 2) : Continuous (fun x : E => x i) := by
  have h : (fun x : E => x i) = (fun x : E => ⟪e i, x⟫) := by
    funext x
    exact (inner_e_left i x).symm
  rw [h]
  exact continuous_const.inner continuous_id

private lemma coord_ae_ne_zero : ∀ᵐ x : E, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  have hz0 : (volume : Measure E) {x : E | x 0 = 0} = 0 := by
    have hpre : {x : E | x 0 = 0} = E2 ⁻¹' (({0} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) := by
      ext x
      simp [E2_apply]
    rw [hpre, E2_mp.measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz1 : (volume : Measure E) {x : E | x 1 = 0} = 0 := by
    have hpre : {x : E | x 1 = 0} = E2 ⁻¹' ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext x
      simp [E2_apply]
    rw [hpre, E2_mp.measure_preimage (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton 0)).nullMeasurableSet]
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_iff]
  have hsub : {x : E | ¬ (x 0 ≠ 0 ∧ x 1 ≠ 0)} ⊆ {x : E | x 0 = 0} ∪ {x : E | x 1 = 0} := by
    intro x hx
    simp only [not_and, not_not, Set.mem_union] at hx ⊢
    by_cases h0 : x 0 = 0
    · exact Or.inl h0
    · exact Or.inr (hx h0)
  exact measure_mono_null hsub (measure_union_null hz0 hz1)

private lemma ae_ne_zero : ∀ᵐ x : E, x ≠ 0 := by
  filter_upwards [coord_ae_ne_zero] with x ⟨h0, _⟩ hx
  rw [hx] at h0
  exact h0 rfl

private lemma rpow_abs_integrableOn_Icc (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 R) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp h
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Ioc 0 R) := by
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioc
    rw [abs_of_pos ht.1]
  have hnonneg : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 R) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact hpos
  have hnonpos : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun t : ℝ => -t := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg]
    have hpre : (fun t : ℝ => -t) ⁻¹' Icc (-R) 0 = Icc 0 R := by
      ext t
      simp only [mem_preimage, mem_Icc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hpre]
    exact hnonneg
  have hunion : Icc (-R) 0 ∪ Icc 0 R = Icc (-R) R :=
    Icc_union_Icc_eq_Icc (by linarith) hR
  rw [← hunion]
  exact hnonpos.union hnonneg

private lemma invNorm_integrableOn_closedBall (R : ℝ) :
    IntegrableOn (fun x : E => (‖x‖)⁻¹) (Metric.closedBall (0 : E) R) := by
  let R' := max R 1
  have hR' : 0 ≤ R' := by positivity
  have hsub : Metric.closedBall (0 : E) R ⊆ Metric.closedBall (0 : E) R' :=
    Metric.closedBall_subset_closedBall (le_max_left R 1)
  refine IntegrableOn.mono_set ?_ hsub
  have hg1 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R') R') :=
    rpow_abs_integrableOn_Icc R' hR'
  have hg2 : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))
      (Icc (-R') R' ×ˢ Icc (-R') R') := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hg1.mul_prod hg1
  have hE2 : IntegrableOn (fun x : E => |x 0| ^ (-(1 / 2 : ℝ)) * |x 1| ^ (-(1 / 2 : ℝ)))
      (E2 ⁻¹' (Icc (-R') R' ×ˢ Icc (-R') R')) := by
    exact (E2_mp.integrableOn_comp_preimage E2.measurableEmbedding).mpr hg2
  have hball_sub : Metric.closedBall (0 : E) R' ⊆ E2 ⁻¹' (Icc (-R') R' ×ˢ Icc (-R') R') := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have h0 : |x 0| ≤ R' := (coord_abs_le_norm x 0).trans hx
    have h1 : |x 1| ≤ R' := (coord_abs_le_norm x 1).trans hx
    simp only [mem_preimage, E2_apply, mem_prod, mem_Icc]
    exact ⟨abs_le.mp h0, abs_le.mp h1⟩
  have hdom := hE2.mono_set hball_sub
  refine hdom.mono' (continuous_norm.measurable.inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_of_ae coord_ae_ne_zero] with x ⟨hx0, hx1⟩
  have ha : 0 < |x 0| := abs_pos.mpr hx0
  have hb : 0 < |x 1| := abs_pos.mpr hx1
  have hnx : 0 < ‖x‖ := by
    have : 0 < ‖x‖ ^ 2 := by
      rw [norm_sq_eq]
      positivity
    nlinarith [norm_nonneg x]
  have hab_sq : |x 0| * |x 1| ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq]
    have h0sq : (x 0) ^ 2 = |x 0| ^ 2 := (sq_abs (x 0)).symm
    have h1sq : (x 1) ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
    rw [h0sq, h1sq]
    nlinarith [sq_nonneg (|x 0| - |x 1|)]
  have hab_sqrt : |x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ) ≤ ‖x‖ := by
    rw [← Real.mul_rpow ha.le hb.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt hab_sq
  have hrhs_pos : 0 < |x 0| ^ (1 / 2 : ℝ) * |x 1| ^ (1 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le, ← mul_inv]
  exact inv_anti₀ hrhs_pos hab_sqrt

private noncomputable def hessNorm (i j : Fin 2) (x : E) : ℝ :=
  if x = 0 then 0 else ((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j) / ‖x‖ ^ 3

private lemma hessNorm_measurable (i j : Fin 2) : Measurable (hessNorm i j) := by
  unfold hessNorm
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have h0 : Measurable (fun x : E => (if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 -
      x i * x j) :=
    (measurable_const.mul (continuous_norm.measurable.pow_const 2)).sub
      ((coord_continuous i).measurable.mul (coord_continuous j).measurable)
  exact h0.div (continuous_norm.measurable.pow_const 3)

private lemma hessNorm_bound (i j : Fin 2) (x : E) : |hessNorm i j x| ≤ 2 * (‖x‖)⁻¹ := by
  by_cases hx : x = 0
  · simp [hessNorm, hx]
  · rw [hessNorm, if_neg hx]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnum : |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j| ≤ 2 * ‖x‖ ^ 2 := by
      have hi : |x i| ≤ ‖x‖ := coord_abs_le_norm x i
      have hj : |x j| ≤ ‖x‖ := coord_abs_le_norm x j
      have hij : |x i * x j| ≤ ‖x‖ ^ 2 := by
        rw [abs_mul]
        calc |x i| * |x j| ≤ ‖x‖ * ‖x‖ := mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
          _ = ‖x‖ ^ 2 := by ring
      have hδ : |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2| ≤ ‖x‖ ^ 2 := by
        split_ifs <;> simp [abs_of_nonneg (sq_nonneg ‖x‖)]
      exact (abs_sub _ _).trans (by linarith)
    rw [abs_div, abs_of_pos (pow_pos hnx 3)]
    rw [div_le_iff₀ (pow_pos hnx 3)]
    calc |(if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j|
        ≤ 2 * ‖x‖ ^ 2 := hnum
      _ = 2 * (‖x‖)⁻¹ * ‖x‖ ^ 3 := by
        field_simp [hnx.ne']

private lemma hessNorm_locallyIntegrableOn (i j : Fin 2) :
    LocallyIntegrableOn (hessNorm i j) Set.univ := by
  have hloc : LocallyIntegrable (hessNorm i j) volume := by
    intro x
    refine ⟨Metric.closedBall (0 : E) (‖x‖ + 1), ?_, ?_⟩
    · refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_)
        Metric.ball_subset_closedBall
      simp only [Metric.mem_ball, dist_zero_right]
      linarith
    · refine ((invNorm_integrableOn_closedBall (‖x‖ + 1)).const_mul 2).mono'
        (hessNorm_measurable i j).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_eq_abs]
      exact hessNorm_bound i j y
  exact hloc.locallyIntegrableOn Set.univ

private lemma hasCompactSupport_fderiv_dir (u : E → ℝ) (w : E) (hu : HasCompactSupport u) :
    HasCompactSupport (fun x => fderiv ℝ u x w) := by
  refine HasCompactSupport.of_support_subset_isCompact hu.isCompact ?_
  intro x hx
  by_contra hnot
  have hz : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ u x = 0 := by
    rw [hz.fderiv_eq]
    simp
  exact hx (by simp [hfd])

private lemma hasCompactSupport_slice_0 {H : E → ℝ} (hH : HasCompactSupport H) (b : ℝ) :
    HasCompactSupport (fun t : ℝ => H (p2E t b)) := by
  obtain ⟨R, hR⟩ := hH.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hle : |t| ≤ ‖p2E t b‖ := by
    simpa [p2E_zero] using coord_abs_le_norm (p2E t b) 0
  have hnot : p2E t b ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

private lemma hasCompactSupport_slice_1 {H : E → ℝ} (hH : HasCompactSupport H) (a : ℝ) :
    HasCompactSupport (fun t : ℝ => H (p2E a t)) := by
  obtain ⟨R, hR⟩ := hH.isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hle : |t| ≤ ‖p2E a t‖ := by
    simpa [p2E_one] using coord_abs_le_norm (p2E a t) 1
  have hnot : p2E a t ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

private lemma hasDerivAt_slice_0 {g : E → ℝ} (hg : Differentiable ℝ g) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => g (p2E t b)) (fderiv ℝ g (p2E a b) (e 0)) a := by
  have hp : HasDerivAt (fun t : ℝ => p2E t b) (e 0) a := by
    simpa [p2E] using ((hasDerivAt_id a).smul_const (e 0)).add_const (b • e 1)
  exact (hg (p2E a b)).hasFDerivAt.comp_hasDerivAt a hp

private lemma hasDerivAt_slice_1 {g : E → ℝ} (hg : Differentiable ℝ g) (a b : ℝ) :
    HasDerivAt (fun t : ℝ => g (p2E a t)) (fderiv ℝ g (p2E a b) (e 1)) b := by
  have hp : HasDerivAt (fun t : ℝ => p2E a t) (e 1) b := by
    simpa [p2E] using ((hasDerivAt_id b).smul_const (e 1)).const_add (a • e 0)
  exact (hg (p2E a b)).hasFDerivAt.comp_hasDerivAt b hp

private lemma ibp_dir (u v : E → ℝ) (k : Fin 2)
    (hu_diff : Differentiable ℝ u) (hu_dcont : Continuous (fun x => fderiv ℝ u x (e k)))
    (hv_diff : Differentiable ℝ v) (hv_dcont : Continuous (fun x => fderiv ℝ v x (e k)))
    (hsupp : HasCompactSupport u ∨ HasCompactSupport v) :
    ∫ x, u x * fderiv ℝ v x (e k) = - ∫ x, fderiv ℝ u x (e k) * v x := by
  have hcs1 : HasCompactSupport (fun x => u x * fderiv ℝ v x (e k)) := by
    rcases hsupp with hu | hv
    · exact HasCompactSupport.mul_right hu
    · exact HasCompactSupport.mul_left (hasCompactSupport_fderiv_dir v (e k) hv)
  have hcs2 : HasCompactSupport (fun x => fderiv ℝ u x (e k) * v x) := by
    rcases hsupp with hu | hv
    · exact HasCompactSupport.mul_right (hasCompactSupport_fderiv_dir u (e k) hu)
    · exact HasCompactSupport.mul_left hv
  have hcs3 : HasCompactSupport (fun x => u x * v x) := by
    rcases hsupp with hu | hv
    · exact HasCompactSupport.mul_right hu
    · exact HasCompactSupport.mul_left hv
  have hc1 : Continuous (fun x => u x * fderiv ℝ v x (e k)) := hu_diff.continuous.mul hv_dcont
  have hc2 : Continuous (fun x => fderiv ℝ u x (e k) * v x) := hu_dcont.mul hv_diff.continuous
  have hc3 : Continuous (fun x => u x * v x) := hu_diff.continuous.mul hv_diff.continuous
  have hint1 : Integrable (fun x => u x * fderiv ℝ v x (e k)) :=
    hc1.integrable_of_hasCompactSupport hcs1
  have hint2 : Integrable (fun x => fderiv ℝ u x (e k) * v x) :=
    hc2.integrable_of_hasCompactSupport hcs2
  have hint1p : Integrable (fun p : ℝ × ℝ =>
      u (E2.symm p) * fderiv ℝ v (E2.symm p) (e k)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (E2_mp.symm.integrable_comp_emb E2.symm.measurableEmbedding).mpr hint1
  have hint2p : Integrable (fun p : ℝ × ℝ =>
      fderiv ℝ u (E2.symm p) (e k) * v (E2.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ ℝ]
    exact (E2_mp.symm.integrable_comp_emb E2.symm.measurableEmbedding).mpr hint2
  rw [← E2_mp.symm.integral_comp' (g := fun x => u x * fderiv ℝ v x (e k)),
      ← E2_mp.symm.integral_comp' (g := fun x => fderiv ℝ u x (e k) * v x),
      Measure.volume_eq_prod ℝ ℝ]
  fin_cases k
  · rw [integral_prod_symm _ hint1p, integral_prod_symm _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    simp_rw [E2_symm_apply]
    have hcont_s : Continuous (fun t : ℝ => p2E t b) := by
      have : (fun t : ℝ => p2E t b) = fun t => t • e 0 + b • e 1 := rfl
      rw [this]
      fun_prop
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun a _ => hasDerivAt_slice_0 hu_diff a b)
      (fun a _ => hasDerivAt_slice_0 hv_diff a b)
      ((hc1.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_0 hcs1 b))
      ((hc2.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_0 hcs2 b))
      ((hc3.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_0 hcs3 b))
  · rw [integral_prod _ hint1p, integral_prod _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp_rw [E2_symm_apply]
    have hcont_s : Continuous (fun t : ℝ => p2E a t) := by
      have : (fun t : ℝ => p2E a t) = fun t => a • e 0 + t • e 1 := rfl
      rw [this]
      fun_prop
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun b _ => hasDerivAt_slice_1 hu_diff a b)
      (fun b _ => hasDerivAt_slice_1 hv_diff a b)
      ((hc1.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_1 hcs1 a))
      ((hc2.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_1 hcs2 a))
      ((hc3.comp hcont_s).integrable_of_hasCompactSupport (hasCompactSupport_slice_1 hcs3 a))

private noncomputable def fReg (ε : ℝ) (x : E) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ε ^ 2)

private noncomputable def hReg (ε : ℝ) (i j : Fin 2) (x : E) : ℝ :=
  ((if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j) / (fReg ε x) ^ 3

private lemma fReg_pos (ε : ℝ) (hε : 0 < ε) (x : E) : 0 < fReg ε x := by
  unfold fReg
  positivity

private lemma fReg_sq (ε : ℝ) (x : E) : (fReg ε x) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma fReg_ge_norm (ε : ℝ) (x : E) : ‖x‖ ≤ fReg ε x := by
  unfold fReg
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

private lemma fReg_le_norm_add (ε : ℝ) (hε : 0 ≤ ε) (x : E) : fReg ε x ≤ ‖x‖ + ε := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩

private lemma fReg_hasFDerivAt (ε : ℝ) (hε : 0 < ε) (x : E) :
    HasFDerivAt (fReg ε) ((1 / (2 * fReg ε x)) • ((2 : ℝ) • innerSL ℝ x)) x := by
  have hg : HasFDerivAt (fun z : E => ‖z‖ ^ 2 + ε ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)
  have hs : ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
  exact (Real.hasDerivAt_sqrt hs).comp_hasFDerivAt x hg

private lemma fReg_diff (ε : ℝ) (hε : 0 < ε) : Differentiable ℝ (fReg ε) :=
  fun x => (fReg_hasFDerivAt ε hε x).differentiableAt

private lemma fReg_fderiv_apply (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (x : E) :
    fderiv ℝ (fReg ε) x (e i) = x i / fReg ε x := by
  rw [(fReg_hasFDerivAt ε hε x).fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, inner_right_e]
  ring

private lemma fReg_d1_props (ε : ℝ) (hε : 0 < ε) (i : Fin 2) (x : E) :
    DifferentiableAt ℝ (fun y : E => fderiv ℝ (fReg ε) y (e i)) x ∧
      ∀ j : Fin 2, d2 (fReg ε) i j x = hReg ε i j x := by
  have heq : (fun y : E => fderiv ℝ (fReg ε) y (e i)) = fun y : E => y i * (fReg ε y)⁻¹ := by
    funext y
    rw [fReg_fderiv_apply ε hε i y, div_eq_mul_inv]
  have hnum : HasFDerivAt (fun y : E => y i) (innerSL ℝ (e i)) x := by
    have : (fun y : E => y i) = fun y : E => (innerSL ℝ (e i)) y := by
      funext y
      simp only [innerSL_apply_apply, inner_e_left]
    rw [this]
    exact (innerSL ℝ (e i)).hasFDerivAt
  have hinv := (hasDerivAt_inv (fReg_pos ε hε x).ne').comp_hasFDerivAt x (fReg_hasFDerivAt ε hε x)
  have hprod := hnum.mul hinv
  have hdiff : DifferentiableAt ℝ (fun y : E => fderiv ℝ (fReg ε) y (e i)) x := by
    rw [heq]
    exact hprod.differentiableAt
  refine ⟨hdiff, fun j => ?_⟩
  unfold d2
  rw [heq]
  change (fderiv ℝ ((fun y : E => y i) * ((fun t : ℝ => t⁻¹) ∘ fReg ε)) x) (e j) = hReg ε i j x
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, Function.comp_apply,
    inner_right_e]
  have hfpos : 0 < fReg ε x := fReg_pos ε hε x
  have hsq : (fReg ε x) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := fReg_sq ε x
  unfold hReg
  rw [← hsq]
  fin_cases i <;> fin_cases j <;> simp [e] <;> field_simp [hfpos.ne'] <;> ring

private lemma fReg_d1_diff (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    Differentiable ℝ (fun y : E => fderiv ℝ (fReg ε) y (e i)) :=
  fun x => (fReg_d1_props ε hε i x).1

private lemma fReg_d1_cont (ε : ℝ) (hε : 0 < ε) (i : Fin 2) :
    Continuous (fun x : E => fderiv ℝ (fReg ε) x (e i)) := by
  have heq : (fun x : E => fderiv ℝ (fReg ε) x (e i)) = (fun x : E => x i / fReg ε x) := by
    funext x
    exact fReg_fderiv_apply ε hε i x
  rw [heq]
  exact (coord_continuous i).div (fReg_diff ε hε).continuous (fun x => (fReg_pos ε hε x).ne')

private lemma fReg_d2_eq (ε : ℝ) (hε : 0 < ε) (i j : Fin 2) (x : E) :
    d2 (fReg ε) i j x = hReg ε i j x :=
  (fReg_d1_props ε hε i x).2 j

private lemma hReg_symm (ε : ℝ) (i j : Fin 2) (x : E) :
    hReg ε j i x = hReg ε i j x := by
  unfold hReg
  by_cases h : i = j
  · subst h; ring
  · have hji : j ≠ i := Ne.symm h
    rw [if_neg hji, if_neg h]
    ring

private lemma hReg_cont (ε : ℝ) (hε : 0 < ε) (i j : Fin 2) :
    Continuous (hReg ε i j) := by
  unfold hReg
  refine Continuous.div ?_ ((fReg_diff ε hε).continuous.pow 3)
    (fun x => pow_ne_zero 3 (fReg_pos ε hε x).ne')
  exact (continuous_const.mul ((continuous_norm.pow 2).add continuous_const)).sub
    ((coord_continuous i).mul (coord_continuous j))

private lemma hReg_bound (ε : ℝ) (hε : 0 < ε) (i j : Fin 2) {x : E} (hx : x ≠ 0) :
    |hReg ε i j x| ≤ 2 * (‖x‖)⁻¹ := by
  unfold hReg
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfpos : 0 < fReg ε x := fReg_pos ε hε x
  have hfsq : (fReg ε x) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := fReg_sq ε x
  have hnum : |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j| ≤
      2 * (fReg ε x) ^ 2 := by
    have hij : |x i * x j| ≤ (fReg ε x) ^ 2 := by
      rw [abs_mul, hfsq]
      calc |x i| * |x j| ≤ ‖x‖ * ‖x‖ :=
            mul_le_mul (coord_abs_le_norm x i) (coord_abs_le_norm x j)
              (abs_nonneg _) (norm_nonneg _)
        _ = ‖x‖ ^ 2 := by ring
        _ ≤ ‖x‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
    have hδ : |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2)| ≤ (fReg ε x) ^ 2 := by
      rw [hfsq]
      split_ifs
      · rw [one_mul, abs_of_nonneg (by positivity)]
      · rw [zero_mul, abs_zero]
        positivity
    exact (abs_sub _ _).trans (by linarith)
  rw [abs_div, abs_of_pos (pow_pos hfpos 3)]
  calc |(if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + ε ^ 2) - x i * x j| / (fReg ε x) ^ 3
      ≤ (2 * (fReg ε x) ^ 2) / (fReg ε x) ^ 3 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hfpos.le 3)
    _ = 2 * (fReg ε x)⁻¹ := by
        field_simp [hfpos.ne']
    _ ≤ 2 * (‖x‖)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ hnx (fReg_ge_norm ε x)) (by norm_num)

private lemma fReg_ibp (ε : ℝ) (hε : 0 < ε) (i j : Fin 2)
    (φ : E → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∫ x, fReg ε x * d2 φ i j x = ∫ x, hReg ε i j x * φ x := by
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ_d1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ φ y (e i)) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hφ_d1_diff : Differentiable ℝ (fun y => fderiv ℝ φ y (e i)) :=
    hφ_d1.differentiable (by simp)
  have hφ_d1_dcont : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e j)) :=
    ((hφ_d1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hφ_d1_supp : HasCompactSupport (fun y => fderiv ℝ φ y (e i)) :=
    hasCompactSupport_fderiv_dir φ (e i) hsupp
  have h1 := ibp_dir (fReg ε) (fun y => fderiv ℝ φ y (e i)) j
    (fReg_diff ε hε) (fReg_d1_cont ε hε j) hφ_d1_diff hφ_d1_dcont (Or.inr hφ_d1_supp)
  have hφ_dcont_i : Continuous (fun x => fderiv ℝ φ x (e i)) := hφ_d1.continuous
  have hf_d2_cont : Continuous (fun x => d2 (fReg ε) j i x) := by
    simp_rw [fReg_d2_eq ε hε j i]
    exact hReg_cont ε hε j i
  have h2 := ibp_dir (fun y => fderiv ℝ (fReg ε) y (e j)) φ i
    (fReg_d1_diff ε hε j) hf_d2_cont hφ_diff hφ_dcont_i (Or.inr hsupp)
  calc ∫ x, fReg ε x * d2 φ i j x
      = - ∫ x, fderiv ℝ (fReg ε) x (e j) * fderiv ℝ φ x (e i) := h1
    _ = - (- ∫ x, d2 (fReg ε) j i x * φ x) := by
      dsimp only [d2]
      rw [h2]
    _ = ∫ x, hReg ε j i x * φ x := by
      rw [neg_neg]
      simp_rw [fReg_d2_eq ε hε j i]
    _ = ∫ x, hReg ε i j x * φ x := by
      simp_rw [hReg_symm ε i j]

private lemma norm_distributional_hessian (i j : Fin 2)
    (φ : E → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∫ x in Set.univ, ‖x‖ * d2 φ i j x = ∫ x in Set.univ, hessNorm i j x * φ x := by
  rw [setIntegral_univ, setIntegral_univ]
  let ε : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  have hε_le_one : ∀ k, ε k ≤ 1 := fun k => by
    dsimp [ε]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hφ_d1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ φ y (e i)) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hd2_cont : Continuous (fun x => d2 φ i j x) :=
    ((hφ_d1.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous
  have hd2_supp : HasCompactSupport (fun x => d2 φ i j x) :=
    hasCompactSupport_fderiv_dir _ (e j) (hasCompactSupport_fderiv_dir φ (e i) hsupp)
  have hlhs_dom_int : Integrable (fun x : E => (‖x‖ + 1) * ‖d2 φ i j x‖) := by
    refine ((continuous_norm.add continuous_const).mul hd2_cont.norm).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.mul_left hd2_supp.norm
  have hL : Tendsto (fun k => ∫ x, fReg (ε k) x * d2 φ i j x) atTop
      (𝓝 (∫ x, ‖x‖ * d2 φ i j x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (‖x‖ + 1) * ‖d2 φ i j x‖) (fun k => ?_) hlhs_dom_int (fun k => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact ((fReg_diff (ε k) (hε_pos k)).continuous.mul hd2_cont).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (fReg_pos (ε k) (hε_pos k) x)]
      exact mul_le_mul_of_nonneg_right
        ((fReg_le_norm_add (ε k) (hε_pos k).le x).trans (by linarith [hε_le_one k]))
        (norm_nonneg _)
    · refine Tendsto.mul_const _ ?_
      have hsq : Tendsto (fun k => ‖x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖x‖ ^ 2 + 0 ^ 2)) :=
        tendsto_const_nhds.add (hε_lim.pow 2)
      have hsqrt : Tendsto (fun k => Real.sqrt (‖x‖ ^ 2 + (ε k) ^ 2)) atTop
          (𝓝 (Real.sqrt (‖x‖ ^ 2 + 0 ^ 2))) :=
        (Real.continuous_sqrt.tendsto _).comp hsq
      simpa [fReg, Real.sqrt_sq (norm_nonneg x)] using hsqrt
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  let M0 := max M 0
  let G : E → ℝ := (Metric.closedBall (0 : E) R).indicator (fun x => (2 * M0) * (‖x‖)⁻¹)
  have hrhs_dom_int : Integrable G :=
    MeasureTheory.IntegrableOn.integrable_indicator
      ((invNorm_integrableOn_closedBall R).const_mul (2 * M0)) measurableSet_closedBall
  have hR_lim : Tendsto (fun k => ∫ x, hReg (ε k) i j x * φ x) atTop
      (𝓝 (∫ x, hessNorm i j x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence G (fun k => ?_) hrhs_dom_int
      (fun k => ?_) ?_
    · exact ((hReg_cont (ε k) (hε_pos k) i j).mul hφ.continuous).aestronglyMeasurable
    · filter_upwards [ae_ne_zero] with x hx
      by_cases hbx : x ∈ Metric.closedBall (0 : E) R
      · simp only [G, indicator_of_mem hbx]
        have hphi : ‖φ x‖ ≤ M0 := (hM x hbx).trans (le_max_left M 0)
        calc ‖hReg (ε k) i j x * φ x‖
            = |hReg (ε k) i j x| * ‖φ x‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ (2 * (‖x‖)⁻¹) * M0 :=
              mul_le_mul (hReg_bound (ε k) (hε_pos k) i j hx) hphi (norm_nonneg _) (by positivity)
          _ = 2 * M0 * (‖x‖)⁻¹ := by ring
      · have hnot : x ∉ tsupport φ := fun hm => hbx (hR hm)
        rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) x
    · filter_upwards [ae_ne_zero] with x hx
      refine Tendsto.mul_const _ ?_
      have hsq : Tendsto (fun k => ‖x‖ ^ 2 + (ε k) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hnum : Tendsto (fun k => (if i = j then (1 : ℝ) else 0) * (‖x‖ ^ 2 + (ε k) ^ 2) -
          x i * x j) atTop (𝓝 ((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j)) :=
        (tendsto_const_nhds.mul hsq).sub tendsto_const_nhds
      have hden : Tendsto (fun k => (fReg (ε k) x) ^ 3) atTop (𝓝 (‖x‖ ^ 3)) := by
        have hsqrt : Tendsto (fun k => fReg (ε k) x) atTop (𝓝 (Real.sqrt (‖x‖ ^ 2))) :=
          (Real.continuous_sqrt.tendsto _).comp hsq
        rw [Real.sqrt_sq (norm_nonneg x)] at hsqrt
        exact hsqrt.pow 3
      have hlim : Tendsto (fun k => hReg (ε k) i j x) atTop
          (𝓝 (((if i = j then (1 : ℝ) else 0) * ‖x‖ ^ 2 - x i * x j) / ‖x‖ ^ 3)) :=
        hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))
      simpa [hessNorm, hx] using hlim
  exact tendsto_nhds_unique hL (hR_lim.congr' (Eventually.of_forall fun k =>
    (fReg_ibp (ε k) (hε_pos k) i j φ hφ hsupp).symm))

end OMA.P165744

/-- Refutation of `OMA.S_mo_165744.main` via `f(x) = ‖x‖` on `ℝ²`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165744.main) := by
  intro hmain
  have hC1 : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) Set.univ := by
    refine hmain 2 Set.univ (fun x => ‖x‖) isOpen_univ convex_univ
      (convexOn_norm convex_univ) (fun i j => ?_)
    refine ⟨OMA.P165744.hessNorm i j, OMA.P165744.hessNorm_locallyIntegrableOn i j, ?_⟩
    intro φ hφ hsupp _
    exact OMA.P165744.norm_distributional_hessian i j φ hφ hsupp
  have hdiff0 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) 0 :=
    (hC1.differentiableOn (by simp)).differentiableAt Filter.univ_mem
  have hg : DifferentiableAt ℝ (fun t : ℝ => t • OMA.S_mo_165744.e (0 : Fin 2)) 0 := by
    fun_prop
  have hdiff0' : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖)
      ((0 : ℝ) • OMA.S_mo_165744.e (0 : Fin 2)) := by
    simpa using hdiff0
  have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have hcomp : DifferentiableAt ℝ (fun t : ℝ => ‖t • OMA.S_mo_165744.e (0 : Fin 2)‖) 0 :=
      hdiff0'.comp 0 hg
    have heq : (fun t : ℝ => ‖t • OMA.S_mo_165744.e (0 : Fin 2)‖) = fun t : ℝ => |t| := by
      funext t
      rw [norm_smul, Real.norm_eq_abs, OMA.P165744.norm_e 0, mul_one]
    rwa [heq] at hcomp
  exact not_differentiableAt_abs_zero habs
