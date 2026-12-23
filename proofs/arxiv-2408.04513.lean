import OMAStatements.S_arxiv_2408_04513
import Mathlib

-- Problem: arxiv-2408.04513
-- Upstream: https://arxiv.org/abs/2408.04513
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_arxiv_2408_04513
open OMA.S_arxiv_2408_04513 MeasureTheory Set Real Filter
open scoped ContDiff Topology

lemma localZero {s : Set (Space 1)} (hs : MeasurableSet s) (u : Fields s)
    (hu : u =ᵐ[volume.restrict s] fun _ => (1 : Space 1)) : Solenoidal u := by
  intro φ hd hc ht
  let v : Space 1 := Pi.single 0 1
  let g := fun x => fderiv ℝ φ x v
  have hz : ∀ x ∉ s, g x = 0 := by
    intro x hx
    have h : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (ht (tsupport_fderiv_subset ℝ h)))
    simp [g, h]
  have hi : Integrable g := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hd.continuous_fderiv (by simp)).clm_apply continuous_const
    · apply HasCompactSupport.of_support_subset_isCompact hc
      intro x hx
      by_contra hn
      have h : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hn (tsupport_fderiv_subset ℝ h))
      exact hx (by simp [g, h])
  calc
    _ = ∫ x in s, g x := integral_congr_ae (by
      filter_upwards [hu] with x hx
      simp [hx, pairing, g, v])
    _ = ∫ x, g x := by
      rw [← integral_indicator hs]
      congr 1
      ext x
      by_cases h : x ∈ s <;> simp [h, hz]
    _ = 0 := by
      have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (μ := volume) (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
        (by simp) (by simpa [g] using hi)
        (by simpa using hd.continuous.integrable_of_hasCompactSupport hc (μ := volume))
        (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable (by simp) x)
      simpa [g] using h

lemma test (u : Fields (univ : Set (Space 1))) (hu : Solenoidal u)
    (f : ℝ → ℝ) (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x : Space 1, u x 0 * deriv f (x 0)) = 0 := by
  let p : Space 1 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h := hu (f ∘ p) (hd.comp p.contDiff)
    (hc.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)) (subset_univ _)
  rw [← setIntegral_univ]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  have he := ((hd.differentiable (by simp) (p x)).hasDerivAt.comp_hasFDerivAt x
    p.hasFDerivAt).fderiv
  simp [pairing, he, p]

noncomputable abbrev D := deriv smoothTransition

lemma dSupp : Function.support D ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  by_contra h
  apply hx
  rcases not_and_or.mp h with h | h
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hy => smoothTransition.zero_of_nonpos (le_of_lt hy)
    exact he.deriv_eq.trans (deriv_const _ _)
  · have he : smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hy => smoothTransition.one_of_one_le (le_of_lt hy)
    exact he.deriv_eq.trans (deriv_const _ _)

lemma smooth : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff

lemma dc : Continuous D := smooth.continuous_deriv (by simp)

lemma mass : (∫ x : Space 1, D (x 0)) = 1 := by
  refine ((volume_preserving_funUnique (Fin 1) ℝ).integral_comp
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding D).trans ?_
  have hi : (Icc (0 : ℝ) 1).indicator D = D := by
    ext x
    by_cases h : x ∈ Icc (0 : ℝ) 1
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact (not_ne_iff.mp (mt (@dSupp x) h)).symm
  calc
    _ = ∫ x in Icc (0 : ℝ) 1, D x := by rw [← integral_indicator measurableSet_Icc, hi]
    _ = 1 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact (intervalIntegral.integral_deriv_eq_sub (f := smoothTransition)
        (fun x _ => smooth.differentiable (by simp) x)
        (dc.intervalIntegrable _ _)).trans (by
          rw [smoothTransition.one_of_one_le le_rfl, smoothTransition.zero_of_nonpos le_rfl, sub_zero])

lemma impossible (u : Fields (univ : Set (Space 1))) (hu : Solenoidal u)
    (hi : Integrable (fun x => u x 0))
    (hm : (∫ x, u x 0 * D (x 0)) = 1) : False := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_support_subset_isCompact isCompact_Icc dSupp).exists_bound_of_continuous dc
  let M := ∫ x, ‖u x 0‖
  let R := max 1 (M * C + 1)
  have hr : 1 ≤ R := le_max_left _ _
  have hp : 0 < R := by linarith
  let f := fun t : ℝ => smoothTransition t - smoothTransition (t / R)
  have hd : ContDiff ℝ ∞ f := smooth.sub (smooth.comp (contDiff_id.div_const R))
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := R))
    intro t ht
    by_contra hn
    apply ht
    rcases not_and_or.mp hn with h | h
    · have h0 := le_of_not_ge h
      exact sub_eq_zero.mpr ((smoothTransition.zero_of_nonpos h0).trans
        (smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h0 hp.le)).symm)
    · have h1 := le_of_not_ge h
      exact sub_eq_zero.mpr ((smoothTransition.one_of_one_le (hr.trans h1)).trans
        (smoothTransition.one_of_one_le ((one_le_div hp).mpr h1)).symm)
  have df (t : ℝ) : deriv f t = D t - D (t / R) * (1 / R) := by
    have h := smooth.differentiable (by simp)
    exact ((h t).hasDerivAt.sub ((h (t / R)).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const R))).deriv
  let g := fun x : Space 1 => D (x 0 / R) * (1 / R)
  have hg (x) : ‖g x‖ ≤ C / R := by
    unfold g
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / R), ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hC _) hp.le
  have ht := test u hu f hd hc
  simp_rw [df, mul_sub] at ht
  have ia : Integrable (fun x => u x 0 * D (x 0)) :=
    hi.mul_bdd (dc.comp (continuous_apply 0)).aestronglyMeasurable
      (Eventually.of_forall fun x => hC (x 0))
  have ib : Integrable (fun x => u x 0 * g x) :=
    hi.mul_bdd (show Continuous g by unfold g; fun_prop).aestronglyMeasurable
      (Eventually.of_forall hg)
  rw [integral_sub ia ib, hm] at ht
  have hb := norm_integral_le_of_norm_le (f := fun x => u x 0 * g x)
    (hi.norm.mul_const (C / R)) (Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg x) (norm_nonneg _))
  rw [← sub_eq_zero.mp ht, norm_one, integral_mul_const, ← mul_div_assoc, one_le_div hp] at hb
  exact (not_lt_of_ge hb) (lt_of_lt_of_le (lt_add_one (M * C)) (le_max_right _ _))

end OMA.Aux_arxiv_2408_04513

open OMA.S_arxiv_2408_04513 OMA.Aux_arxiv_2408_04513 MeasureTheory Set Metric

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_04513.main) := by
  intro H
  let s := ball (0 : Space 1) 2
  have hs : IsOpen s := isOpen_ball
  have hb : Bornology.IsBounded s := isBounded_ball
  obtain ⟨E, hE, hS⟩ := H 1 (by decide) s ⟨0, mem_ball_self (by norm_num)⟩ hs hb
    (convex_ball _ _)
  let : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hm : MemLp (fun _ => (1 : Space 1)) 1 (volume.restrict s) := memLp_const _
  let u := hm.toLp _
  have hu : u =ᵐ[volume.restrict s] fun _ => (1 : Space 1) := hm.coeFn_toLp
  have hv := hS u (localZero hs.measurableSet u hu)
  have hi := (memLp_one_iff_integrable.mp (Lp.memLp (E u))).eval 0
  refine impossible (E u) hv ?_ ?_
  · exact integrableOn_univ.mp hi
  · refine Eq.trans (integral_congr_ae ?_) mass
    have he := (ae_restrict_iff' hs.measurableSet).mp ((hE u).trans hu)
    filter_upwards [he] with x hx
    by_cases h : D (x 0) = 0
    · simp [h]
    have ht := dSupp h
    have hxs : x ∈ s := by
      rw [show s = ball (0 : Space 1) 2 from rfl, mem_ball, dist_zero_right, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 2)]
      intro i
      rw [Subsingleton.elim i 0, Real.norm_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (by norm_num)
    simp [hx hxs]
