import OMAStatements.S_mo_370684
import Mathlib

-- Problem: mo-370684
-- Upstream: https://mathoverflow.net/questions/370684
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set MeasureTheory OMA.S_mo_370684
open scoped ENNReal NNReal Laplacian

theorem OMA.solution : type_of% @OMA.S_mo_370684.main := by
  classical
  intro n _ hlocal M _ _ _ _ μ _ ι P hcover A F hcont hnonpos hneg hpsh
  have hop (j : ι) : IsOpen (P j).domain :=
    (P j).chart.continuousOn.isOpen_inter_preimage (P j).chart.open_source Metric.isOpen_ball
  let good (s : Set M) := ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0, ∀ φ ∈ F,
    (∫⁻ x in s, ENNReal.ofReal (Real.exp (-a * φ x)) ∂μ) ≤ C
  have single (j : ι) : good (P j).domain := by
    let p := P j
    let m := (μ p.domain).toReal
    have hm : 0 < m := ENNReal.toReal_pos p.mass_pos.ne' (measure_ne_top _ _)
    let K := ((A : ℝ) + 1) / m
    have hK : 0 < K := by unfold K; positivity
    let B : ℝ := p.potential_bound
    have hr := p.radius_pos
    obtain ⟨a, ha, C, hC⟩ := hlocal (4 * p.radius) (by positivity) (K + B) B
    let D : ℝ≥0 := ⟨Real.exp (a * B), (Real.exp_pos _).le⟩
    refine ⟨a, ha, D * (p.density_bound * C), ?_⟩
    intro φ hφ
    have hex : ∃ x ∈ p.domain, -φ x ≤ K := by
      by_contra! h
      have hh : (∫⁻ _ in p.domain, ENNReal.ofReal K ∂μ) ≤ A :=
        (setLIntegral_mono' (hop j).measurableSet
          (fun x hx => ENNReal.ofReal_le_ofReal (h x hx).le)).trans
          ((setLIntegral_le_lintegral _ (fun x => ENNReal.ofReal (-φ x))).trans (hneg φ hφ))
      rw [setLIntegral_const] at hh
      have he : ENNReal.ofReal (K * m) ≤ A := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact hh
      rw [show K * m = (A : ℝ) + 1 from div_mul_cancel₀ _ hm.ne'] at he
      exact (not_lt_of_ge he) (by
        conv_lhs => rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    obtain ⟨x, hx, hxK⟩ := hex
    let z := p.chart x
    have hz : dist z p.center < p.radius := hx.2
    have sub : Metric.ball z (4 * p.radius) ⊆ Metric.ball p.center (5 * p.radius) :=
      Metric.ball_subset_ball' (by linarith)
    have sub' : Metric.ball p.center p.radius ⊆ Metric.ball z (4 * p.radius / 2) :=
      Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
    let f := chartPotential p.chart p.potential φ
    have hf (w) (hw : w ∈ Metric.ball p.center (5 * p.radius)) :
        f w = φ (p.chart.symm w) + p.potential w := by
      simp [f, chartPotential, p.large_ball hw]
    have hs := hpsh φ hφ j
    have hl := hC z f ⟨hs.1.mono sub, fun w hw => hs.2 w (sub hw)⟩
    have hcenter : -(K + B) ≤ f z := by
      have hball := sub (Metric.mem_ball_self (show 0 < 4 * p.radius by positivity))
      rw [hf z hball, show p.chart.symm z = x from p.chart.left_inv hx.1]
      have hb : -B ≤ p.potential z := (abs_le.mp (p.abs_potential_le z hball)).1
      linarith
    specialize hl hcenter (by
      intro w hw
      rw [hf w (sub hw)]
      exact add_le_of_nonpos_of_le (hnonpos φ hφ _) (abs_le.mp (p.abs_potential_le _ (sub hw))).2)
    let g := fun w => ENNReal.ofReal (Real.exp (-a * f w))
    have hfm : Measurable f := by
      unfold f chartPotential
      exact (((hcont φ hφ).comp_continuousOn p.chart.symm.continuousOn).add
        p.potential_cont).measurable_piecewise continuous_const.continuousOn
          p.chart.open_target.measurableSet
    have hgm : Measurable g := (measurable_const.mul hfm).exp.ennreal_ofReal
    have hcm : Measurable (chartCoord p.chart) := by
      unfold chartCoord
      exact p.chart.continuousOn.measurable_piecewise continuous_const.continuousOn
        p.chart.open_source.measurableSet
    refine le_trans (b := ∫⁻ y in p.domain, (D : ℝ≥0∞) * g (chartCoord p.chart y) ∂μ) ?_ ?_
    · apply setLIntegral_mono' (hop j).measurableSet
      intro y hy
      have hyb : p.chart y ∈ Metric.ball p.center (5 * p.radius) :=
        Metric.ball_subset_ball (by linarith : p.radius ≤ 5 * p.radius) hy.2
      have hb : p.potential (p.chart y) ≤ B := (abs_le.mp (p.abs_potential_le _ hyb)).2
      rw [show chartCoord p.chart y = p.chart y by unfold chartCoord; exact Set.piecewise_eq_of_mem _ _ _ hy.1]
      unfold g
      rw [hf _ hyb, p.chart.left_inv hy.1, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul D.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      change _ ≤ Real.exp (a * B) * _
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    · rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← lintegral_map hgm hcm,
        ENNReal.coe_mul, ENNReal.coe_mul]
      apply mul_le_mul_right
      refine (lintegral_mono' p.map_le (le_refl g)).trans ?_
      rw [lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right ((lintegral_mono' (Measure.restrict_mono sub' le_rfl)
        (le_refl g)).trans hl) _
  have finiteGood (s : Finset ι) : good (⋃ j ∈ s, (P j).domain) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, one_pos, 0, ?_⟩
      simp
    | @insert j s _ ih =>
      rw [Finset.set_biUnion_insert]
      obtain ⟨a, ha, C, hC⟩ := single j
      obtain ⟨b, hb, D, hD⟩ := ih
      refine ⟨min a b, lt_min ha hb, C + D, ?_⟩
      intro φ hφ
      have mono (t : Set M) (c : ℝ) (hc : min a b ≤ c) :
          (∫⁻ x in t, ENNReal.ofReal (Real.exp (-(min a b) * φ x)) ∂μ) ≤
          ∫⁻ x in t, ENNReal.ofReal (Real.exp (-c * φ x)) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_right (neg_le_neg hc) (hnonpos φ hφ x)))
      rw [ENNReal.coe_add]
      exact (lintegral_union_le _ _ _).trans (add_le_add
        ((mono _ _ (min_le_left _ _)).trans (hC φ hφ))
        ((mono _ _ (min_le_right _ _)).trans (hD φ hφ)))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hop hcover.ge
  have H := finiteGood s
  rw [eq_univ_of_univ_subset hs] at H
  simpa only [good, Measure.restrict_univ] using H
