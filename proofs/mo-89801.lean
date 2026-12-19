import OMAStatements.S_mo_89801
import Mathlib

namespace OMA.S_mo_89801

open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal

private lemma chi_abs_le_one (ξ v : ℝ) : |chi ξ v| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

private lemma measurable_chi : Measurable (fun p : ℝ × ℝ => chi p.1 p.2) := by
  unfold chi
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 0} :=
    (measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const)
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const measurable_const)

private lemma chi_sq_eq_indicator (v ξ : ℝ) :
    (chi ξ v) ^ 2 = (Icc (min 0 v) (max 0 v)).indicator (1 : ℝ → ℝ) ξ := by
  unfold chi
  by_cases hv : 0 ≤ v
  · rw [min_eq_left hv, max_eq_right hv]
    by_cases h : 0 ≤ ξ ∧ ξ ≤ v
    · simp [h]
    · have h2 : ¬(v ≤ ξ ∧ ξ ≤ 0) := by
        intro ⟨h1, h2⟩
        exact h ⟨by linarith, by linarith⟩
      simp [h, h2]
  · push_neg at hv
    rw [min_eq_right hv.le, max_eq_left hv.le]
    have h1 : ¬(0 ≤ ξ ∧ ξ ≤ v) := by
      intro ⟨ha, hb⟩
      linarith
    by_cases h2 : v ≤ ξ ∧ ξ ≤ 0
    · simp [h1, h2]
    · simp [h1, h2]

private lemma integrable_chi_sq (v : ℝ) : Integrable (fun ξ => (chi ξ v) ^ 2) := by
  simp_rw [chi_sq_eq_indicator]
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by simp)

private lemma integral_chi_sq (v : ℝ) : ∫ ξ, (chi ξ v) ^ 2 = |v| := by
  simp_rw [chi_sq_eq_indicator]
  rw [integral_indicator_one measurableSet_Icc]
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
  by_cases hv : 0 ≤ v
  · rw [max_eq_right hv, min_eq_left hv, abs_of_nonneg hv, sub_zero]
  · push_neg at hv
    rw [max_eq_left hv.le, min_eq_right hv.le, abs_of_neg hv, zero_sub]

private lemma lintegral_chi_sub_of_le {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ ξ, ‖chi ξ a - chi ξ b‖ₑ = ‖a - b‖ₑ := by
  have hfin : ({0, a, b} : Set ℝ).Finite := by simp
  have hzero : volume ({0, a, b} : Set ℝ) = 0 := hfin.measure_zero volume
  have hae : (fun ξ => ‖chi ξ a - chi ξ b‖ₑ) =ᵐ[volume]
      (Ioo a b).indicator (1 : ℝ → ℝ≥0∞) := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    have h0 : ξ ≠ 0 := by intro h; exact hξ (by simp [h])
    have ha : ξ ≠ a := by intro h; exact hξ (by simp [h])
    have hb : ξ ≠ b := by intro h; exact hξ (by simp [h])
    unfold chi
    by_cases hI : ξ ∈ Ioo a b
    · rw [Set.indicator_of_mem hI, Pi.one_apply]
      rcases hI with ⟨hax, hxb⟩
      rcases lt_or_gt_of_ne h0 with hx0 | hx0
      · have h1 : ¬(0 ≤ ξ ∧ ξ ≤ a) := fun h => by linarith
        have h2 : ¬(0 ≤ ξ ∧ ξ ≤ b) := fun h => by linarith
        have h3 : a ≤ ξ ∧ ξ ≤ 0 := ⟨hax.le, hx0.le⟩
        have h4 : ¬(b ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
        rw [if_neg h1, if_pos h3, if_neg h2, if_neg h4]
        norm_num
      · have h1 : ¬(0 ≤ ξ ∧ ξ ≤ a) := fun h => by linarith
        have h2 : 0 ≤ ξ ∧ ξ ≤ b := ⟨hx0.le, hxb.le⟩
        have h3 : ¬(a ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
        rw [if_neg h1, if_neg h3, if_pos h2]
        norm_num
    · rw [Set.indicator_of_notMem hI]
      have hnot : ξ < a ∨ b < ξ := by
        rcases lt_or_gt_of_ne ha with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hb with h' | h'
          · exact False.elim (hI ⟨h, h'⟩)
          · exact Or.inr h'
      rcases hnot with hxa | hbx
      · rcases lt_or_gt_of_ne h0 with hx0 | hx0
        · have h1 : ¬(0 ≤ ξ ∧ ξ ≤ a) := fun h => by linarith
          have h2 : ¬(0 ≤ ξ ∧ ξ ≤ b) := fun h => by linarith
          have h3 : ¬(a ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
          have h4 : ¬(b ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
          simp [h1, h2, h3, h4]
        · have h1 : 0 ≤ ξ ∧ ξ ≤ a := ⟨hx0.le, hxa.le⟩
          have h2 : 0 ≤ ξ ∧ ξ ≤ b := ⟨hx0.le, by linarith⟩
          simp [h1, h2]
      · rcases lt_or_gt_of_ne h0 with hx0 | hx0
        · have h1 : ¬(0 ≤ ξ ∧ ξ ≤ a) := fun h => by linarith
          have h2 : ¬(0 ≤ ξ ∧ ξ ≤ b) := fun h => by linarith
          have h3 : a ≤ ξ ∧ ξ ≤ 0 := ⟨by linarith, hx0.le⟩
          have h4 : b ≤ ξ ∧ ξ ≤ 0 := ⟨hbx.le, hx0.le⟩
          simp [h1, h2, h3, h4]
        · have h1 : ¬(0 ≤ ξ ∧ ξ ≤ a) := fun h => by linarith
          have h2 : ¬(0 ≤ ξ ∧ ξ ≤ b) := fun h => by linarith
          have h3 : ¬(a ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
          have h4 : ¬(b ≤ ξ ∧ ξ ≤ 0) := fun h => by linarith
          simp [h1, h2, h3, h4]
  rw [lintegral_congr_ae hae, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]

private lemma lintegral_chi_sub (a b : ℝ) :
    ∫⁻ ξ, ‖chi ξ a - chi ξ b‖ₑ = ‖a - b‖ₑ := by
  rcases le_total a b with hab | hba
  · exact lintegral_chi_sub_of_le hab
  · have h1 : ∀ ξ, ‖chi ξ a - chi ξ b‖ₑ = ‖chi ξ b - chi ξ a‖ₑ := fun ξ => by
      rw [← enorm_neg, neg_sub]
    simp_rw [h1]
    rw [lintegral_chi_sub_of_le hba, ← enorm_neg, neg_sub]

private lemma lintegral_chi (a : ℝ) : ∫⁻ ξ, ‖chi ξ a‖ₑ = ‖a‖ₑ := by
  have hzero : volume ({0} : Set ℝ) = 0 := by simp
  have hae : (fun ξ => ‖chi ξ a‖ₑ) =ᵐ[volume] (fun ξ => ‖chi ξ a - chi ξ 0‖ₑ) := by
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ξ hξ
    have h0 : ξ ≠ 0 := by simpa using hξ
    have hc : chi ξ 0 = 0 := by
      unfold chi
      have h1 : ¬(0 ≤ ξ ∧ ξ ≤ 0) := fun h => h0 (le_antisymm h.2 h.1)
      simp [h1]
    simp [hc]
  rw [lintegral_congr_ae hae, lintegral_chi_sub, sub_zero]

private lemma measurePreserving_sub_left_st {d : ℕ} (z : SpaceTime d) :
    MeasurePreserving (fun w : SpaceTime d => z - w) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_sub_left (volume : Measure ℝ) z.1).prod
    (Measure.measurePreserving_sub_left (volume : Measure (Fin d → ℝ)) z.2)

private lemma measurePreserving_sub_right_st {d : ℕ} (w : SpaceTime d) :
    MeasurePreserving (fun z : SpaceTime d => z - w) volume volume := by
  have heq : (fun z : SpaceTime d => z - w) =
      (fun y : SpaceTime d => 0 - y) ∘ (fun z : SpaceTime d => w - z) := by
    ext z <;> simp
  rw [heq]
  exact (measurePreserving_sub_left_st 0).comp (measurePreserving_sub_left_st w)

private lemma l1_translation_tendsto {d : ℕ} {f : SpaceTime d → ℝ}
    (hf_meas : Measurable f) (hf : Integrable f) :
    ∀ δ : ℝ≥0∞, 0 < δ → ∃ r > (0 : ℝ), ∀ w ∈ Metric.ball (0 : SpaceTime d) r,
      ∫⁻ z, ‖f (z - w) - f z‖ₑ ≤ δ := by
  intro δ hδ
  set η : ℝ≥0∞ := min (δ / 3) 1
  have hη_pos : 0 < η := lt_min (ENNReal.div_pos hδ.ne' (by norm_num)) zero_lt_one
  have hη_top : η ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top)
  have hη_le : η ≤ δ / 3 := min_le_left _ _
  have hmem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  obtain ⟨g, hg_supp, hg_eLp, hg_cont, _⟩ :=
    hmem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hη_pos.ne'
  have hg_l1 : ∫⁻ z, ‖f z - g z‖ₑ ≤ η := by
    simpa [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using hg_eLp
  set S : Set (SpaceTime d) := tsupport g
  have hS : IsCompact S := hg_supp
  set T : Set (SpaceTime d) :=
    S ∪ (fun p : SpaceTime d × SpaceTime d => p.1 + p.2) '' (S ×ˢ Metric.closedBall 0 1)
  have hT_comp : IsCompact T :=
    hS.union ((hS.prod (isCompact_closedBall 0 1)).image (continuous_fst.add continuous_snd))
  have hT_meas : MeasurableSet T := hT_comp.isClosed.measurableSet
  have hT_lt_top : volume T < ⊤ := hT_comp.measure_lt_top
  set M : ℝ := (volume T).toReal + 1
  have hM_pos : 0 < M := by positivity
  have hT_le_M : volume T ≤ ENNReal.ofReal M := by
    calc volume T = ENNReal.ofReal (volume T).toReal := (ENNReal.ofReal_toReal hT_lt_top.ne).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by linarith)
  have hη_toReal_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_top
  set c : ℝ := η.toReal / M
  have hc_pos : 0 < c := div_pos hη_toReal_pos hM_pos
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.uniformContinuous_iff.mp hg_uc c hc_pos
  refine ⟨min r₁ 1, lt_min hr₁_pos zero_lt_one, ?_⟩
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw_r₁ : ‖w‖ < r₁ := lt_of_lt_of_le hw (min_le_left _ _)
  have hw_one : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_right _ _)
  have hg_diff : ∫⁻ z, ‖g (z - w) - g z‖ₑ ≤ η := by
    have hsupp_g : ∀ z ∉ T, ‖g (z - w) - g z‖ₑ = 0 := by
      intro z hz
      have hzS : z ∉ S := fun h => hz (Or.inl h)
      have hzwS : z - w ∉ S := by
        intro h
        apply hz
        refine Or.inr ⟨(z - w, w), ⟨h, ?_⟩, sub_add_cancel z w⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hw_one.le
      have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hzS
      have hgzw : g (z - w) = 0 := image_eq_zero_of_notMem_tsupport hzwS
      simp [hgz, hgzw]
    have heq : (fun z => ‖g (z - w) - g z‖ₑ) = T.indicator (fun z => ‖g (z - w) - g z‖ₑ) := by
      ext z
      by_cases hz : z ∈ T
      · simp [hz]
      · simp [hz, hsupp_g z hz]
    rw [heq, lintegral_indicator hT_meas]
    have hpt : ∀ z ∈ T, ‖g (z - w) - g z‖ₑ ≤ ENNReal.ofReal c := by
      intro z _
      have hdist : dist (z - w) z < r₁ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact hw_r₁
      have hlt : dist (g (z - w)) (g z) < c := hr₁ hdist
      rw [Real.enorm_eq_ofReal_abs, ← Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal hlt.le
    calc ∫⁻ z in T, ‖g (z - w) - g z‖ₑ
        ≤ ∫⁻ _ in T, ENNReal.ofReal c := setLIntegral_mono' hT_meas hpt
      _ = ENNReal.ofReal c * volume T := by simp
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal (c * M) := (ENNReal.ofReal_mul hc_pos.le).symm
      _ = ENNReal.ofReal η.toReal := by rw [div_mul_cancel₀ _ hM_pos.ne']
      _ = η := ENNReal.ofReal_toReal hη_top
  have htri : ∀ z, ‖f (z - w) - f z‖ₑ ≤
      ‖f (z - w) - g (z - w)‖ₑ + ‖g (z - w) - g z‖ₑ + ‖f z - g z‖ₑ := by
    intro z
    have hsplit : f (z - w) - f z = (f (z - w) - g (z - w)) + (g (z - w) - g z) + (g z - f z) := by
      ring
    rw [hsplit]
    calc ‖(f (z - w) - g (z - w)) + (g (z - w) - g z) + (g z - f z)‖ₑ
        ≤ ‖(f (z - w) - g (z - w)) + (g (z - w) - g z)‖ₑ + ‖g z - f z‖ₑ := enorm_add_le _ _
      _ ≤ ‖f (z - w) - g (z - w)‖ₑ + ‖g (z - w) - g z‖ₑ + ‖g z - f z‖ₑ :=
          add_le_add (enorm_add_le _ _) le_rfl
      _ = ‖f (z - w) - g (z - w)‖ₑ + ‖g (z - w) - g z‖ₑ + ‖f z - g z‖ₑ := by
          rw [← enorm_neg (g z - f z), neg_sub]
  have hm1 : Measurable (fun z => ‖f (z - w) - g (z - w)‖ₑ) :=
    ((hf_meas.comp (measurable_id.sub measurable_const)).sub
      (hg_cont.measurable.comp (measurable_id.sub measurable_const))).enorm
  have hm2 : Measurable (fun z => ‖g (z - w) - g z‖ₑ) :=
    ((hg_cont.measurable.comp (measurable_id.sub measurable_const)).sub
      hg_cont.measurable).enorm
  have hshift : ∫⁻ z, ‖f (z - w) - g (z - w)‖ₑ = ∫⁻ z, ‖f z - g z‖ₑ :=
    (measurePreserving_sub_right_st w).lintegral_comp_emb
      (MeasurableEquiv.subRight w).measurableEmbedding (fun z => ‖f z - g z‖ₑ)
  calc ∫⁻ z, ‖f (z - w) - f z‖ₑ
      ≤ ∫⁻ z, (‖f (z - w) - g (z - w)‖ₑ + ‖g (z - w) - g z‖ₑ + ‖f z - g z‖ₑ) :=
        lintegral_mono htri
    _ = (∫⁻ z, (‖f (z - w) - g (z - w)‖ₑ + ‖g (z - w) - g z‖ₑ)) + ∫⁻ z, ‖f z - g z‖ₑ :=
        lintegral_add_left (hm1.add hm2) _
    _ = (∫⁻ z, ‖f (z - w) - g (z - w)‖ₑ) + (∫⁻ z, ‖g (z - w) - g z‖ₑ) + ∫⁻ z, ‖f z - g z‖ₑ := by
        rw [lintegral_add_left hm1]
    _ = (∫⁻ z, ‖f z - g z‖ₑ) + (∫⁻ z, ‖g (z - w) - g z‖ₑ) + ∫⁻ z, ‖f z - g z‖ₑ := by
        rw [hshift]
    _ ≤ η + η + η := add_le_add (add_le_add hg_l1 hg_diff) hg_l1
    _ ≤ δ / 3 + δ / 3 + δ / 3 := add_le_add (add_le_add hη_le hη_le) hη_le
    _ = δ := by
        have h3 : δ / 3 + δ / 3 + δ / 3 = δ / 3 * 3 := by
          rw [show (3 : ℝ≥0∞) = 1 + 1 + 1 by norm_num, mul_add, mul_add, mul_one]
        rw [h3, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

private lemma smoothChi_pointwise_bound {d : ℕ} {ρ u' : SpaceTime d → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ w, 0 ≤ ρ w) (hρ_mass : ∫ w, ρ w = 1)
    (hu'_meas : Measurable u') (hu'_int : Integrable u') (z : SpaceTime d) :
    ‖(∫ ξ, (smoothChi ρ u' z ξ) ^ 2) - |u' z|‖ₑ ≤
      2 * ∫⁻ w, ENNReal.ofReal (ρ w) * ‖u' (z - w) - u' z‖ₑ := by
  have hρ_int : Integrable ρ := hρ_cont.integrable_of_hasCompactSupport hρ_supp
  obtain ⟨C, hC⟩ := hρ_supp.exists_bound_of_continuousOn hρ_cont.continuousOn
  set C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  have hρ_le_C' : ∀ w, ρ w ≤ C' := by
    intro w
    by_cases hw : w ∈ tsupport ρ
    · exact le_trans (le_trans (le_abs_self _) (hC w hw)) (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hw]
      exact hC'_nn
  have h_int_w : ∀ ξ, Integrable (fun w => ρ w * chi ξ (u' (z - w))) := by
    intro ξ
    refine hρ_int.mono' ?_ ?_
    · exact (hρ_cont.measurable.mul
        (measurable_chi.comp (measurable_const.prodMk
          (hu'_meas.comp (measurable_const.sub measurable_id))))).aestronglyMeasurable
    · refine ae_of_all _ (fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn w)]
      calc ρ w * |chi ξ (u' (z - w))| ≤ ρ w * 1 :=
            mul_le_mul_of_nonneg_left (chi_abs_le_one _ _) (hρ_nn w)
        _ = ρ w := mul_one _
  have h_abs_smooth : ∀ ξ, |smoothChi ρ u' z ξ| ≤ 1 := by
    intro ξ
    unfold smoothChi
    rw [← Real.norm_eq_abs]
    calc ‖∫ w, ρ w * chi ξ (u' (z - w))‖
        ≤ ∫ w, ‖ρ w * chi ξ (u' (z - w))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w, ρ w := by
          refine integral_mono (h_int_w ξ).norm hρ_int (fun w => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn w)]
          calc ρ w * |chi ξ (u' (z - w))| ≤ ρ w * 1 :=
                mul_le_mul_of_nonneg_left (chi_abs_le_one _ _) (hρ_nn w)
            _ = ρ w := mul_one _
      _ = 1 := hρ_mass
  have h_smooth_sub : ∀ ξ, ‖smoothChi ρ u' z ξ - chi ξ (u' z)‖ₑ ≤
      ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ := by
    intro ξ
    have hconst : ∫ w, ρ w * chi ξ (u' z) = chi ξ (u' z) := by
      rw [integral_mul_const, hρ_mass, one_mul]
    have hsub : smoothChi ρ u' z ξ - chi ξ (u' z) =
        ∫ w, ρ w * (chi ξ (u' (z - w)) - chi ξ (u' z)) := by
      unfold smoothChi
      conv_lhs => rw [← hconst]
      rw [← integral_sub (h_int_w ξ) (hρ_int.mul_const _)]
      congr 1; ext w; ring
    rw [hsub]
    calc ‖∫ w, ρ w * (chi ξ (u' (z - w)) - chi ξ (u' z))‖ₑ
        ≤ ∫⁻ w, ‖ρ w * (chi ξ (u' (z - w)) - chi ξ (u' z))‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ := by
          congr 1; ext w
          rw [enorm_mul, Real.enorm_eq_ofReal (hρ_nn w)]
  have h_sm_prod : StronglyMeasurable
      (fun p : ℝ × SpaceTime d => ρ p.2 * chi p.1 (u' (z - p.2))) := by
    have hm : Measurable (fun p : ℝ × SpaceTime d => ρ p.2 * chi p.1 (u' (z - p.2))) :=
      (hρ_cont.measurable.comp measurable_snd).mul
        (measurable_chi.comp (measurable_fst.prodMk
          (hu'_meas.comp (measurable_const.sub measurable_snd))))
    exact hm.stronglyMeasurable
  have h_sm_smooth : StronglyMeasurable (fun ξ => smoothChi ρ u' z ξ) :=
    h_sm_prod.integral_prod_right
  have h_int_sq : Integrable (fun ξ => (smoothChi ρ u' z ξ) ^ 2) := by
    refine ⟨(h_sm_smooth.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∀ ξ, ‖(smoothChi ρ u' z ξ) ^ 2‖ₑ ≤ ‖smoothChi ρ u' z ξ‖ₑ := by
      intro ξ
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_pow, sq]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (abs_nonneg _) (h_abs_smooth ξ))
    have h2 : ∀ ξ, ‖smoothChi ρ u' z ξ‖ₑ ≤
        ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w))‖ₑ := by
      intro ξ
      unfold smoothChi
      calc ‖∫ w, ρ w * chi ξ (u' (z - w))‖ₑ
          ≤ ∫⁻ w, ‖ρ w * chi ξ (u' (z - w))‖ₑ := enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w))‖ₑ := by
            congr 1; ext w
            rw [enorm_mul, Real.enorm_eq_ofReal (hρ_nn w)]
    have hm_integrand : Measurable
        (fun p : ℝ × SpaceTime d => ENNReal.ofReal (ρ p.2) * ‖chi p.1 (u' (z - p.2))‖ₑ) :=
      (ENNReal.measurable_ofReal.comp (hρ_cont.measurable.comp measurable_snd)).mul
        ((measurable_chi.comp (measurable_fst.prodMk
          (hu'_meas.comp (measurable_const.sub measurable_snd)))).enorm)
    calc ∫⁻ ξ, ‖(smoothChi ρ u' z ξ) ^ 2‖ₑ
        ≤ ∫⁻ ξ, ‖smoothChi ρ u' z ξ‖ₑ := lintegral_mono h1
      _ ≤ ∫⁻ ξ, ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w))‖ₑ := lintegral_mono h2
      _ = ∫⁻ w, ∫⁻ ξ, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w))‖ₑ :=
          lintegral_lintegral_swap hm_integrand.aemeasurable
      _ = ∫⁻ w, ENNReal.ofReal (ρ w) * ∫⁻ ξ, ‖chi ξ (u' (z - w))‖ₑ := by
          congr 1; ext w
          exact lintegral_const_mul _
            ((measurable_chi.comp (measurable_id.prodMk measurable_const)).enorm)
      _ = ∫⁻ w, ENNReal.ofReal (ρ w) * ‖u' (z - w)‖ₑ := by
          simp_rw [lintegral_chi]
      _ ≤ ∫⁻ w, ENNReal.ofReal C' * ‖u' (z - w)‖ₑ :=
          lintegral_mono (fun w => by have := hρ_le_C' w; gcongr)
      _ = ENNReal.ofReal C' * ∫⁻ w, ‖u' (z - w)‖ₑ :=
          lintegral_const_mul _ ((hu'_meas.comp (measurable_const.sub measurable_id)).enorm)
      _ = ENNReal.ofReal C' * ∫⁻ x, ‖u' x‖ₑ := by
          congr 1
          exact (measurePreserving_sub_left_st z).lintegral_comp_emb
            (MeasurableEquiv.subLeft z).measurableEmbedding (fun x => ‖u' x‖ₑ)
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu'_int.2
  have h_sq_diff : ∀ ξ, ‖(smoothChi ρ u' z ξ) ^ 2 - (chi ξ (u' z)) ^ 2‖ₑ ≤
      2 * ‖smoothChi ρ u' z ξ - chi ξ (u' z)‖ₑ := by
    intro ξ
    have hfac : (smoothChi ρ u' z ξ) ^ 2 - (chi ξ (u' z)) ^ 2 =
        (smoothChi ρ u' z ξ + chi ξ (u' z)) * (smoothChi ρ u' z ξ - chi ξ (u' z)) := by ring
    rw [hfac, enorm_mul]
    have hsum : ‖smoothChi ρ u' z ξ + chi ξ (u' z)‖ₑ ≤ 2 := by
      rw [Real.enorm_eq_ofReal_abs]
      have habs : |smoothChi ρ u' z ξ + chi ξ (u' z)| ≤ 2 :=
        le_trans (abs_add_le _ _) (by linarith [h_abs_smooth ξ, chi_abs_le_one ξ (u' z)])
      exact le_trans (ENNReal.ofReal_le_ofReal habs) (by norm_num)
    gcongr
  have hm_swap : Measurable (fun p : ℝ × SpaceTime d =>
      ENNReal.ofReal (ρ p.2) * ‖chi p.1 (u' (z - p.2)) - chi p.1 (u' z)‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (hρ_cont.measurable.comp measurable_snd)).mul
      (((measurable_chi.comp (measurable_fst.prodMk
          (hu'_meas.comp (measurable_const.sub measurable_snd)))).sub
        (measurable_chi.comp (measurable_fst.prodMk measurable_const))).enorm)
  rw [← integral_chi_sq (u' z), ← integral_sub h_int_sq (integrable_chi_sq (u' z))]
  calc ‖∫ ξ, ((smoothChi ρ u' z ξ) ^ 2 - (chi ξ (u' z)) ^ 2)‖ₑ
      ≤ ∫⁻ ξ, ‖(smoothChi ρ u' z ξ) ^ 2 - (chi ξ (u' z)) ^ 2‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ ξ, 2 * ‖smoothChi ρ u' z ξ - chi ξ (u' z)‖ₑ := lintegral_mono h_sq_diff
    _ ≤ ∫⁻ ξ, 2 * ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ :=
        lintegral_mono (fun ξ => by have := h_smooth_sub ξ; gcongr)
    _ = 2 * ∫⁻ ξ, ∫⁻ w, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_swap)
    _ = 2 * ∫⁻ w, ∫⁻ ξ, ENNReal.ofReal (ρ w) * ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ := by
        rw [lintegral_lintegral_swap hm_swap.aemeasurable]
    _ = 2 * ∫⁻ w, ENNReal.ofReal (ρ w) * ∫⁻ ξ, ‖chi ξ (u' (z - w)) - chi ξ (u' z)‖ₑ := by
        congr 1; congr 1; ext w
        exact lintegral_const_mul _
          (((measurable_chi.comp (measurable_id.prodMk measurable_const)).sub
            (measurable_chi.comp (measurable_id.prodMk measurable_const))).enorm)
    _ = 2 * ∫⁻ w, ENNReal.ofReal (ρ w) * ‖u' (z - w) - u' z‖ₑ := by
        simp_rw [lintegral_chi_sub]

end OMA.S_mo_89801

theorem OMA.solution : type_of% @OMA.S_mo_89801.main := by
  open Set Filter Function MeasureTheory OMA.S_mo_89801 in
  open scoped Topology ContDiff ENNReal in
  intro d u A hu _ _ ρ hρ hρ_supp K hK hK_fut
  by_cases hK_empty : K = ∅
  · subst hK_empty
    simp [tendsto_const_nhds]
  have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK.exists_isMinOn hK_ne continuous_fst.continuousOn
  have ht₀_pos : 0 < z₀.1 := hK_fut hz₀_mem
  set r₀ : ℝ := z₀.1 / 2
  have hr₀_pos : 0 < r₀ := half_pos ht₀_pos
  set K' : Set (SpaceTime d) :=
    (fun p : SpaceTime d × SpaceTime d => p.1 - p.2) '' (K ×ˢ Metric.closedBall 0 r₀)
  have hK'_comp : IsCompact K' :=
    (hK.prod (isCompact_closedBall 0 r₀)).image (continuous_fst.sub continuous_snd)
  have hK'_fut : K' ⊆ future d := by
    rintro x ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    change 0 < (z - w).1
    have hz_ge : z₀.1 ≤ z.1 := hz₀_min hz
    have hw_le : ‖w.1‖ ≤ r₀ := by
      have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      exact le_trans h1 hw
    have hw1 : w.1 ≤ z₀.1 / 2 := le_trans (le_abs_self w.1) hw_le
    change 0 < z.1 - w.1
    linarith
  have hK_sub_K' : K ⊆ K' := by
    intro z hz
    refine ⟨(z, 0), ⟨hz, ?_⟩, sub_zero z⟩
    simp [Metric.mem_closedBall, hr₀_pos.le]
  have hu_K' : IntegrableOn u K' := hu K' hK'_comp hK'_fut
  set v : SpaceTime d → ℝ := hu_K'.aestronglyMeasurable.mk u
  have hv_meas : Measurable v := hu_K'.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have huv_ae : u =ᵐ[volume.restrict K'] v := hu_K'.aestronglyMeasurable.ae_eq_mk
  set u' : SpaceTime d → ℝ := K'.indicator v
  have hK'_meas : MeasurableSet K' := hK'_comp.isClosed.measurableSet
  have hu'_meas : Measurable u' := hv_meas.indicator hK'_meas
  have hu'_int : Integrable u' := by
    rw [integrable_indicator_iff hK'_meas]
    exact hu_K'.congr_fun_ae huv_ae
  have huu'_ae_K' : u =ᵐ[volume.restrict K'] u' := by
    filter_upwards [huv_ae, ae_restrict_mem hK'_meas] with x hxv hxK'
    rw [hxv, show u' x = K'.indicator v x from rfl, Set.indicator_of_mem hxK']
  have huu'_ae_K : u =ᵐ[volume.restrict K] u' :=
    ae_mono (Measure.restrict_mono hK_sub_K' le_rfl) huu'_ae_K'
  have hS_zero : volume {x ∈ K' | u x ≠ u' x} = 0 := by
    have h1 := (ae_restrict_iff' hK'_meas).mp huu'_ae_K'
    rw [ae_iff] at h1
    have hset : {x ∈ K' | u x ≠ u' x} = {x | ¬(x ∈ K' → u x = u' x)} := by
      ext x; simp
    rw [hset]
    exact h1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε₀ hε₀
  set δ : ℝ≥0∞ := ε₀ / 2
  have hδ_pos : 0 < δ := ENNReal.div_pos hε₀.ne' (by norm_num)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := l1_translation_tendsto hu'_meas hu'_int δ hδ_pos
  set r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀_pos hr₁_pos
  have hsupp_ev := hρ_supp r hr_pos
  have hpos_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  filter_upwards [hsupp_ev, hpos_ev] with ε hsupp_ε hε_pos
  obtain ⟨hρ_cd, hρ_cs, hρ_nn, hρ_mass⟩ := hρ ε hε_pos
  have hρ_cont : Continuous (ρ ε) := hρ_cd.continuous
  have hsmooth_eq : ∀ z ∈ K, ∀ ξ, smoothChi (ρ ε) u z ξ = smoothChi (ρ ε) u' z ξ := by
    intro z hz ξ
    unfold smoothChi
    refine integral_congr_ae ?_
    have hpre_zero : volume ((fun w => z - w) ⁻¹' {x ∈ K' | u x ≠ u' x}) = 0 := by
      rw [(measurePreserving_sub_left_st z).measure_preimage_emb
        (MeasurableEquiv.subLeft z).measurableEmbedding]
      exact hS_zero
    filter_upwards [compl_mem_ae_iff.mpr hpre_zero] with w hw
    by_cases hρw : ρ ε w = 0
    · simp [hρw]
    · have hw_ball : w ∈ Metric.ball (0 : SpaceTime d) r := hsupp_ε (Function.mem_support.mpr hρw)
      have hw_r₀ : w ∈ Metric.closedBall (0 : SpaceTime d) r₀ := by
        rw [Metric.mem_ball] at hw_ball
        rw [Metric.mem_closedBall]
        exact le_trans hw_ball.le (min_le_left _ _)
      have hzw_K' : z - w ∈ K' := ⟨(z, w), ⟨hz, hw_r₀⟩, rfl⟩
      have hzw_eq : u (z - w) = u' (z - w) := by
        by_contra hne
        exact hw ⟨hzw_K', hne⟩
      rw [hzw_eq]
  have hcongr_K : ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) u z ξ) ^ 2) - |u z|‖ₑ =
      ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) u' z ξ) ^ 2) - |u' z|‖ₑ := by
    refine setLIntegral_congr_fun_ae hK.isClosed.measurableSet ?_
    have hae_K := (ae_restrict_iff' hK.isClosed.measurableSet).mp huu'_ae_K
    filter_upwards [hae_K] with z hz hzK
    have hint : ∫ ξ, (smoothChi (ρ ε) u z ξ) ^ 2 = ∫ ξ, (smoothChi (ρ ε) u' z ξ) ^ 2 := by
      congr 1; ext ξ; rw [hsmooth_eq z hzK ξ]
    rw [hz hzK, hint]
  rw [hcongr_K]
  have hm_zw : Measurable (fun p : SpaceTime d × SpaceTime d =>
      ENNReal.ofReal (ρ ε p.2) * ‖u' (p.1 - p.2) - u' p.1‖ₑ) :=
    (ENNReal.measurable_ofReal.comp (hρ_cont.measurable.comp measurable_snd)).mul
      (((hu'_meas.comp (measurable_fst.sub measurable_snd)).sub
        (hu'_meas.comp measurable_fst)).enorm)
  have hρ_int : Integrable (ρ ε) := hρ_cont.integrable_of_hasCompactSupport hρ_cs
  have hρ_lint : ∫⁻ w, ENNReal.ofReal (ρ ε w) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn), hρ_mass]
    simp
  calc ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) u' z ξ) ^ 2) - |u' z|‖ₑ
      ≤ ∫⁻ z, ‖(∫ ξ, (smoothChi (ρ ε) u' z ξ) ^ 2) - |u' z|‖ₑ :=
        setLIntegral_le_lintegral K _
    _ ≤ ∫⁻ z, 2 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * ‖u' (z - w) - u' z‖ₑ :=
        lintegral_mono (fun z => smoothChi_pointwise_bound hρ_cont hρ_cs hρ_nn hρ_mass
          hu'_meas hu'_int z)
    _ = 2 * ∫⁻ z, ∫⁻ w, ENNReal.ofReal (ρ ε w) * ‖u' (z - w) - u' z‖ₑ :=
        lintegral_const_mul _ (Measurable.lintegral_prod_right' hm_zw)
    _ = 2 * ∫⁻ w, ∫⁻ z, ENNReal.ofReal (ρ ε w) * ‖u' (z - w) - u' z‖ₑ := by
        rw [lintegral_lintegral_swap hm_zw.aemeasurable]
    _ = 2 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * ∫⁻ z, ‖u' (z - w) - u' z‖ₑ := by
        congr 1; congr 1; ext w
        exact lintegral_const_mul _
          (((hu'_meas.comp (measurable_id.sub measurable_const)).sub hu'_meas).enorm)
    _ ≤ 2 * ∫⁻ w, ENNReal.ofReal (ρ ε w) * δ := by
        have hle : (∫⁻ w, ENNReal.ofReal (ρ ε w) * ∫⁻ z, ‖u' (z - w) - u' z‖ₑ) ≤
            ∫⁻ w, ENNReal.ofReal (ρ ε w) * δ := by
          refine lintegral_mono fun w => ?_
          by_cases hρw : ρ ε w = 0
          · simp [hρw]
          · have hw_ball : w ∈ Metric.ball (0 : SpaceTime d) r :=
              hsupp_ε (Function.mem_support.mpr hρw)
            have hw_r₁ : w ∈ Metric.ball (0 : SpaceTime d) r₁ := by
              rw [Metric.mem_ball] at hw_ball ⊢
              exact lt_of_lt_of_le hw_ball (min_le_right _ _)
            have := hr₁ w hw_r₁
            gcongr
        gcongr
    _ = 2 * ((∫⁻ w, ENNReal.ofReal (ρ ε w)) * δ) := by
        have hm : Measurable (fun w => ENNReal.ofReal (ρ ε w)) :=
          ENNReal.measurable_ofReal.comp hρ_cont.measurable
        rw [lintegral_mul_const _ hm]
    _ = 2 * (ε₀ / 2) := by rw [hρ_lint, one_mul]
    _ = ε₀ := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
