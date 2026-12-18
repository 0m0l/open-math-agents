import OMAStatements.S_mo_182841

open OMA.S_mo_182841
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal ContDiff

namespace OMA.P_mo_182841

lemma kernel_meas : Measurable positiveKernel := by
  unfold positiveKernel
  exact Measurable.ite (measurableSet_singleton _) measurable_const (by fun_prop)

lemma kernel_integral : (∫⁻ t : ℝ, positiveKernel |t|) < (∞ : ℝ≥0∞) := by
  have hlog : IntegrableOn Real.log (Icc (-1 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num) (by simp)).mp
      intervalIntegral.intervalIntegrable_log'
  have heq : (fun t : ℝ => positiveKernel |t|) =ᵐ[volume]
      (Icc (-1 : ℝ) 1).indicator (fun t => ENNReal.ofReal (-Real.log t)) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
    rw [positiveKernel, if_neg (abs_ne_zero.mpr ht), Real.log_abs]
    by_cases h : t ∈ Icc (-1 : ℝ) 1
    · simp [h]
    · rw [indicator_of_notMem h, ENNReal.ofReal_eq_zero]
      have hab : 1 ≤ |t| := by
        by_contra! hn
        exact h ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      rw [← Real.log_abs t]
      exact neg_nonpos.mpr (Real.log_nonneg hab)
  rw [lintegral_congr_ae heq, lintegral_indicator measurableSet_Icc]
  exact (lintegral_ofReal_le_lintegral_enorm (fun t => -Real.log t)).trans_lt hlog.neg.2

lemma segment_pos (E : Set ℂ) (hE : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ E) :
    0 < capacity E := by
  let K := Complex.ofReal '' Icc (0 : ℝ) 1
  let ν := volume.restrict (Icc (0 : ℝ) 1)
  let μ := Measure.map Complex.ofReal ν
  have hmeas : Measurable Complex.ofReal := Complex.continuous_ofReal.measurable
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hμ : μ Kᶜ = 0 := by
    dsimp only [μ, ν]
    rw [Measure.map_apply hmeas hK.isClosed.measurableSet.compl,
      Measure.restrict_apply (hmeas hK.isClosed.measurableSet.compl)]
    have he : Complex.ofReal ⁻¹' Kᶜ ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro t ⟨ht, ht'⟩
      exact ht ⟨t, ht', rfl⟩
    rw [he, measure_empty]
  have hpos : (∫⁻ z : ℂ × ℂ, positiveKernel (dist z.1 z.2) ∂μ.prod μ) < (∞ : ℝ≥0∞) := by
    have hfun : Measurable (fun z : ℂ × ℂ => positiveKernel (dist z.1 z.2)) :=
      kernel_meas.comp (by fun_prop)
    dsimp only [μ]
    rw [Measure.map_prod_map ν ν hmeas hmeas, lintegral_map hfun (hmeas.prodMap hmeas)]
    simp only [Prod.map_fst, Prod.map_snd, Complex.isometry_ofReal.dist_eq, Real.dist_eq]
    have hm : Measurable (fun z : ℝ × ℝ => positiveKernel |z.1 - z.2|) :=
      kernel_meas.comp (show Measurable (fun z : ℝ × ℝ => |z.1 - z.2|) by fun_prop)
    rw [lintegral_prod _ hm.aemeasurable]
    calc
      _ ≤ ∫⁻ x : ℝ, (∫⁻ t : ℝ, positiveKernel |t|) ∂ν := by
        apply lintegral_mono
        intro x
        calc
          _ ≤ ∫⁻ y : ℝ, positiveKernel |x - y| := lintegral_mono' Measure.restrict_le_self le_rfl
          _ = _ := lintegral_sub_left_eq_self (fun t => positiveKernel |t|) x
      _ < (∞ : ℝ≥0∞) := by simpa using kernel_integral
  have henergy : energy μ ≠ ⊤ := by
    unfold energy
    apply ne_of_lt
    apply lt_of_le_of_lt (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _))
    simpa using (lt_top_iff_ne_top.mpr (EReal.coe_ennreal_eq_top_iff.not.mpr hpos.ne) :
      ((∫⁻ z : ℂ × ℂ, positiveKernel (dist z.1 z.2) ∂μ.prod μ : ℝ≥0∞) : EReal) < ⊤)
  have hp : 0 < EReal.exp (-energy μ) := by
    exact bot_lt_iff_ne_bot.mpr (by simpa [EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff] using henergy)
  apply hp.trans_le
  unfold capacity
  exact le_iSup_of_le ⟨K,hK,hE⟩ (le_iSup_of_le ⟨μ,inferInstance,hμ⟩ le_rfl)

lemma interior_axis (S : Set ℂ) (hS : ∀ z ∈ S, z.im = 0) : interior S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let y := x + (r / 2 : ℝ) • Complex.I
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos hr, half_lt_self hr]
  have h := hS y (hb hy)
  have hx' := hS x (interior_subset hx)
  simp [y, Complex.add_im, Complex.smul_im, hx'] at h
  linarith

lemma lip_empty (S : Set ℂ) (ha : ∀ z ∈ S, z.im = 0) (h : lipschitzBoundary S) : S = ∅ := by
  have hi := interior_axis S ha
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hfr : x ∈ frontier S := by
    simp [frontier, hi, subset_closure hx]
  obtain ⟨r,u,g,L,hr,hg,hg0,hs,_⟩ := h x hfr
  let y := x + u.symm ((r / 2 : ℝ) • Complex.I)
  have hy : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [y, norm_smul, Real.norm_eq_abs, abs_of_pos hr, half_lt_self hr]
  have hyu : u (y - x) = (r / 2 : ℝ) • Complex.I := by simp [y]
  have hstrict : g (u (y - x)).re < (u (y - x)).im := by
    simp [hyu, Complex.smul_re, Complex.smul_im, hg0, half_pos hr]
  let U := Metric.ball x r ∩ {z : ℂ | g (u (z - x)).re < (u (z - x)).im}
  have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt (hg.continuous.comp (Complex.continuous_re.comp (u.continuous.comp (continuous_id.sub continuous_const)))) (Complex.continuous_im.comp (u.continuous.comp (continuous_id.sub continuous_const))))
  have hUS : U ⊆ S := fun z hz => hs z hz.1 hz.2
  have : y ∈ interior S := interior_maximal hUS hU ⟨hy,hstrict⟩
  simpa [hi] using this

lemma cap_empty : capacity ∅ = 0 := by
  apply le_antisymm _ zero_le
  unfold capacity
  apply iSup_le
  intro K
  have hK : K.val = ∅ := subset_empty_iff.mp K.property.2
  apply iSup_le
  intro μ
  haveI := μ.property.1
  have h := μ.property.2
  simp [hK, measure_univ] at h

end OMA.P_mo_182841

open OMA.P_mo_182841

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182841.main) := by
  intro H
  let b : ContDiffBump (0 : ℂ) := ⟨2,3,by norm_num,by norm_num⟩
  let f : ℂ → ℝ := fun z => b z * Real.exp (-z.im ^ 2)
  have hf : ContDiff ℝ ∞ f := b.contDiff.mul ((Complex.imCLM.contDiff.pow 2).neg.exp)
  have hfc : HasCompactSupport f := b.hasCompactSupport.mul_right
  obtain ⟨S,hS,ht⟩ := H f hf hfc (fun z => mul_nonneg b.nonneg (Real.exp_pos _).le) 1 zero_lt_one
  have haxis : ∀ z, 1 ≤ f z → z.im = 0 := by
    intro z hz
    have hh : 1 ≤ Real.exp (-z.im ^ 2) := hz.trans (mul_le_of_le_one_left (Real.exp_pos _).le b.le_one)
    have := Real.exp_le_exp.mp (by simpa using hh : Real.exp 0 ≤ Real.exp (-z.im ^ 2))
    nlinarith
  have hzero : (fun n => capacity (S n)) = fun _ => 0 := by
    funext n
    rw [lip_empty (S n) (fun z hz => haxis z ((hS n).1 hz)) (hS n).2, cap_empty]
  have hpositive : 0 < capacity {z | 1 ≤ f z} := by
    apply segment_pos
    rintro z ⟨t,ht,rfl⟩
    have hb : b (t : ℂ) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [b, Complex.norm_real, abs_of_nonneg ht.1]
      linarith [ht.2])
    simp [f, hb]
  rw [hzero] at ht
  exact hpositive.ne' (tendsto_nhds_unique ht tendsto_const_nhds)
