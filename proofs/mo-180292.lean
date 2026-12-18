import OMAStatements.S_mo_180292
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_180292
private noncomputable def K (b x t : ℝ) := max (x-t) 0 - max (b-t) 0 - (x-b)*(if t ≤ b then 1 else 0)
private lemma kval (b x t : ℝ) : K b x t = (if b < t ∧ t ≤ x then x-t else if x < t ∧ t ≤ b then t-x else 0) := by
  unfold K
  simp only [max_def]
  split_ifs <;> simp only [mul_one, mul_zero] <;> grind [sub_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_180292.main := by
  intro a ha f ⟨b,hb,u,v,k,_,_,hk,hf⟩
  let μ := volume.restrict (Ioo 0 a)
  have hi : Integrable (fun t => t*k t) μ := by
    letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
    exact hk.integrable (by norm_num)
  let G := fun x : ℝ => ∫ t, K b x t * k t ∂μ
  refine ⟨fun x => u+(x-b)*v+G x, ?_, ?_⟩
  · apply ContinuousOn.add (by fun_prop)
    intro x hx
    apply tendsto_integral_filter_of_dominated_convergence (fun t => (1+a/b)*‖t*k t‖)
    · apply Eventually.of_forall
      intro y
      have hm : Measurable (fun t => K b y t / t) := by
        have hh : Measurable (fun t : ℝ => if t ≤ b then (1:ℝ) else 0) := Measurable.ite measurableSet_Iic measurable_const measurable_const
        unfold K; fun_prop
      apply (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp
      field_simp [ne_of_gt ht.1]
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_mul, norm_mul, kval]
      have hp := hb.1
      have hn := hy.1
      have hm := hy.2
      have : 0 ≤ a/b := by positivity
      rw [show ‖t‖ = t from abs_of_pos ht.1, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      split_ifs with h j
      · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.2])]; have := mul_le_mul_of_nonneg_left (le_of_lt h.1) this; field_simp [ne_of_gt hp] at this ⊢ <;> nlinarith
      · rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [j.1])]; nlinarith [mul_nonneg this ht.1.le]
      · simpa using mul_nonneg (show 0 ≤ 1 + a / b by linarith) ht.1.le
    · exact hi.norm.const_mul _
    · apply Eventually.of_forall
      intro t
      exact ((show Continuous (fun y => K b y t * k t) by unfold K; fun_prop).tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [hf, ae_restrict_mem measurableSet_Ioo] with x h hx
    rw [h]; congr 1
    dsimp [G, μ]
    by_cases hbx : b ≤ x
    · rw [intervalIntegral.integral_of_le hbx, ← Measure.restrict_restrict_of_subset (show Ioc b x ⊆ Ioo 0 a from fun t ht => ⟨lt_trans hb.1 ht.1, ht.2.trans_lt hx.2⟩)]
      rw [← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae; filter_upwards with t; simp [kval, Set.indicator, Set.mem_Ioc]; split_ifs <;> simp_all <;> linarith
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (le_of_not_ge hbx), ← Measure.restrict_restrict_of_subset (show Ioc x b ⊆ Ioo 0 a from fun t ht => ⟨lt_trans hx.1 ht.1, ht.2.trans_lt hb.2⟩)]
      rw [← integral_indicator measurableSet_Ioc, ← integral_neg]
      apply integral_congr_ae; filter_upwards with t; simp [kval, Set.indicator, Set.mem_Ioc]; split_ifs <;> simp_all <;> first | exfalso; grind | ring
