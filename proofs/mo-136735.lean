import OMAStatements.S_mo_136735
import Mathlib

-- Problem: mo-136735
-- Upstream: https://mathoverflow.net/questions/136735
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_136735.main := by
  intro X _ _ α s M V A g ha hb hs hM hV hA hg hsmall hlarge
  have hs0 : 0 < s := by linarith
  let f := fun t : ℝ => ‖t ^ (1 - α) • g t‖ ^ s / t
  have compare (D : Set ℝ) (hd : MeasurableSet D) (hp : ∀ t ∈ D, 0 < t)
      (C b : ℝ) (hc : 0 ≤ C)
      (h : ∀ t > 0, ‖t ^ (1 - α) • g t‖ ≤ C * t ^ b)
      (hi : IntegrableOn (fun t : ℝ => t ^ (b * s - 1)) D volume) :
      IntegrableOn f D volume ∧
      (∫ t in D, f t) ≤ C ^ s * ∫ t in D, t ^ (b * s - 1) := by
    have cont : ContinuousOn f D := by
      exact (((continuousOn_id.rpow_const (p := 1 - α)
        (fun t ht => Or.inl (hp t ht).ne')).smul (hg.mono (fun t ht => hp t ht))).norm.rpow_const
        (fun _ _ => Or.inr hs0.le)).div continuousOn_id (fun t ht => (hp t ht).ne')
    have bound : ∀ᵐ t ∂volume.restrict D, ‖f t‖ ≤ C ^ s * t ^ (b * s - 1) := by
      filter_upwards [ae_restrict_mem hd] with t ht
      have ht0 := hp t ht
      dsimp [f]
      rw [abs_of_nonneg (by positivity), Real.rpow_sub_one ht0.ne',
        Real.rpow_mul ht0.le, ← mul_div_assoc, ← Real.mul_rpow hc (by positivity)]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) (h t ht0) hs0.le) ht0.le
    have hi' : Integrable (fun t : ℝ => C ^ s * t ^ (b * s - 1)) (volume.restrict D) :=
      hi.const_mul _
    have hf := hi'.mono' (cont.aestronglyMeasurable hd) bound
    refine ⟨hf, ?_⟩
    rw [← integral_const_mul]
    exact integral_mono_ae hf hi' (bound.mono fun t ht => (le_abs_self _).trans ht)
  have p : 0 < (1 - α) * s := mul_pos (sub_pos.mpr hb) hs0
  have q : 0 < α * s := mul_pos ha hs0
  have lo : -1 < (1 - α) * s - 1 := by linarith
  have hi : -α * s - 1 < -1 := by linarith
  obtain ⟨i₁, e₁⟩ := compare (Ioc 0 1) measurableSet_Ioc (fun _ ht => ht.1)
    (M * A) (1 - α) (by positivity) (by
      intro t ht
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hsmall t ht) (by positivity))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' lo))
  obtain ⟨i₂, e₂⟩ := compare (Ioi 1) measurableSet_Ioi (fun _ ht => zero_lt_one.trans ht)
    (M * V) (-α) (by positivity) (by
      intro t ht
      rw [norm_smul, Real.norm_of_nonneg (by positivity), sub_eq_add_neg,
        Real.rpow_add ht, Real.rpow_one, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hlarge t ht) (by positivity))
    (integrableOn_Ioi_rpow_of_lt hi zero_lt_one)
  rw [← intervalIntegral.integral_of_le (f := fun t : ℝ => t ^ ((1 - α) * s - 1)) zero_le_one, integral_rpow (Or.inl lo),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow p.ne', sub_zero, ← mul_div_assoc, mul_one] at e₁
  rw [integral_Ioi_rpow_of_lt hi zero_lt_one, Real.one_rpow, sub_add_cancel,
    neg_mul, neg_div_neg_eq, ← mul_div_assoc, mul_one] at e₂
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  refine ⟨i₁.union i₂, ?_⟩
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.mpr fun _ h k => (not_lt_of_ge h.2) k
  exact (setIntegral_union hd measurableSet_Ioi i₁ i₂).le.trans (add_le_add e₁ e₂)
