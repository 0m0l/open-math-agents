import OMAStatements.S_mo_210059

open MeasureTheory Set Filter OMA.S_mo_210059
open scoped ENNReal

-- The normalized step function from #104593 cancels with its unit translate.
namespace OMAFoldAux

noncomputable def step (t : ℝ) : ℝ := if t ≤ 1 then 1 else -1

theorem step_mem : MemLp step 2 (intervalMeasure 2) := by
  apply (memLp_const (1 : ℝ)).mono'
  · exact (measurable_const.piecewise measurableSet_Iic measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      unfold step
      split <;> simp

noncomputable def w : IntervalL2 2 := step_mem.toLp step

theorem w_nonzero : w ≠ 0 := by
  intro h
  have hz : step =ᵐ[intervalMeasure 2] (0 : ℝ → ℝ) :=
    step_mem.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h)
  have : (ae (intervalMeasure 2)).NeBot :=
    ae_restrict_neBot.mpr (by norm_num [Real.volume_Ioc])
  obtain ⟨t, ht⟩ := hz.exists
  change step t = 0 at ht
  unfold step at ht
  split at ht <;> norm_num at ht

noncomputable def v : IntervalL2 2 := ‖w‖⁻¹ • w

theorem v_norm : ‖v‖ = 1 := by
  simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w_nonzero)]

theorem v_ae : ∀ᵐ t ∂intervalMeasure 2, v t = ‖w‖⁻¹ * step t := by
  filter_upwards [Lp.coeFn_smul (‖w‖⁻¹) w, step_mem.coeFn_toLp] with t h₁ h₂
  change w t = step t at h₂
  exact h₁.trans (congrArg (‖w‖⁻¹ * ·) h₂)

theorem basis_countable {ι : Type} (b : HilbertBasis ι ℝ (IntervalL2 2)) :
    Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  apply Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
  · intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : ‖b i - b j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, b.orthonormal.2 hij, b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one]
      norm_num
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (b i - b j)]
  · exact fun _ => Metric.isOpen_ball
  · exact fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩

end OMAFoldAux

open OMAFoldAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_210059.main) := by
  classical
  intro h
  have hv : Orthonormal ℝ (Subtype.val : ({v} : Set (IntervalL2 2)) → IntervalL2 2) := by
    simp [v_norm]
  obtain ⟨s, b, hs, hb⟩ := hv.exists_hilbertBasis_extension
  let i : s := ⟨v, hs (mem_singleton v)⟩
  have hi : b i = v := congrFun hb i
  have := basis_countable b
  obtain ⟨c, hc⟩ := h s b
  apply c.orthonormal.ne_zero i
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  apply (ae_restrict_iff' measurableSet_Ioc).2
  have hv' := ae_imp_of_ae_restrict v_ae
  have shift := (measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)).quasiMeasurePreserving
  filter_upwards [ae_imp_of_ae_restrict (hc i), hv', shift.ae hv'] with t hf ht ht'
  intro hm
  have he := hf hm
  rw [hi, ht ⟨hm.1, by linarith [hm.2]⟩,
    ht' ⟨by linarith [hm.1], by linarith [hm.2]⟩] at he
  simpa [step, hm.2, show ¬ t + 1 ≤ 1 by linarith [hm.1]] using he
