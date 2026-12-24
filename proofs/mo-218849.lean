import OMAStatements.S_mo_218849
open OMA.S_mo_218849 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_218849.main := by
  intro m n c σ C ε
  have ct (τ : Fin (n + 1)) : Continuous fun p : Sample m n => tailSq τ p.2 := by unfold tailSq; fun_prop
  have dm {τ υ : Fin (n + 1)} (h : τ ≤ υ) : domain (m := m) ε τ ⊆ domain ε υ := fun p (hp : tailSq τ p.2 < ε) => show tailSq υ p.2 < ε from
    (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.1 hj).2⟩) fun _ _ _ => sq_nonneg _).trans_lt hp
  have ts (τ i : Fin (n + 1)) (x : ℂ) : tailSq τ (Pi.single i x) = if τ ≤ i then ‖x‖ ^ 2 else 0 := by
    simp [tailSq, Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have hm : Monotone (cutoffValue c σ C ε) := fun τ υ h => lintegral_mono_set (dm h)
  refine ⟨hm, fun τ => hm (Fin.le_last τ), fun τ υ h hε hf => ?_⟩
  have o τ := (isOpen_lt (ct τ) continuous_const).measurableSet (s := domain (m := m) ε τ)
  rw [cutoffValue, cutoffValue, ← Set.union_sdiff_cancel (dm h.le), lintegral_union ((o υ).diff (o τ)) Set.disjoint_sdiff_right]
  refine ENNReal.lt_add_right hf ((setLIntegral_pos_iff (by unfold gaussianWeight; fun_prop)).2 ?_).ne'
  rw [Function.support_eq_univ (f := gaussianWeight c σ C) fun p => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne', Set.univ_inter]
  refine (((isOpen_lt (ct υ) continuous_const).inter (isOpen_lt continuous_const (ct τ))).measure_pos volume ⟨(0, Pi.single τ ((Real.sqrt ε + 1 : ℝ) : ℂ)), ?_⟩).trans_le (measure_mono fun p (hp : tailSq υ p.2 < ε ∧ ε < tailSq τ p.2) => ⟨hp.1, hp.2.not_gt⟩)
  change tailSq υ _ < ε ∧ ε < tailSq τ _
  rw [ts, ts, if_neg (not_le_of_gt h), if_pos le_rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ⟨hε, by nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]⟩
