import OMAStatements.S_mo_404759

open MeasureTheory ProbabilityTheory Filter

-- Conditional Chebyshev as in #140569 and the source answer by Algernon.
theorem OMA.solution : type_of% @OMA.S_mo_404759.main := by
  intro Ω E F _ mE _ μ _ X Y f α hX _ _ _ hL2 hC hV
  rw [tendstoInMeasure_iff_measureReal_norm] at hC hV ⊢
  intro ε hε
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le measureReal_nonneg, ?_⟩
  intro δ hδ
  let η := (ε / 2)^2 * (δ / 3)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [(hC _ (half_pos hε)).eventually (gt_mem_nhds (show 0 < δ / 3 by positivity)),
    (hV _ hη).eventually (gt_mem_nhds (show 0 < δ / 3 by positivity))] with n hc hv
  let m := MeasurableSpace.comap (X n) mE
  have hm := (hX n).comap_le
  let Z := fun ω => f (X n ω, Y n ω)
  let C := μ[Z | m]
  let V := condVar m Z μ
  let A := {x | V x < η}
  let B := {x | (ε / 2)^2 ≤ (Z x - C x)^2}
  -- On A the integrated squared error is bounded by η.
  have hA : MeasurableSet[m] A := measurableSet_lt stronglyMeasurable_condExp.measurable measurable_const
  have hW : Integrable (fun x => (Z x - C x)^2) μ :=
    ((hL2 n).sub ((hL2 n).condExp (by norm_num))).integrable_sq
  have small : μ.real (B ∩ A) ≤ δ / 3 := by
    apply le_of_mul_le_mul_left _ (show 0 < (ε / 2)^2 by positivity)
    calc
      _ ≤ (ε / 2)^2 * (μ.restrict A).real B := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_restrict_apply _ _)) (sq_nonneg _)
      _ ≤ ∫ x in A, (Z x - C x)^2 ∂μ := mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun x => sq_nonneg (Z x - C x)) hW.restrict _
      _ = ∫ x in A, V x ∂μ := (setIntegral_condExp hm (f := (Z - C)^2) hW hA).symm
      _ ≤ ∫ _ in A, η ∂μ := setIntegral_mono_on integrable_condExp.integrableOn
        integrableOn_const (hm _ hA) fun _ hx => hx.le
      _ ≤ η := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left hη.le measureReal_le_one
  have cover : {x | ε ≤ ‖Z x - α‖} ⊆ {x | ε / 2 ≤ ‖C x - α‖} ∪
      {x | η ≤ ‖V x - 0‖} ∪ (B ∩ A) := by
    intro x hx
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Real.norm_eq_abs, sub_zero] at hx ⊢
    refine or_iff_not_imp_left.mpr fun h => ?_
    push Not at h
    have hl : ε / 2 ≤ |Z x - C x| := by linarith [h.1, abs_sub_le (Z x) (C x) α]
    exact ⟨by nlinarith [sq_abs (Z x - C x)], (le_abs_self _).trans_lt h.2⟩
  refine (measureReal_mono cover).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
  exact (add_lt_add_of_lt_of_le ((measureReal_union_le _ _).trans_lt (add_lt_add hc hv))
    small).trans_le (by linarith)
