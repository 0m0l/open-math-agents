import OMAStatements.S_mo_376888

open MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  refine ⟨abs, ⟨1, ?_⟩, ?_, ?_, 1, by norm_num, ?_⟩
  · intro x y
    simpa [edist_dist, Real.dist_eq] using
      ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub x y)
  · have hnull : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · simp [deriv_abs_neg hn]
    · simp [deriv_abs_pos hp]
  · simpa [Set.preimage, Set.ofPred_eq_eq_singleton] using
      (isCompact_singleton : IsCompact ({0} : Set ℝ))
  · rintro ⟨f, g, hf, hg, _, _, _, hright⟩
    have collision (x : ℝ) (hx : x ∈ abs ⁻¹' ({1} : Set ℝ)) : f 0 = x := by
      simpa [abs_eq_zero.mp (hg hx)] using hright hx
    linarith [collision 1 (by norm_num), collision (-1) (by norm_num)]
