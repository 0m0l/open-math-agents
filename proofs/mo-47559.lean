import OMAStatements.S_mo_47559

open MeasureTheory Set OMA.S_mo_47559

/-- Multiplication by the reciprocal exponential preserves integrability on `(0,1)`
because it is continuous on `[0,1]`. It leaves the nonintegrable power `t⁻¹`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47559.main) := by
  intro h
  obtain ⟨v, hv⟩ := h (-1) 1 1 1 1 zero_lt_one zero_lt_one zero_lt_one zero_lt_one
  obtain ⟨y, hy⟩ := (hv 0).1.exists
  let e (t : ℝ) := -t^2 / 2 + 1 * (1 - y) * t
  have hc : Continuous (fun t => Real.exp (-e t)) := by
    dsimp [e]
    fun_prop
  have hs := hy.1.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0)
  have hi := hs.mul_continuousOn_of_subset
    hc.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hp : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 1) := by
    refine hi.congr_fun (fun t _ => ?_) measurableSet_Ioo
    change (t ^ (-1 : ℝ) * Real.exp (e t)) * Real.exp (-e t) = _
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hp)
