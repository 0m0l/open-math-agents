import OMAStatements.S_mo_47559

open MeasureTheory Set OMA.S_mo_47559

/-- Multiplication by the reciprocal exponential preserves integrability on `(0,1)`
because it is continuous on `[0,1]`. It leaves the nonintegrable power `t⁻¹`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47559.main) := by
  intro h
  obtain ⟨v, hv⟩ := h (-1) 1 1 1 1 one_pos one_pos one_pos one_pos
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
    simp [mul_assoc, ← Real.exp_add]
  exact (lt_irrefl _) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hp)
