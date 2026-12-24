import OMAStatements.S_mo_45666

-- Problem: mo-45666
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Inversion on the half-plane, as suggested in the upstream statement for
-- https://mathoverflow.net/questions/45666

open OMA.S_mo_45666

theorem OMA.solution : type_of% @OMA.S_mo_45666.main := by
  have h0 : (0 : ℂ) ∈ closure D := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hrε⟩ := exists_between hε
    exact ⟨r, hr, by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hrε⟩
  have hne (z : ℂ) (hz : z ∈ D) : z ≠ 0 := by
    rintro rfl
    exact lt_irrefl (0 : ℝ) hz
  refine ⟨isOpen_lt continuous_const Complex.continuous_re,
    convex_halfSpace_gt Complex.reLm.isLinear 0, h0, Inv.inv,
    differentiableOn_inv.mono (fun z hz => hne z hz), ?_, fun z _ => inv_inv z, ?_⟩
  · intro z hz
    change 0 < z⁻¹.re
    rw [Complex.inv_re]
    exact div_pos hz (Complex.normSq_pos.mpr (hne z hz))
  · rintro ⟨g, hg, he⟩
    -- The product would be continuous and equal to one even at zero.
    have h : Set.EqOn (fun z => z * g z) (fun _ => 1) D := by
      intro z hz
      exact (congrArg (z * ·) (he hz)).trans (mul_inv_cancel₀ (hne z hz))
    have hz := h.of_subset_closure (continuousOn_id.mul hg) continuousOn_const
      subset_closure (Set.Subset.refl _) h0
    simpa using hz
