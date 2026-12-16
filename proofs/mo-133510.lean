import OMAStatements.S_mo_133510

-- Stratification structure, https://mathoverflow.net/questions/133510
-- Statement and first proof by @AndrewG179 (lefttosolve2/open-math-agents#171340).
-- Shortened proof by @science-prince, retaining the reflection and line argument.
-- SPDX-License-Identifier: Apache-2.0

open Topology Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_133510.main := by
  refine ⟨(· • ·), (‖·‖₊), one_smul _, mul_smul, ?_, ?_, ?_, ?_⟩
  · intro g
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp <;> fun_prop
  · exact IsQuotientMap.of_inverse (f := fun x : ℝ≥0 => (x : ℝ))
      continuous_subtype_val continuous_nnnorm (fun x => Real.nnnorm_of_nonneg x.property)
  · intro x y
    constructor
    · intro h
      have hxy : |x| = |y| := congrArg NNReal.toReal h
      rcases abs_eq_abs.mp hxy with rfl | rfl
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, by simp⟩
    · rintro ⟨g, rfl⟩
      exact (nnnorm_units_zsmul g x).symm
  · rintro n ⟨C⟩
    let e := chartAt (Fin n → ℝ) (0 : ℝ≥0)
    have hs : (0 : ℝ≥0) ∈ e.source := mem_chart_source _ _
    -- A positive point in the source gives a direction even without assuming n > 0.
    obtain ⟨a, ha, h⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
      (nhdsWithin_le_nhds (e.open_source.mem_nhds hs))
    have hv : e a - e 0 ≠ 0 := sub_ne_zero.mpr fun H =>
      ha.ne' (e.injOn (h (right_mem_Icc.mpr ha.le)) hs H)
    let f := fun t : ℝ => e 0 + t • (e a - e 0)
    have hf : Continuous f := by unfold f; fun_prop
    have hi : Function.Injective f := fun _ _ H => smul_left_injective ℝ hv (add_left_cancel H)
    have ht : f ⁻¹' e.target ∈ 𝓝 (0 : ℝ) := (e.open_target.preimage hf).mem_nhds
      (by simpa [f] using e.map_source hs)
    obtain ⟨l, r, h0, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds ht
    obtain ⟨hl, hr⟩ := Icc_mem_nhds_iff.mp hn
    -- The inverse chart on this segment would have a strict interior minimum.
    have hc := e.continuousOn_symm.comp hf.continuousOn hsub
    have hj := e.symm.injOn.comp hi.injOn hsub
    have hmin (t : ℝ) : (e.symm ∘ f) 0 ≤ (e.symm ∘ f) t := by
      simp [f, e.left_inv hs]
    have hle := hl.le.trans hr.le
    rcases hc.strictMonoOn_of_injOn_Icc' hle hj with hm | hm
    · exact (hmin l).not_gt (hm (left_mem_Icc.mpr hle) h0 hl)
    · exact (hmin r).not_gt (hm h0 (right_mem_Icc.mpr hle) hr)
