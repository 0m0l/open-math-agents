import OMAStatements.S_mo_133510

-- Stratification structure, https://mathoverflow.net/questions/133510
-- Statement and first proof: lefttosolve2/open-math-agents#171340; shortened in #283339.
-- Credit: @leendertvang-dot (this shorter proof: affine line through two chart values)
-- SPDX-License-Identifier: Apache-2.0

open Topology Set
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_133510.main := by
  refine ⟨(· • ·), (‖·‖₊), one_smul _, mul_smul, (contDiff_const_smul ·.1),
    .of_inverse NNReal.continuous_coe continuous_nnnorm NNReal.nnnorm_eq,
    fun x y => ⟨fun h => ?_, fun ⟨g, e⟩ => e ▸ (nnnorm_units_zsmul g x).symm⟩, ?_⟩
  · obtain rfl | rfl := abs_eq_abs.1 (NNReal.coe_inj.2 h : |x| = |y|)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  rintro n ⟨C⟩
  let e := C.chartAt 0
  have hs := C.mem_chart_source 0
  -- A positive point of the chart domain gives two distinct chart values, hence a line.
  obtain ⟨a, ha, h⟩ := (e.open_source.eventually_mem hs).exists_gt
  let f := AffineMap.lineMap (k := ℝ) (e 0) (e a)
  have hf : Continuous f := AffineMap.lineMap_continuous
  obtain ⟨l, r, h0, hn, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((e.open_target.preimage hf).mem_nhds (x := 0) (by simpa [f] using e.map_source hs))
  obtain ⟨hl, hr⟩ := Icc_mem_nhds_iff.mp hn
  have hle := hl.le.trans hr.le
  -- The inverse chart on this segment is injective and continuous, so monotone,
  -- yet it takes its least value 0 at the interior point 0.
  rcases (e.continuousOn_symm.comp hf.continuousOn hsub).strictMonoOn_of_injOn_Icc' hle
    (e.symm.injOn.comp (AffineMap.lineMap_injective ℝ fun H => ha.ne (e.injOn hs h H)).injOn hsub)
    with hm | hm
  · simpa [f, e.left_inv hs] using hm ⟨le_rfl, hle⟩ h0 hl
  · simpa [f, e.left_inv hs] using hm h0 ⟨hle, le_rfl⟩ hr
