import OMAStatements.S_oeis_a081760

-- Adapted from the earlier solution for this entry in
-- https://github.com/lefttosolve2/open-math-agents/blob/312e0cdaf23e4da10bb16987538d28f706db6b8c/proofs/oeis-a081760.lean
-- This addresses the stated real-valued supremum only. Its defining set
-- is unbounded for the Möbius map, so the real supremum defaults to zero.
open OMA.S_oeis_a081760 Metric Complex

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081760.main) := fun e =>
  (e.symm.trans_le (Real.sInf_nonpos' ⟨_, ⟨fun z => (1 - z)⁻¹,
    (differentiableOn_id.const_sub 1).inv fun z hz h => by
      simp [D, ← sub_eq_zero.1 h] at hz,
    (((hasDerivAt_id' 0).const_sub 1).inv (by simp)).deriv.trans (by simp), rfl⟩,
    (Real.sSup_of_not_bddAbove fun ⟨b, hb⟩ => by
      have := @hb (|b|+1) ⟨by positivity, (|b| + 2 : ℝ), fun w hw => ?_⟩
      · linarith [le_abs_self b]
      rw [mem_ball', dist_eq_norm] at hw
      have := (re_le_norm _).trans_lt hw
      simp at this
      have h : w ≠ 0 := by rintro rfl; norm_num at this
      refine ⟨(w-1)/w, ?_, by field_simp; ring⟩
      simp [D, div_lt_one (norm_pos_iff.2 h)]
      exact Real.sqrt_lt_sqrt (normSq_nonneg _) (by simp [normSq_apply]; linarith)).le⟩)).not_gt
    (by positivity)

