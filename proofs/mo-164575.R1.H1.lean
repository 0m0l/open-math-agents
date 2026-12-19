import OMAReductions.R_mo_164575_R1

open OMA.S_mo_164575 Matrix

-- Part 1: bound the real parts of the roots via reAddGroupHom and card_roots_eq_natDegree.
-- Part 2: d = ((s+w-1/w)/2, (s-w+1/w)/2) has largest eigenvalue (s+w+1/w)/2, with w large.
theorem vend_root_main : type_of% @OMA.S_mo_164575.main := by
  refine ⟨fun n A d L h => ?_, fun s M => ?_⟩
  · have := Multiset.sum_le_card_nsmul (Multiset.map Complex.reAddGroupHom _) L
      (Multiset.forall_mem_map_iff.2 h)
    rw [← map_multiset_sum, ← trace_eq_sum_roots_charpoly, Multiset.card_map,
      IsAlgClosed.card_roots_eq_natDegree] at this
    simpa using this
  · obtain ⟨w, hw⟩ := exists_gt (max 0 (2*M - s))
    simp at hw
    refine ⟨![(s + w - w⁻¹)/2, (s - w + w⁻¹)/2], (s + w + w⁻¹)/2, by simp; ring,
      by linarith [inv_pos.2 hw.1], ?_, fun t ht => ?_⟩ <;>
      simp [Polynomial.IsRoot, charpoly_fin_two, trace, det_fin_two, base] at * <;>
      nlinarith [mul_inv_cancel₀ hw.1.ne', inv_pos.2 hw.1]

-- Step H1 of the merged reduction reductions/mo-164575.R1.lean: conjunct 1 of 2 of the
-- root statement; the vendored root above proves the whole conjunction.
theorem OMA.solution : OMA.R_mo_164575_R1.H1 := by
  unfold OMA.R_mo_164575_R1.H1
  exact vend_root_main.1
