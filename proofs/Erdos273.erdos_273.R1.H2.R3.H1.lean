import OMAReductions.R_Erdos273_erdos_273_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R3.H1 := by
  intro k B D hD w rows cols
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (i : Fin k) (j : Fin B) => 0 < w i j)).mp
  intro s
  let t := Finset.univ.filter (fun j : Fin B => ∃ i ∈ s, 0 < w i j)
  -- All the weight from s lands in t, whose columns each carry at most D.
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc
    s.card * D = ∑ _i ∈ s, D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ s, ∑ j, w i j := Finset.sum_le_sum fun i _ => rows i
    _ = ∑ j, ∑ i ∈ s, w i j := Finset.sum_comm
    _ = ∑ j ∈ t, ∑ i ∈ s, w i j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ t) ?_
      intro j hj hjt
      refine Finset.sum_eq_zero fun i hi => Nat.eq_zero_of_not_pos ?_
      exact fun h => hjt (Finset.mem_filter.mpr ⟨hj, i, hi, h⟩)
    _ ≤ ∑ _j ∈ t, D := by
      refine Finset.sum_le_sum fun j _ => le_trans ?_ (cols j)
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ s)
    _ = t.card * D := by rw [Finset.sum_const, smul_eq_mul]
  refine le_of_eq (congrArg (fun u : Finset (Fin B) => u.card * D) ?_)
  ext j
  simp [t]
