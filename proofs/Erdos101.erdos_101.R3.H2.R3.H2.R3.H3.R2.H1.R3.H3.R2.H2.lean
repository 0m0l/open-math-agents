import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2

/-! A greedy selection separates the lines through each of two fixed points. -/

open EuclideanGeometry Finset
open scoped Classical

-- The line bound follows the `at_most_four` proof in the ancestor reduction
-- Erdos101.erdos_101.R3.H2.R3 by @Masselorc, adapted there from
-- @barislabs note #189753.
private theorem pencil_line_card (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter fun p => p ∈ line[ℝ,a,b]).card ≤ 4 := by
  classical
  by_contra h
  have large : 5 ≤ (T.filter fun p => p ∈ line[ℝ,a,b]).card := by omega
  obtain ⟨U, sub, five⟩ := Finset.exists_subset_card_eq large
  apply cap (U : Set ℝ²) (Finset.coe_subset.mpr (sub.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using five)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (sub hp)).2
  exact ⟨u, hu.symm⟩

/-- Pick a point and remove the points on its two lines before selecting again. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R2.H2 := by
  classical
  intro T Q v w cap
  refine Finset.strongInductionOn Q ?_
  · intro Q ih hQT
    by_cases hQ : Q.Nonempty
    · obtain ⟨p, hp⟩ := hQ
      let V := Q.filter fun q => q ∈ line[ℝ,v,p]
      let W := Q.filter fun q => q ∈ line[ℝ,w,p]
      have delSub : V ∪ W ⊆ Q := union_subset (filter_subset _ _) (filter_subset _ _)
      have hpDel : p ∈ V ∪ W := mem_union_left W
        (mem_filter.mpr ⟨hp, right_mem_affineSpan_pair ℝ v p⟩)
      let Q' := Q \ (V ∪ W)
      have subQ : Q' ⊆ Q := sdiff_subset
      have hpNot : p ∉ Q' := fun h => (mem_sdiff.mp h).2 hpDel
      have strictQ : Q' ⊂ Q := Finset.ssubset_iff_subset_ne.mpr
        ⟨subQ, fun h => hpNot (h.symm ▸ hp)⟩
      obtain ⟨R, hR, distinct, many⟩ := ih Q' strictQ (subQ.trans hQT)
      have fresh (q : ℝ²) (hq : q ∈ R) :
          line[ℝ,v,p] ≠ line[ℝ,v,q] ∧ line[ℝ,w,p] ≠ line[ℝ,w,q] := by
        obtain ⟨hqQ, hqDel⟩ := mem_sdiff.mp (hR hq)
        constructor
        · intro he
          exact hqDel (mem_union_left W (mem_filter.mpr
            ⟨hqQ, he.symm ▸ right_mem_affineSpan_pair ℝ v q⟩))
        · intro he
          exact hqDel (mem_union_right V (mem_filter.mpr
            ⟨hqQ, he.symm ▸ right_mem_affineSpan_pair ℝ w q⟩))
      refine ⟨insert p R, insert_subset hp (hR.trans subQ), ?_, ?_⟩
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with hx | hx
        · subst x
          rcases mem_insert.mp hy with hy | hy
          · exact (hxy hy.symm).elim
          · exact fresh y hy
        · rcases mem_insert.mp hy with hy | hy
          · subst y
            exact ⟨(fresh x hx).1.symm, (fresh x hx).2.symm⟩
          · exact distinct x hx y hy hxy
      · have capQ := NonCollinearFor.subset (Finset.coe_subset.mpr hQT) cap
        have vBound : V.card ≤ 4 := pencil_line_card Q capQ v p
        have wBound : W.card ≤ 4 := pencil_line_card Q capQ w p
        have deleted := card_union_le V W
        have partition : Q'.card + (V ∪ W).card = Q.card := card_sdiff_add_card_eq_card delSub
        rw [card_insert_of_notMem (fun h => hpNot (hR h))]
        omega
    · have h : Q = ∅ := not_nonempty_iff_eq_empty.mp hQ
      subst Q
      exact ⟨∅, subset_rfl, by simp, by simp⟩

