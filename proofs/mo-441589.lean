import OMAStatements.S_mo_441589

open YoungDiagram OMA.S_mo_441589

theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j h
  have ha : armLen μ.transpose (j, i) = legLen μ (i, j) := by
    simp [armLen, legLen, rowLen_transpose]
  have hl : legLen μ.transpose (j, i) = armLen μ (i, j) := by
    simp [armLen, legLen, colLen_transpose]
  refine ⟨ha, hl, by rw [hookLen, hookLen, ha, hl, Nat.add_comm (legLen μ (i, j))],
    Nat.succ_pos _, ?_⟩
  have sub : μ.row i ∪ μ.col j ⊆ μ.cells := by
    intro c hc
    rcases Finset.mem_union.mp hc with hr | hc
    · exact (mem_row_iff.mp hr).1
    · exact (mem_col_iff.mp hc).1
  have inter : μ.row i ∩ μ.col j = {(i, j)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_inter, mem_row_iff, mem_col_iff, Finset.mem_singleton,
      Prod.mk.injEq]
    exact ⟨fun p => ⟨p.1.2, p.2.2⟩, by rintro ⟨rfl, rfl⟩; exact ⟨⟨h, rfl⟩, h, rfl⟩⟩
  have bound := Finset.card_le_card sub
  have count := Finset.card_union_add_card_inter (μ.row i) (μ.col j)
  rw [inter, Finset.card_singleton] at count
  have hr : (μ.row i).card = μ.rowLen i := by simp [row_eq_prod]
  have hc : (μ.col j).card = μ.colLen j := by simp [col_eq_prod]
  have hj := mem_iff_lt_rowLen.mp h
  have hi := mem_iff_lt_colLen.mp h
  simp only [hookLen, armLen, legLen, YoungDiagram.card]
  omega
