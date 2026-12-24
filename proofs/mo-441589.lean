import OMAStatements.S_mo_441589
import Mathlib

-- Problem: mo-441589
-- Upstream: https://mathoverflow.net/questions/441589
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_441589 YoungDiagram

theorem OMA.solution : type_of% @OMA.S_mo_441589.main := by
  intro μ i j h
  have hr := mem_iff_lt_rowLen.mp h
  have hc := mem_iff_lt_colLen.mp h
  have hu : μ.row i ∪ μ.col j ⊆ μ.cells := by
    intro c hx
    apply (mem_cells c).mpr
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (mem_row_iff.mp hx).1
    · exact (mem_col_iff.mp hx).1
  have hi : μ.row i ∩ μ.col j ⊆ {(i, j)} := by
    intro c hx
    obtain ⟨a, b⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_singleton.mpr (Prod.ext (mem_row_iff.mp a).2 (mem_col_iff.mp b).2)
  have bound := Nat.add_le_add (Finset.card_le_card hu) (Finset.card_le_card hi)
  rw [Finset.card_union_add_card_inter, Finset.card_singleton,
    ← rowLen_eq_card, ← colLen_eq_card] at bound
  simp only [hookLen, armLen, legLen, rowLen_transpose, colLen_transpose, YoungDiagram.card]
  exact ⟨trivial, trivial, by omega, by omega, by omega⟩
