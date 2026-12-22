import OMAStatements.S_mo_508381
import Mathlib

/-- An Eulerian walk forces 0 or 2 odd-degree vertices; in a cubic graph every vertex is odd, so there are exactly 2 vertices, contradicting degree 3 < card. -/
theorem OMA.solution : type_of% @OMA.S_mo_508381.main := by
  intro V _ _ _ G _ hreg u v p hp
  have h := hp.card_odd_degree
  have hf : Fintype.card { v | Odd (G.degree v) } = Fintype.card V := by
    apply Fintype.card_of_subtype Finset.univ
    intro x
    simp only [Finset.mem_univ, Set.mem_setOf_eq, true_iff]
    rw [hreg x]
    decide
  rw [hf] at h
  have h3 := G.degree_lt_card_verts u
  rw [hreg u] at h3
  omega
