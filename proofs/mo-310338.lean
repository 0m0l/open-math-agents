import OMAStatements.S_mo_310338
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_310338

theorem OMA.solution : type_of% @OMA.S_mo_310338.main := by
  intro V _ _ G _
  have row (v : V) :
      (Finset.univ.filter (fun w => G.Adj v w)).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]
    apply congrArg Finset.card
    ext w
    simp
  have total : (directedEdges G).card = ∑ v : V, G.degree v := by
    unfold directedEdges
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    rw [← row v, Finset.card_filter]
  refine ⟨?_, ?_, ?_, total, total.trans G.sum_degrees_eq_twice_card_edges⟩
  · intro u v
    simpa [directedEdges] using (show G.Adj u v ↔ G.Adj v u from
      ⟨fun h => h.symm, fun h => h.symm⟩)
  · intro v
    simp [directedEdges]
  · intro v
    constructor
    · simpa [directedEdges] using row v
    · rw [← G.card_neighborFinset_eq_degree v]
      apply congrArg Finset.card
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, directedEdges,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
