import OMAStatements.S_mo_78973
import Mathlib
open SimpleGraph Set

theorem OMA.solution : type_of% @OMA.S_mo_78973.main := by
  refine ⟨pathGraph_connected 2, SimpleGraph.Subgraph.singletonSubgraph_connected, ?_⟩
  intro h
  have hbot : (pathGraph 3).induce ({0, 2} : Set (Fin 3)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hu hv
    simp only [comap_adj, bot_adj, iff_false, Function.Embedding.subtype_apply,
      pathGraph_adj]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  rw [hbot] at h
  have := reachable_bot.mp (h ⟨0, by simp⟩ ⟨2, by simp⟩)
  simp at this
