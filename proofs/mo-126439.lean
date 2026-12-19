import OMAStatements.S_mo_126439
import Mathlib

/-!
Take the disjoint sum of `G` with the complete graph on `Fin 4`. Degrees are those of `G` on the
left part and `3 ≤ d` on the right part; the complete graph `K_4` gives the two triangles sharing
an edge; and a clique of the `k`-th power of `G` is copied to the left part, walks being mapped
through the embedding `G ↪g G ⊕g K_4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_126439.main := by
  intro V _ G d hd hG
  refine ⟨SimpleGraph.sum G (⊤ : SimpleGraph (Fin 4)), ?_, ?_, ?_⟩
  · rintro (a | i)
    · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
      exact hG a
    · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
        SimpleGraph.neighborSet_top, Set.ncard_compl, Set.ncard_singleton,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  · exact ⟨.inr 0, .inr 1, .inr 2, .inr 3, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · intro k C hC
    refine ⟨C.map Function.Embedding.inl, Finset.card_map _, ?_⟩
    intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    obtain ⟨w, hw⟩ := hC a ha b hb hab
    exact ⟨(w.map SimpleGraph.Embedding.sumInl.toHom).copy rfl rfl,
      (SimpleGraph.Walk.length_copy _ _ _).trans_le ((SimpleGraph.Walk.length_map _ _).trans_le hw)⟩
