import OMAStatements.S_mo_152058

open OMA.S_mo_152058

-- Forward: C = queries missing G; card G ≤ card (queries hitting G) by Finset.card_le_card_of_forall_subsingleton
-- (each edge e of G has a query meeting G exactly in e, else G.erase e is not ruled out). Backward: singletons of G plus C.
theorem OMA.solution : type_of% @OMA.S_mo_152058.main := by
  classical
  refine fun n G k => ⟨fun ⟨Q, hk, hQ, hv⟩ => ⟨Q.filter (¬hit · G), ?_, fun R hR => hQ R (Finset.mem_filter.1 hR).1, fun e => ⟨fun he => ?_, by grind [hit]⟩⟩,
    fun ⟨C, hk, hC, cover⟩ => ⟨G.image ({·}) ∪ C, (Finset.card_union_le _ _).trans ((add_le_add_left Finset.card_image_le _).trans hk),
      Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun e _ => ⟨{e.1.1}, {e.1.2}, by simp [e.2.ne], fun f => by simp [Subtype.ext_iff, Prod.ext_iff]; grind⟩, hC⟩,
      fun H h => by ext e; have := h {e}; simp [hit] at *; grind⟩⟩
  · have := Q.card_filter_add_card_filter_not (hit · G)
    have : G.card ≤ (Q.filter (hit · G)).card :=
      Finset.card_le_card_of_forall_subsingleton (fun e R => ∀ x ∈ R, x ∈ G ↔ x = e) (fun e he => by
        by_contra! H
        exact Finset.erase_eq_self.1 (hv (G.erase e) fun R hR => by simp [hit] at *; grind) he)
        fun R hR e1 h1 e2 h2 => by grind [hit]
    omega
  · by_contra! H
    exact he (Finset.insert_eq_self.1 (hv _ fun R hR => by grind [hit]))
