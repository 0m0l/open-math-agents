import OMAStatements.S_mo_103811

open OMA.S_mo_103811 Cardinal Filter

-- Inject the boundary into Set (Set G) via x to the trace on G of the neighbourhood filter of x;
-- injectivity is uniqueness of limits (tendsto_nhds_unique') since that trace is NeBot for x in closure G.
theorem OMA.solution : type_of% @OMA.S_mo_103811.main := by
  intro L M _ _ _ _ _ G D h
  have hb := h.trans <| mk_le_of_injective (f := fun x => ((nhds x.1).comap (·.1 : G → _)).sets) fun x y e => Subtype.ext <| tendsto_nhds_unique' (mem_closure_iff_comap_neBot.1 x.2.1) tendsto_comap (filter_eq e ▸ tendsto_comap)
  simp [mk_set] at hb
  exact ⟨hb.succ_le, fun hs => not_lt.1 (hb.not_gt <| hs.2 <| hs.2 ·)⟩
