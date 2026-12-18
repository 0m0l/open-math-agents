import OMAStatements.S_mo_152728

/-!
Forward: a Hilbert space is its own Krein realization (identity coordinates, J = 1, B = inner).
Backward: pull an invariant subspace of e.arrowCongr e T back along e via the order isomorphism
Submodule.orderIsoMapComap, which preserves bot and top.
-/

theorem OMA.solution : type_of% @OMA.S_mo_152728.main :=
  ⟨fun h H _ _ _ hH => h H hH _ ⟨H, _, _, ‹_›, .refl ℂ H, 1, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
   fun h E _ _ hE _ ⟨H, _, _, _, e, _⟩ T =>
    let ⟨M, h0, h1, h2, h3⟩ := h H (fun _ => hE e.symm.toLinearEquiv.finiteDimensional) (e.arrowCongr e T)
    ⟨(Submodule.orderIsoMapComap e.toLinearEquiv).symm M, mt (map_eq_bot_iff _).1 h0, mt (map_eq_top_iff _).1 h1, h2.preimage e.continuous, fun x hx => by simpa using h3 _ hx⟩⟩
