import OMAStatements.S_mo_163318

/-!
Proof for MathOverflow 163318: an infinite residually finite group has a proper nontrivial
normal subgroup of finite index, hence is not simple.
Credit: @yhay81
-/

theorem OMA.solution : type_of% @OMA.S_mo_163318.main := by
  intro G _ _ hrf hsimple
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨N, hN_norm, hN_fin, hgN⟩ := hrf g hg
  rcases hsimple.eq_bot_or_eq_top_of_normal N hN_norm with rfl | rfl
  · have hfin : Finite G := Finite.of_equiv (G ⧸ (⊥ : Subgroup G))
      (QuotientGroup.quotientBot.toEquiv)
    exact not_finite G
  · exact hgN (Subgroup.mem_top g)
