import OMAStatements.S_mo_308598

-- Problem: non-zero finitely generated modules have maximal submodules (MathOverflow 308598)
-- Upstream: formal-conjectures statements/mo-308598.lean (declaration OMA.S_mo_308598.main)
-- Credit: @yhay81
-- The submodule lattice of a finitely generated module is coatomic (Zorn's lemma, via the
-- compactness of ⊤), and ⊥ ≠ ⊤ because the module is non-zero.

theorem OMA.solution : type_of% @OMA.S_mo_308598.main := by
  intro R M _ _ _ _ _
  obtain ⟨N, hN, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left
    bot_ne_top
  exact ⟨N, hN⟩
