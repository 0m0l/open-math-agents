import OMAStatements.S_mo_439793

-- Problem: Generating a random matrix with large spark (i.e., each $k$-tuple of columns is linearly independent)
-- Upstream: formal-conjectures statements/mo-439793.lean:0 (declaration OMA.S_mo_439793.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_439793.main := by
  rintro ⟨A, h⟩
  have h' : ∀ i j : Fin 4, i ≠ j → ∀ s t : ZMod 2, s • A.col i + t • A.col j = 0 → s = 0 ∧ t = 0 := by
    intro i j hij s t hst
    exact LinearIndependent.pair_iff.1 (h i j hij) s t hst
  clear h
  revert A
  decide +kernel
