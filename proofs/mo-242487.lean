import OMAStatements.S_mo_242487

-- Problem: mo-242487
-- Statement: statements/mo-242487.lean (declaration OMA.S_mo_242487.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_242487.main := by
  intro R
  let p : ℕ → Prop := fun i => ∃ w, R i w = true
  rcases Classical.em (Set.Finite (setOf p)) with hfin | hinf
  · refine Or.inl ⟨hfin.toFinset.toList, Finset.nodup_toList _, fun i => ?_⟩
    rw [Finset.mem_toList, Set.Finite.mem_toFinset hfin]
    rfl
  · have hinf' : (setOf p).Infinite := hinf
    refine Or.inr ⟨Nat.nth p, (Nat.nth_strictMono hinf').injective, ?_, ?_⟩
    · intro i
      exact (Set.ext_iff.mp (Nat.range_nth_of_infinite hinf') i).symm
    · refine ⟨fun m i _ => decide (Nat.nth p m = i), fun m i => ?_⟩
      constructor
      · intro h
        exact ⟨0, decide_eq_true h⟩
      · rintro ⟨_, h⟩
        exact of_decide_eq_true h
