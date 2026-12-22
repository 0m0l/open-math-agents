import OMAStatements.S_mo_498295

theorem OMA.solution : type_of% @OMA.S_mo_498295.main := by
  intro G good
  let walk (v : Fin 5) (h : G.Adj 0 v) : G.Walk 1 2 :=
    .cons (by decide : G.Adj 1 0) (.cons h (.cons h.symm (.cons (by decide) .nil)))
  refine ⟨SimpleGraph.isAcyclic_starGraph _, walk 3 (by decide), walk 4 (by decide),
    rfl, rfl, ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro h
    cases h
  -- Four distinct vertices cannot fit into the support of a two-edge path.
  all_goals
    rintro ⟨a, b, p, _, hp, sub⟩
    have h := Finset.card_le_card sub
    change 4 ≤ _ at h
    have bound := List.toFinset_card_le p.support
    rw [p.length_support, hp] at bound
    omega
