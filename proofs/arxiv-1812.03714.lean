import OMAStatements.S_arxiv_1812_03714

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_03714.main) := by
  intro h
  let T := {s : Finset (Fin 2) // s.card = 1}
  have key : ∀ x y : T, x ≤ y → x = y := by
    intro x y hxy
    exact Subtype.ext (Finset.eq_of_subset_of_card_le hxy (by rw [x.2, y.2]))
  have rhs : ∀ f g : T, (∃ j, IsLUB ({f, g} : Set T) j) ∨ upperBounds ({f, g} : Set T) = ∅ := by
    intro f g
    by_cases hfg : f = g
    · left
      subst hfg
      refine ⟨f, ?_⟩
      rw [Set.pair_eq_singleton]
      exact isLUB_singleton
    · right
      rw [Set.eq_empty_iff_forall_notMem]
      intro u hu
      have h1 : f ≤ u := hu (by simp)
      have h2 : g ≤ u := hu (by simp)
      exact hfg ((key _ _ h1).trans (key _ _ h2).symm)
  obtain ⟨m, hm⟩ := (h T).2 rhs ⟨{0}, rfl⟩ ⟨{1}, rfl⟩
  have h1 : m ≤ ⟨{0}, rfl⟩ := hm.1 (by simp)
  have h2 : m ≤ ⟨{1}, rfl⟩ := hm.1 (by simp)
  have e := (key _ _ h1).symm.trans (key _ _ h2)
  have e2 := congrArg Subtype.val e
  simp at e2
