import OMAStatements.S_mo_319179

theorem OMA.solution : type_of% @OMA.S_mo_319179.main := by
  intro X R hR A hA
  let f : X × X → X := fun p => Classical.choose (hR p.1 p.2)
  let S : ℕ → Set X := Nat.rec A (fun _ s => s ∪ f '' (s ×ˢ s))
  have hc : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact hA
    | succ n ih => exact ih.union ((ih.prod ih).image f)
  have hm : Monotone S := monotone_nat_of_le_succ (fun _ _ hx => Or.inl hx)
  refine ⟨⋃ n, S n, Set.countable_iUnion hc, Set.subset_iUnion S 0, ?_⟩
  intro x hx y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  refine ⟨f (x, y), Set.mem_iUnion.mpr ⟨max i j + 1, ?_⟩, Classical.choose_spec (hR x y)⟩
  exact Or.inr ⟨(x, y), ⟨hm (le_max_left i j) hi, hm (le_max_right i j) hj⟩, rfl⟩
