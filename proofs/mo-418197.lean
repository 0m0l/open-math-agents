import OMAStatements.S_mo_418197

-- Particular point topology at 0 via TopologicalSpace.mkOfNhds (fun _ => pure 0): every nonempty open set contains 0,
-- so every list is a simplex (cone construction), while the cover by {0, i} forces arbitrarily many refining sets through 0.
theorem OMA.solution : type_of% @OMA.S_mo_418197.main :=
  ⟨.mkOfNhds fun _ => pure 0, fun I U hu hc A _ n f hf => have ⟨i, _⟩ := hc 0; ⟨fun t => f (i :: t), fun l hl _ => (sub_eq_zero.1 (hf (_ :: l) (by simp [hl]) ⟨0, fun j _ => (hu j).1 _ (hu j).2.some_mem⟩)).symm⟩, fun i => {x | x = 0 ∨ x = i}, fun _ _ _ => .inl rfl, (⟨·, .inr rfl⟩), fun J V hv hc hr n => by
  choose a ha using fun k : Fin n => hc (k.1 + 1)
  exact ⟨0, a, fun k l e => Fin.ext <| by have ⟨i, hi⟩ := hr (a l); cases hi (ha l) <;> cases hi (e ▸ ha k) <;> omega, (hv _ _ <| ha ·)⟩⟩
