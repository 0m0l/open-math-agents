import OMAStatements.S_mo_154600

-- Words 0^omega and 0^k 1 0^omega are ~_k^infty-equivalent, yet the one-state automaton
-- whose only transition is on letter false accepts the first and rejects the second.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154600.main) := fun h => by
  have ⟨k, hk⟩ := h Bool 1
  refine (hk ⊥ (· == k) (by simp [funext_iff]) ⟨by simp; omega, ?_⟩ 1 ⟨⊤, fun _ a => {_x | !a}, ⊤⟩
    (.inl ⟨⟨0, ⟨⟨⟩, fun _ => rfl⟩, (⟨·, le_rfl, ⟨⟩⟩)⟩, fun ⟨_, ⟨_, h⟩, _⟩ => by simp at h⟩)).false
  ext
  constructor <;> exact fun hw N => (hw (N + k + 1)).imp fun p h => ⟨by omega, by simp [← h.2]; omega⟩
