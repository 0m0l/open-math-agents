import OMAStatements.S_mo_331882

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331882.main) := by
  intro h
  let D : OMA.S_mo_331882.ScatteringData ℂ :=
    ⟨0, 0, 0, 0, 0, ∅, Set.univ⟩
  have he : (∅ : Set ℂ) = Set.univ :=
    (h D (by simp [D]) (by simp [D])).1
  exact Set.empty_ne_univ he
