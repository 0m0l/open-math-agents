import OMAStatements.S_mo_18945

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  simp only [AlgebraicGeometry.isInitial_iff_isEmpty]
  constructor
  · intro hS A B f g _ _ _ _
    constructor
    · intro hP
      rw [Scheme.isEmpty_pullback_iff] at hP
      by_contra hne
      rw [not_or] at hne
      obtain ⟨hA, hB⟩ := hne
      rw [not_isEmpty_iff] at hA hB
      obtain ⟨a⟩ := hA
      obtain ⟨b⟩ := hB
      have h := hS.isPreirreducible_univ (Set.range f) (Set.range g)
        f.isOpenMap.isOpen_range g.isOpenMap.isOpen_range
        ⟨f a, by simp⟩ ⟨g b, by simp⟩
      obtain ⟨x, -, hx1, hx2⟩ := h
      exact Set.disjoint_left.mp hP hx1 hx2
    · intro h
      rw [Scheme.isEmpty_pullback_iff]
      rcases h with h | h
      · simp [Set.range_eq_empty]
      · simp [Set.range_eq_empty]
  · intro H
    constructor
    intro u v hu hv ⟨x, _, hx⟩ ⟨y, _, hy⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    let U : S.Opens := ⟨u, hu⟩
    let V : S.Opens := ⟨v, hv⟩
    have hd : IsEmpty ↑(pullback U.ι V.ι) := by
      rw [Scheme.isEmpty_pullback_iff]
      rw [Set.disjoint_iff_inter_eq_empty]
      simpa [U, V] using hne
    rcases (H U V U.ι V.ι).mp hd with h | h
    · exact h.false ⟨x, hx⟩
    · exact h.false ⟨y, hy⟩
