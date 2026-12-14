import OMAReductions.R_Erdos298_erdos_298_variants_natural_density_R1

theorem OMA.solution : OMA.R_Erdos298_erdos_298_variants_natural_density_R1.H2 := by
  intro A w r hfreq k
  induction k with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, hTA, hT⟩ := ih
    obtain ⟨N, hN, S, hSA, hS⟩ := Filter.frequently_atTop.mp hfreq (T.sup id + 1)
    refine ⟨T ∪ S, by simpa using ⟨hTA, fun x hx => (hSA hx).1⟩, ?_⟩
    rw [Finset.sum_union (Finset.disjoint_left.2 fun x hx hxS =>
      absurd (Finset.le_sup (f := id) hx) (by have := (hSA hxS).2; simp at this ⊢; omega)), hT, hS]
    push_cast
    ring
