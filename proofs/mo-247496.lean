import OMAStatements.S_mo_247496

open OMA.S_mo_247496 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247496.main) := fun h => by
  obtain ⟨_, ⟨i, rfl⟩, hs⟩ := h ℚ _ (Set.infinite_range_of_injective
    (f := fun i j => decide (j = i)) fun i j h => by simpa using congrFun h i)
  obtain ⟨_, ⟨j, rfl⟩, hm⟩ := Set.mem_iUnion₂.1 (hs (a := MvPolynomial.X (Sum.inr i)) (Ideal.subset_span ⟨i, by simp⟩))
  obtain ⟨hne, hm⟩ := Set.mem_iUnion.1 hm
  have := (Ideal.span_le (I := RingHom.ker (MvPolynomial.eval fun v => if v = Sum.inr i then (1 : ℚ) else 0))).2 ?_ hm
  · simp at this
  rintro _ ⟨m, rfl⟩
  by_cases m = j <;> aesop
