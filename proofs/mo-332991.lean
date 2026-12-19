import OMAStatements.S_mo_332991

-- (1) query with a basis and use InnerProductSpace.ext_inner_left_basis. (2) some k i < d, so
-- W = span of the queries at i is proper; v' swaps v i with its reflection in W, so injectivity
-- is that of a swap composed with v.
theorem OMA.solution : type_of% @OMA.S_mo_332991.main := fun d n => ⟨⟨fun _ => PiLp.basisFun 2 ℝ _, fun _ _ h => funext fun i => InnerProductSpace.ext_inner_left_basis _ (h i)⟩, fun k hk q => by
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt (by simpa using hk : ∑ i, k i < ∑ _ : Fin n, d)
  set W := Submodule.span ℝ (Set.range (q i))
  refine ⟨i, W, fun h => absurd (finrank_le_of_span_eq_top h) (by simpa using hi), W.reflection, fun v hv hinj hvi hne => ⟨fun j => Equiv.swap (v i) (W.reflection (v i)) (v j), fun j => by simp [Equiv.swap_apply_def]; split_ifs <;> simp [hv], (Equiv.injective _).comp hinj, fun h => hvi ((W.reflection_eq_self_iff _).1 (by simpa using congrFun h i)), fun j l => ?_⟩⟩
  rcases eq_or_ne j i with rfl | h
  · simpa [W.reflection_mem_subspace_eq_self (Submodule.subset_span ⟨l, rfl⟩)] using W.reflection.inner_map_map (q j l) (v j)
  · simp [Equiv.swap_apply_of_ne_of_ne (hinj.ne h) (hne j h)]⟩
