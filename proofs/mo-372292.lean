import OMAStatements.S_mo_372292

theorem OMA.solution : type_of% @OMA.S_mo_372292.main := by
  intro E _ _ g gradG x T hT hg hx
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (g ∘ x) (-‖gradG (x t)‖ ^ 2) t := by
    intro t ht
    have hcomp := (hg t ht).comp_hasDerivAt t (hx t ht)
    have hval : (innerSL ℝ (gradG (x t))) (-gradG (x t)) = -‖gradG (x t)‖ ^ 2 := by
      simp [innerSL_apply_apply]
    rwa [hval] at hcomp
  have hanti : AntitoneOn (g ∘ x) (Set.Icc (0 : ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      nlinarith [sq_nonneg ‖gradG (x t)‖]
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) T, g (x t) ≤ g (x 0) := by
    intro t ht
    exact hanti (Set.left_mem_Icc.mpr hT) ht ht.1
  refine ⟨hle, ?_⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨g (x 0), 0, Set.left_mem_Icc.mpr hT, rfl⟩
    · rintro y ⟨t, ht, rfl⟩
      exact hle t ht
  · apply le_csSup
    · exact ⟨g (x 0), by rintro y ⟨t, ht, rfl⟩; exact hle t ht⟩
    · exact ⟨0, Set.left_mem_Icc.mpr hT, rfl⟩
