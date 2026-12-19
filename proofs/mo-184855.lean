import OMAStatements.S_mo_184855

open MeasureTheory Metric in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184855.main) := fun h => by
  let A : Set (Fin 1 → ℝ) := ball 0 1 ∩ {0}ᶜ
  have hc : ball (0 : Fin 1 → ℝ) 1 ⊆ closure A := fun x hx =>
    isOpen_ball.inter_closure ⟨hx, by rw [closure_compl_singleton]; trivial⟩
  have hf : frontier A ⊆ sphere 0 1 ∪ {0} := fun x hx => by
    by_contra hn
    simp only [Set.mem_union, mem_sphere_iff_norm, sub_zero, Set.mem_singleton_iff, not_or] at hn
    have := closure_ball_subset_closedBall (closure_mono Set.inter_subset_left hx.1)
    exact hx.2 ((isOpen_ball.inter isOpen_compl_singleton).subset_interior_iff.2 subset_rfl
      ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 this) hn.1), hn.2⟩)
  have := h 1 A (isBounded_ball.subset Set.inter_subset_left)
    (measure_mono_null hf (measure_union_null (Measure.addHaar_sphere _ _ _) (measure_singleton _)))
  have h0 : (0 : Fin 1 → ℝ) ∈ frontier A :=
    ⟨hc (mem_ball_self one_pos), fun h' => (interior_subset h').2 rfl⟩
  rw [this] at h0
  exact h0.2 (interior_maximal hc isOpen_ball (mem_ball_self one_pos))
