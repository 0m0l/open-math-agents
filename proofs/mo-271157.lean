import OMAStatements.S_mo_271157

theorem OMA.solution : type_of% @OMA.S_mo_271157.main := by
  intro E _ _ _ F u g hgrad hflow
  have hderiv : ∀ t : ℝ, HasDerivAt (F ∘ u) (-‖g t‖ ^ 2) t := by
    intro t
    have h1 : HasFDerivAt F (InnerProductSpace.toDual ℝ E (g t)) (u t) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hgrad t))
    have h2 : HasDerivAt (F ∘ u) ((InnerProductSpace.toDual ℝ E (g t)) (-g t)) t :=
      h1.comp_hasDerivAt t (hflow t)
    have h3 : (InnerProductSpace.toDual ℝ E (g t)) (-g t) = -‖g t‖ ^ 2 := by
      simp [inner_neg_right, real_inner_self_eq_norm_sq]
    rwa [h3] at h2
  refine ⟨hderiv, ?_⟩
  apply antitone_of_deriv_nonpos
  · exact fun t => (hderiv t).differentiableAt
  · intro t
    rw [(hderiv t).deriv]
    nlinarith [sq_nonneg ‖g t‖]
