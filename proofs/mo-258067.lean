import OMAStatements.S_mo_258067

-- Problem: Algorithm for Finding the Center of an Optimal Stereographic Projection (MathOverflow 258067)
-- Constructs the homeomorphism from the punctured unit sphere onto (ℝ ∙ v)ᗮ via stereographic.

theorem OMA.solution : type_of% @OMA.S_mo_258067.main := by
  intro E _ _ v hv
  let f := stereographic hv
  have hv_mem : v ∈ Metric.sphere (0 : E) 1 := by simp [hv]
  have hmem_source : ∀ x : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v}, x.1 ∈ f.source := by
    intro x hx
    exact x.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp hx))
  have hinv_ne : ∀ w : (Submodule.span ℝ {v})ᗮ, (f.symm w).1 ≠ v := by
    intro w h
    have hmem : f.symm w ∈ f.source := f.map_target (by simp [f])
    rw [stereographic_source] at hmem
    apply hmem
    exact Set.mem_singleton_iff.mpr (Subtype.ext h)
  let e : {x : Metric.sphere (0 : E) 1 // x.1 ≠ v} ≃ₜ (Submodule.span ℝ {v})ᗮ :=
    { toFun := fun x => f x.1
      invFun := fun w => ⟨f.symm w, hinv_ne w⟩
      left_inv := fun x => Subtype.ext (f.left_inv (hmem_source x))
      right_inv := fun w => f.right_inv (by simp [f])
      continuous_toFun := by
        have hc : ContinuousOn f f.source := f.continuousOn_toFun
        exact hc.comp_continuous continuous_subtype_val hmem_source
      continuous_invFun := by
        have hc : ContinuousOn f.symm Set.univ := by
          simpa [f] using f.continuousOn_invFun
        exact (continuousOn_univ.mp hc).subtype_mk hinv_ne }
  refine ⟨e, fun _ => rfl, ?_⟩
  intro x hx
  change stereographic hv x.1 = 0
  have hx' : x.1 = -⟨v, hv_mem⟩ := Subtype.ext hx
  rw [hx']
  simpa using stereographic_apply_neg ⟨v, hv_mem⟩
