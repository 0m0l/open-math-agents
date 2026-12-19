import OMAStatements.S_mo_476945

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  classical
  intro X Y _ _ e
  constructor
  · intro h
    have e1 : ∀ (p : Prop) [Decidable p], ((0 : ℝ) ≤ if p then 0 else -1) ↔ p := by
      intro p _
      split_ifs with hp <;> simp [hp]
    have key : ∀ (U : Set X) (x : X), x ∈ U → (U ∈ nhds x ↔ e.symm ⁻¹' U ∈ nhds (e x)) := by
      intro U x hx
      have := h (fun y => if y ∈ U then (0 : ℝ) else -1) x
      simp only [IsLocalMin, IsMinFilter, Function.comp_apply, e.symm_apply_apply, hx, if_true,
        e1] at this
      exact this
    refine ⟨continuous_iff_continuousAt.2 fun x V hV => ?_,
      continuous_iff_continuousAt.2 fun y U hU => ?_⟩
    · show e ⁻¹' V ∈ nhds x
      rw [key (e ⁻¹' V) x (show e x ∈ V from mem_of_mem_nhds hV)]
      simpa [Set.preimage_preimage] using hV
    · show e.symm ⁻¹' U ∈ nhds y
      have := (key U (e.symm y) (mem_of_mem_nhds hU)).1 hU
      simpa using this
  · rintro ⟨h1, h2⟩ f x
    let hh : X ≃ₜ Y := ⟨e, h1, h2⟩
    have hmap : Filter.map e.symm (nhds (e x)) = nhds x := by
      have := hh.symm.map_nhds_eq (e x)
      rwa [show hh.symm (e x) = x from e.symm_apply_apply x] at this
    simp only [IsLocalMin, IsMinFilter]
    rw [← hmap, Filter.eventually_map]
    simp [Function.comp_apply]
