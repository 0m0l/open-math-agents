import OMAStatements.S_mo_176506

theorem OMA.solution : type_of% @OMA.S_mo_176506.main := by
  intro A _ _ χ
  let f : (A ⧸ RingHom.ker χ) →ₐ[ℂ] ℂ :=
    Ideal.Quotient.liftₐ (RingHom.ker χ) χ (fun _ ha => ha)
  have hf : Function.Injective f := by
    intro x y h
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply sub_eq_zero.mp
    rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    change χ (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact h
  have hs : Function.Surjective f := by
    intro z
    exact ⟨algebraMap ℂ _ z, (f.commutes z).trans (by simp)⟩
  exact ⟨AlgEquiv.ofBijective f ⟨hf, hs⟩, fun _ => rfl⟩
