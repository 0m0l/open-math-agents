import OMAStatements.S_mo_293982
open OMA.S_mo_293982

-- D is the Mathlib determinant up to defeq, so det_scalar and det_surjective apply directly.
theorem OMA.solution : type_of% @OMA.S_mo_293982.main := fun F _ hf => by
  have hs : ∀ a, D F (scalar F a) = a ^ 2 := Matrix.GeneralLinearGroup.det_scalar
  have hD : Function.Surjective (D F) := Matrix.GeneralLinearGroup.det_surjective
  refine ⟨fun ψ => ?_, fun χ U => ?_, fun χ U r => by simp [hD.forall]⟩
  · obtain ⟨χ, rfl⟩ := hf ψ
    simp [hs, MonoidHom.cancel_right hD]
    exact ⟨fun h => ⟨_, ⟨rfl, h⟩, fun _ h => h.1.symm⟩, fun ⟨_, ⟨rfl, h⟩, _⟩ => h⟩
  · simp [hs]
    exact ⟨fun ⟨h1, h2⟩ x a u hu e => by obtain ⟨g, rfl⟩ := hD u; simp [e, h1, h2 g hu], fun h => ⟨fun a => by simpa using h _ a 1 U.one_mem (mul_one _).symm, fun g hg => h _ 1 _ hg (by simp)⟩⟩
