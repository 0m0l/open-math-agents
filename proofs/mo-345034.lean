import OMAStatements.S_mo_345034

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := b.index_nonempty
  obtain ⟨i⟩ := this
  let f : ℝ →ₗ[ℚ] ℚ := b.coord i
  have hsurj : Function.Surjective f := by
    have : f (b i) = 1 := by simp [f]
    intro q
    exact ⟨q • b i, by simp [this]⟩
  let g : ℝ →+ ℚ := f.toAddMonoidHom
  have gs : Function.Surjective g := hsurj
  let e := (QuotientAddGroup.quotientKerEquivOfSurjective g gs).toEquiv
  refine ⟨g.ker, ?_, ?_⟩
  · exact e.countable_iff.2 inferInstance
  · exact e.infinite_iff.2 inferInstance
