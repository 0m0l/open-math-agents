import OMAStatements.S_mo_306782

open MeasureTheory Real OMA.S_mo_306782

theorem OMA.solution : type_of% @OMA.S_mo_306782.main := by
  intro t ht
  let E := Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) ⟨by positivity⟩)
  obtain ⟨K, hK, h⟩ := ht
  have hid : IsCompactOperator (id : E → E) :=
    ⟨_, (shift t).isometry.isClosedEmbedding.isCompact_preimage hK, h⟩
  have : FiniteDimensional ℂ E := FiniteDimensional.of_isCompactOperator_id hid
  have : Finite ℤ :=
    (@orthonormal_fourier (2 * π) ⟨by positivity⟩).linearIndependent.finite_of_isNoetherian
  exact not_finite ℤ
