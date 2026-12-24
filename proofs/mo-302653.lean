import OMAStatements.S_mo_302653

open Set TopologicalSpace

-- The closed points of the affine line form a compact irreducible subspace.
-- As in #159189, a generic point there would also be closed and dense in the affine line.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302653.main) := by
  intro h
  let X := PrimeSpectrum (Polynomial ℚ)
  let S := closedPoints X
  have : QuasiSober S := (h X S (NoetherianSpace.isCompact _)).2
  have hd : closure S = univ := closure_closedPoints
  have hirr : IsIrreducible S := isIrreducible_iff_closure.mp (by
    rw [hd]
    exact IrreducibleSpace.isIrreducible_univ X)
  let := Subtype.irreducibleSpace hirr
  have ambient := ((genericPoint_spec S).image continuous_subtype_val).def
  rw [image_univ, Subtype.range_coe, hd,
    (mem_closedPoints_iff.mp (genericPoint S).property).closure_eq] at ambient
  apply Polynomial.not_isField ℚ
  apply PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
  rw [← subsingleton_univ_iff, ← ambient]
  exact subsingleton_singleton
