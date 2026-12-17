import OMAStatements.S_mo_302653

open Set TopologicalSpace

-- The closed points of the affine line form a compact irreducible subspace.
-- A generic point there would also be closed and dense in the affine line.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302653.main) := by
  intro h
  let X := PrimeSpectrum (Polynomial ℚ)
  let S := closedPoints X
  have : QuasiSober S := (h X S (NoetherianSpace.isCompact _)).2
  have hirr : IsIrreducible S := isIrreducible_iff_closure.mp (by
    rw [show closure S = univ from closure_closedPoints]
    exact IrreducibleSpace.isIrreducible_univ X)
  let := Subtype.irreducibleSpace hirr
  obtain ⟨p, hp⟩ := QuasiSober.sober (IrreducibleSpace.isIrreducible_univ S) isClosed_univ
  have ambient := (hp.image continuous_subtype_val).def
  rw [image_univ, Subtype.range_coe, show closure S = univ from closure_closedPoints,
    (mem_closedPoints_iff.mp p.property).closure_eq] at ambient
  let z : X := ⟨⊥, Ideal.isPrime_bot⟩
  have hz : z ∈ ({p.val} : Set X) := ambient.symm ▸ mem_univ z
  have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p.val).mp p.property
  rw [← (show z = p.val from hz)] at hmax
  exact Ring.ne_bot_of_isMaximal_of_not_isField hmax (Polynomial.not_isField ℚ) rfl
