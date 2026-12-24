import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R2

-- Step JacobianConjecture.jacobian_conjecture_two_variables.R2.H1: hypothesis H1 of reduction JacobianConjecture.jacobian_conjecture_two_variables.R2
-- Credit: @ywb10150011

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R2.H1 := by
  classical
  intro K _ _ n m F c
  let S : Finset K :=
    insert c (Finset.univ.biUnion fun i : Fin m => (F i).support.image (F i).coeff)
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hFG : L.FG := IntermediateField.fg_adjoin_finset S
  have hc : c ∈ L :=
    IntermediateField.subset_adjoin ℚ (S : Set K)
      (Finset.mem_coe.mpr (Finset.mem_insert_self c _))
  have hcoeff : ∀ (i : Fin m) (d : Fin n →₀ ℕ), (F i).coeff d ∈ L := by
    intro i d
    by_cases hd : d ∈ (F i).support
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hd⟩)))
    · rw [MvPolynomial.notMem_support_iff.mp hd]
      exact L.zero_mem
  let G : Fin m → MvPolynomial (Fin n) L := fun i =>
    ∑ d ∈ (F i).support, MvPolynomial.monomial d ⟨(F i).coeff d, hcoeff i d⟩
  refine ⟨L, hFG, hc, G, fun i => ?_⟩
  simp only [G, map_sum, MvPolynomial.map_monomial]
  exact (F i).as_sum.symm
