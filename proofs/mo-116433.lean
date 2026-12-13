import OMAStatements.S_mo_116433

open OMA.S_mo_116433

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116433.main) := by
  classical
  intro h
  let P := MvPolynomial (Fin 3 × Fin 16) ℚ
  let K := FractionRing P
  let j : P →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ P K
  let a : Fin 3 → Fin 16 → K := fun i l => j (MvPolynomial.X (i, l))
  have hi : AlgebraicIndependent ℚ a := by
    apply AlgebraicIndependent.of_comp (Pi.evalAlgHom ℚ (fun _ : Fin 16 => K) 0)
    exact ((MvPolynomial.algebraicIndependent_X _ ℚ).map'
      (f := j) (IsFractionRing.injective P K)).comp (fun i => (i, (0 : Fin 16)))
      (fun _ _ hij => congrArg Prod.fst hij)
  apply h ℚ K (FaithfulSMul.algebraMap_injective ℚ K) a hi
  refine ⟨Finset.univ.image (MvPolynomial.X : Indet → MvPolynomial Indet K), ?_⟩
  intro p _
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, MvPolynomial.adjoin_range_X]
  exact Algebra.mem_top
