import OMAStatements.S_mo_235933

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235933.main) := by
  rintro ⟨I, hI, ⟨e⟩⟩
  obtain ⟨i⟩ : Nonempty I := inferInstance
  let R := MvPolynomial I (AlgebraicClosure ℚ)
  letI : IsAlgClosed (FractionRing R) := IsAlgClosed.of_ringEquiv ℂ (FractionRing R) e
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap R (FractionRing R) (MvPolynomial.X i)) (n := 2) (by decide)
  have hi : IsIntegral R y := IsIntegral.of_pow (by decide : 0 < 2) (hy.symm ▸ isIntegral_algebraMap)
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← hp, ← map_pow, pow_two] at hy
  have he : p * p = MvPolynomial.X i := IsFractionRing.injective R _ hy
  have hn : p ≠ 0 := by
    rintro rfl
    exact MvPolynomial.X_ne_zero i (by simpa using he.symm)
  have h := congrArg MvPolynomial.totalDegree he
  rw [MvPolynomial.totalDegree_mul_of_isDomain hn hn, MvPolynomial.totalDegree_X] at h
  omega
