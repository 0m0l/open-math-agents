import OMAStatements.S_mo_57390

open OMA.S_mo_57390

theorem OMA.solution : type_of% @OMA.S_mo_57390.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro h
    haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    haveI : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    have hmax (q : Ideal B) [q.IsMaximal] : Algebra.IsUnramifiedAt A q := by
      let m : Ideal A := q.under A
      haveI : m.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
      haveI : q.LiesOver m := ⟨rfl⟩
      letI := Localization.AtPrime.algebraOfLiesOver m q
      letI : Field (A ⧸ m) := Ideal.Quotient.field m
      haveI : Module.Finite k (A ⧸ m) :=
        finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
      haveI : PerfectField (A ⧸ m) := Algebra.IsAlgebraic.perfectField k
      haveI : PerfectField m.ResidueField := PerfectField.of_ringEquiv
        (RingEquiv.ofBijective _ m.bijective_algebraMap_quotient_residueField)
      apply (Algebra.isUnramifiedAt_iff_map_eq A m q).mpr
      refine ⟨inferInstance, ?_⟩
      let I := m.map (algebraMap A B)
      have hrad : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).mpr (h m inferInstance)
      have hmin : q ∈ I.minimalPrimes := by
        refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.mpr le_rfl⟩, ?_⟩
        intro Q hQ hle
        letI : Q.IsPrime := hQ.1
        have hcomap : m = Q.comap (algebraMap A B) :=
          (inferInstance : m.IsMaximal).eq_of_le (Ideal.comap_isPrime (algebraMap A B) Q).ne_top
            (Ideal.map_le_iff_le_comap.mp hQ.2)
        have hQmax : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q
          (hcomap ▸ (inferInstance : m.IsMaximal))
        exact (hQmax.eq_of_le (inferInstance : q.IsMaximal).ne_top hle).ge
      have hloc := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
        (A := Localization.AtPrime q) q I hmin
      rw [← IsLocalization.map_radical q.primeCompl, hrad.radical,
        Localization.AtPrime.map_eq_maximalIdeal] at hloc
      rw [IsScalarTower.algebraMap_eq A B (Localization.AtPrime q), ← Ideal.map_map]
      exact hloc
    haveI : Algebra.FormallyUnramified A B := by
      apply Algebra.formallyUnramified_iff_forall.mpr
      intro p
      obtain ⟨q, hq, hpq⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
      letI : q.IsMaximal := hq
      let Q : PrimeSpectrum B := ⟨q, inferInstance⟩
      exact (PrimeSpectrum.le_iff_specializes p Q).mp hpq |>.mem_open
        Algebra.isOpen_unramifiedLocus (hmax q)
    exact Algebra.Etale.of_formallyUnramified_of_flat
  · intro h m hm
    letI : m.IsMaximal := hm
    exact (Ideal.isRadical_iff_quotient_reduced _).mp
      (Algebra.FormallyUnramified.isRadical_map_isMaximal A B m)
