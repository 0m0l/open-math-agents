import OMAStatements.S_mo_61062

section

theorem OMA.solution : type_of% @OMA.S_mo_61062.main := by
  intro K L F _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · -- Trivial action on the underlying topological space PrimeSpectrum L
    intro σ p
    exact Subsingleton.elim _ _
  · -- Free action on F-points L →ₐ[K] F
    intro σ φ h
    ext x
    apply φ.injective
    exact AlgHom.congr_fun h x
  · -- Transitive action on F-points L →ₐ[K] F for finite Galois L / K
    intro φ₁ φ₂
    have hrange : ∀ x : L, φ₂ x ∈ φ₁.range := by
      intro x
      have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      have hsplits : (Polynomial.map (algebraMap K L) (minpoly K x)).Splits := Normal.splits' x
      have hroot : Polynomial.aeval (φ₂ x) (minpoly K x) = 0 := by
        rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      have hcomp : φ₁.toRingHom.comp (algebraMap K L) = algebraMap K F := φ₁.comp_algebraMap
      have hmem : φ₂ x ∈ (Polynomial.map φ₁.toRingHom (Polynomial.map (algebraMap K L) (minpoly K x))).roots := by
        rw [Polynomial.mem_roots]
        · rw [Polynomial.IsRoot, Polynomial.map_map, hcomp]
          simpa [Polynomial.eval_map, Polynomial.aeval_def] using hroot
        · rw [Polynomial.map_map, hcomp]
          exact Polynomial.map_ne_zero (minpoly.ne_zero hint)
      rw [Polynomial.splits_iff_exists_multiset] at hsplits
      obtain ⟨s, hs⟩ := hsplits
      have hmap : Polynomial.map φ₁.toRingHom (Polynomial.map (algebraMap K L) (minpoly K x)) =
          Polynomial.C (φ₁ (Polynomial.leadingCoeff (Polynomial.map (algebraMap K L) (minpoly K x)))) *
            (s.map (fun a => Polynomial.X - Polynomial.C (φ₁ a))).prod := by
        conv_lhs => rw [hs]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
        simp [Function.comp]
      rw [hmap] at hmem
      have hlc : φ₁ (Polynomial.leadingCoeff (Polynomial.map (algebraMap K L) (minpoly K x))) ≠ 0 := by
        intro h0
        have hlc0 : Polynomial.leadingCoeff (Polynomial.map (algebraMap K L) (minpoly K x)) = 0 :=
          φ₁.injective (by simpa using h0)
        rw [Polynomial.leadingCoeff_eq_zero] at hlc0
        exact Polynomial.map_ne_zero (minpoly.ne_zero hint) hlc0
      rw [Polynomial.roots_C_mul _ hlc, Polynomial.roots_multiset_prod] at hmem
      · rw [Multiset.mem_bind] at hmem
        obtain ⟨q, hq, hmemq⟩ := hmem
        rw [Multiset.mem_map] at hq
        obtain ⟨a, _, rfl⟩ := hq
        rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hmemq
        exact ⟨a, hmemq.symm⟩
      · intro h0
        rw [Multiset.mem_map] at h0
        obtain ⟨a, _, ha⟩ := h0
        exact Polynomial.X_sub_C_ne_zero (φ₁ a) ha
    let e₁ : L ≃ₐ[K] φ₁.range := AlgEquiv.ofInjective φ₁ φ₁.injective
    let f : L →ₐ[K] φ₁.range := φ₂.codRestrict φ₁.range hrange
    let g : L →ₐ[K] L := e₁.symm.toAlgHom.comp f
    have hbi : Function.Bijective g :=
      ⟨g.injective, LinearMap.surjective_of_injective (f := g.toLinearMap) g.injective⟩
    refine ⟨AlgEquiv.ofBijective g hbi, ?_⟩
    ext x
    change φ₁ (e₁.symm ⟨φ₂ x, hrange x⟩) = φ₂ x
    have h1 : (e₁ (e₁.symm ⟨φ₂ x, hrange x⟩) : F) = φ₂ x := by
      rw [AlgEquiv.apply_symm_apply]
    exact h1

end
