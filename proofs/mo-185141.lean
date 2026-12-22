import OMAStatements.S_mo_185141

-- Problem: mo-185141 (statement written in this run, statements/mo-185141.lean)
-- Credit: @julianibarz

open AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_185141.main) := by
  intro h
  let R := PowerSeries ℤ
  let F : Polynomial R :=
    (2 * Polynomial.X - 1) * (3 * Polynomial.X - 1)
  let A := AdjoinRoot F
  let i : CommRingCat.of R ⟶ CommRingCat.of A := CommRingCat.ofHom (AdjoinRoot.of F)
  have : LocallyOfFiniteType (Spec.map i) := by
    apply HasRingHomProperty.Spec_iff.mpr
    exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R A)
  have : QuasiCompact (Spec.map i) := inferInstance
  have localPoints : ∀ (p : ℕ) [Fact p.Prime] (φ : R →+* ℤ_[p]),
      φ PowerSeries.X = (p : ℤ_[p]) →
      ∃ s : Spec (CommRingCat.of ℤ_[p]) ⟶ Spec (CommRingCat.of A),
        s ≫ Spec.map i = Spec.map (CommRingCat.ofHom φ) := by
    intro p hp φ _
    have hunit : IsUnit (2 : ℤ_[p]) ∨ IsUnit (3 : ℤ_[p]) := by
      have hsum : (3 : ℤ_[p]) + (-2) = 1 := by ring
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h3 | h2
      · exact Or.inr h3
      · exact Or.inl ((IsUnit.neg_iff _).mp h2)
    have hroot : ∃ x : ℤ_[p], F.eval₂ φ x = 0 := by
      rcases hunit with ⟨u, hu⟩ | ⟨u, hu⟩
      · refine ⟨↑(u⁻¹), ?_⟩
        simp [F, Polynomial.eval₂_mul, Polynomial.eval₂_sub, ← hu]
      · refine ⟨↑(u⁻¹), ?_⟩
        simp [F, Polynomial.eval₂_mul, Polynomial.eval₂_sub, ← hu]
    obtain ⟨x, hx⟩ := hroot
    refine ⟨Spec.map (CommRingCat.ofHom (AdjoinRoot.lift φ x hx)), ?_⟩
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (AdjoinRoot.lift_comp_of (i := φ) (a := x) (h := hx))
  obtain ⟨s, _⟩ := h (Spec (CommRingCat.of A)) (Spec.map i) localPoints
  let g : A →+* ℤ := PowerSeries.constantCoeff.comp (Spec.preimage s).hom
  have hz : (2 * g (AdjoinRoot.root F) - 1) * (3 * g (AdjoinRoot.root F) - 1) = 0 := by
    have hr := congrArg g (AdjoinRoot.eval₂_root F)
    simpa [F, Polynomial.eval₂_mul, Polynomial.eval₂_sub, map_ofNat] using hr
  rcases mul_eq_zero.mp hz with hz | hz <;> omega
