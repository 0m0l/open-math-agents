import OMAStatements.S_mo_368100

-- Credit: @bigdegenenergy

namespace OMA.R_mo_368100_R1

open AlgebraicGeometry CategoryTheory

/-- Every affine scheme locally of finite type over `𝔽_p` embeds in a finite-dimensional
    affine space over `ℤ/p²ℤ`. Neither smoothness nor properness is needed. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of (ZMod p))),
      IsAffine X → LocallyOfFiniteType f →
        ∃ (n : ℕ) (i : X ⟶ Spec (.of (MvPolynomial (Fin n) (ZMod (p ^ 2))))),
          IsClosedImmersion i

/-- The remaining case is the existence of a flat finite-type ambient scheme for
    a smooth proper scheme that is not affine. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime →
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of (ZMod p))),
      Smooth f → IsProper f → ¬ IsAffine X →
        ∃ (Y : Scheme.{0}) (g : Y ⟶ Spec (.of (ZMod (p ^ 2)))) (i : X ⟶ Y),
          Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsClosedImmersion i

/-- Present the affine coordinate ring as a quotient of a polynomial ring, and precompose
    with the coefficient reduction from `ℤ/p²ℤ` to `𝔽_p`. -/
theorem affine_case : H1 := by
  intro p _hp X f hX hf
  let _ : IsAffine X := hX
  have hfTop : f.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType) (f := f)).mp hf
  let e := (Scheme.ΓSpecIso (CommRingCat.of (ZMod p))).symm
  let a : ZMod p →+* Γ(X, ⊤) := f.appTop.hom.comp e.hom.hom
  have he : Function.Surjective e.hom.hom := e.commRingCatIsoToRingEquiv.surjective
  have ha : a.FiniteType := hfTop.comp (RingHom.FiniteType.of_surjective e.hom.hom he)
  let _ : Algebra (ZMod p) Γ(X, ⊤) := a.toAlgebra
  have hA : Algebra.FiniteType (ZMod p) Γ(X, ⊤) :=
    RingHom.finiteType_algebraMap.mp ha
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hA
  have hdvd : p ∣ p ^ 2 := ⟨p, pow_two p⟩
  let r : MvPolynomial (Fin n) (ZMod (p ^ 2)) →+* MvPolynomial (Fin n) (ZMod p) :=
    MvPolynomial.map (ZMod.castHom hdvd (ZMod p))
  have hr : Function.Surjective r :=
    MvPolynomial.map_surjective (ZMod.castHom hdvd (ZMod p)) (ZMod.castHom_surjective hdvd)
  let b := CommRingCat.ofHom (q.toRingHom.comp r)
  let _ : IsClosedImmersion (Spec.map b) := IsClosedImmersion.spec_of_surjective b (hq.comp hr)
  exact ⟨n, X.isoSpec.hom ≫ Spec.map b, inferInstance⟩

/-- Affine space has a free coordinate algebra on its monomials, of finite type on its
    variables. Its structure map is also quasi-compact, because it is affine. -/
private theorem affine_space_properties (p n : ℕ) :
    let g := Spec.map (CommRingCat.ofHom (algebraMap (ZMod (p ^ 2))
      (MvPolynomial (Fin n) (ZMod (p ^ 2)))))
    Flat g ∧ LocallyOfFiniteType g ∧ QuasiCompact g := by
  dsimp only
  refine ⟨Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance), ?_, inferInstance⟩
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- The affine hypothesis supplies a specific ambient scheme; the non-affine hypothesis
    supplies the ambient scheme in the complementary case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_368100.main := by
  intro h₁ h₂ p hp X f hs hproper
  by_cases hX : IsAffine X
  · let _ : IsProper f := hproper
    obtain ⟨n, i, hi⟩ := h₁ p hp X f hX (inferInstance : LocallyOfFiniteType f)
    obtain ⟨hflat, hft, hqc⟩ := affine_space_properties p n
    exact ⟨_, _, i, hflat, hft, hqc, hi⟩
  · exact h₂ p hp X f hs hproper hX

end OMA.R_mo_368100_R1
