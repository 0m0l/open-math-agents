import Mathlib

namespace OMA.S_mo_321517

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable instance (k : Type u) [Field k] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) :=
  MvPolynomial.gradedAlgebra

noncomputable abbrev ProjectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveBase (k : Type u) [Field k] (n : ℕ) :
    ProjectiveSpace k n ⟶ Spec (.of k) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (MvPolynomial.C.codRestrict
        (SetLike.GradeZero.subsemiring (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
        (MvPolynomial.isHomogeneous_C (Fin (n + 1)))))

def BirationalMorphism {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (V : X.Opens), Dense (V : Set X) ∧
    IsIso (morphismRestrict f V) ∧
    Dense ((f ⁻¹ᵁ V : Y.Opens) : Set Y)

/-- The open complement of a coordinate hyperplane. -/
noncomputable def coordinateChart {k : Type u} [Field k] {n : ℕ}
    (j : Fin (n + 1)) : (ProjectiveSpace k n).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X j)

/-- The reduced induced scheme structure on a coordinate hyperplane. -/
noncomputable def coordinateHyperplane {k : Type u} [Field k] {n : ℕ}
    (j : Fin (n + 1)) : (ProjectiveSpace k n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨(coordinateChart (k := k) j : Set (ProjectiveSpace k n))ᶜ,
      (coordinateChart (k := k) j).isOpen.isClosed_compl⟩

/-- The degree of the pullback of the hyperplane bundle to an integral proper curve. -/
def HasHyperplaneDegree {k : Type u} [Field k] {n : ℕ} {C : Scheme.{u}}
    (s : C ⟶ Spec (.of k)) (f : C ⟶ ProjectiveSpace k n) (d : ℕ) : Prop :=
  ∃ j : Fin (n + 1), (∃ x : C, f x ∈ coordinateChart (k := k) j) ∧
    let Z := pullback f (coordinateHyperplane (k := k) j).subschemeι
    let z : Z ⟶ Spec (.of k) := pullback.fst f _ ≫ s
    letI : Algebra k Γ(Z, ⊤) :=
      (z.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
    FiniteDimensional k Γ(Z, ⊤) ∧ Module.finrank k Γ(Z, ⊤) = d

/--
Soby, https://mathoverflow.net/questions/321517.

A birational self-map of a projective surface is an automorphism if its induced
Picard–Manin isometry fixes the normalized ample class. The opening reference
to Cantat and Lamy, Lemma 5.12, supplies the conventions from their §4.1.
The surface is smooth and integral over an algebraically closed field. The
question places the unnormalized ample class in N¹(X), which §4.1 defines
as the group of Cartier divisors modulo numerical equivalence.
https://www.math.univ-toulouse.fr/~slamy/stock/cantat_lamy_2013.pdf

An ample Cartier divisor has a very ample positive multiple, which gives the
projective embedding used here, as suggested in the first comment by abx.
Passing to this multiple and normalizing the class both rescale by nonzero
constants, so both preserve the fixed-class condition. The first and second
projections of the integral closed graph represent the source and target of
the birational self-map. Fixing the class in Picard–Manin space amounts to
numerical equality of the two pullbacks on a common smooth model. The
projection formula identifies that equality with equality of the two degrees
on every integral curve of the graph. Each degree is the length of the
scheme-theoretic section by a coordinate hyperplane that avoids the generic
image of the curve.

Not stated here: Soby's follow-up in the comments about the axis in
Proposition 5.13. It is a separate question.

Controls by hand on the plane with its line class. The identity gives equal
degrees since its two graph projections coincide. For quadratic Cremona, an
exceptional curve over a coordinate point maps to a point under the first
projection and to a line under the second, giving degrees zero and one.
-/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (s : X ⟶ Spec (.of k)) [Smooth s] (hdim : topologicalKrullDim X = 2)
    {n : ℕ} (i : X ⟶ ProjectiveSpace k n) [IsClosedImmersion i]
    (hi : i ≫ projectiveBase k n = s)
    {Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y]
    (p q : Y ⟶ X) (hbase : p ≫ s = q ≫ s)
    (hp : BirationalMorphism p) (hq : BirationalMorphism q)
    (hgraph : IsClosedImmersion (pullback.lift p q hbase))
    (hfix : ∀ (C : Scheme.{u}) [AlgebraicGeometry.IsIntegral C] (c : C ⟶ Y),
      IsClosedImmersion c → topologicalKrullDim C = 1 →
      ∃ d, HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ p ≫ i) d ∧
        HasHyperplaneDegree (c ≫ p ≫ s) (c ≫ q ≫ i) d),
    ∃ e : X ≅ X, e.hom ≫ s = s ∧ p ≫ e.hom = q := by
  sorry

end OMA.S_mo_321517
