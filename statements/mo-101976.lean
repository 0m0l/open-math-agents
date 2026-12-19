import Mathlib

/-!
# The Lefschetz hyperplane section theorem for class groups
-/

namespace OMA.S_mo_101976

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry

abbrev projectiveGrading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

noncomputable instance (n : ℕ) : GradedRing (projectiveGrading n) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveStructureMap (n : ℕ) :
    Proj (projectiveGrading n) ⟶ Spec (CommRingCat.of ℂ) :=
  Proj.toSpecZero (projectiveGrading n) ≫
    Spec.map (CommRingCat.ofHom
      ((GradedRing.projZeroRingHom' (projectiveGrading n)).comp MvPolynomial.C))

noncomputable def coordinateHyperplane (n : ℕ) :
    (Proj (projectiveGrading n)).IdealSheafData :=
  let U := Proj.basicOpen (projectiveGrading n) (MvPolynomial.X 0)
  Scheme.IdealSheafData.vanishingIdeal ⟨(U : Set (Proj (projectiveGrading n)))ᶜ,
    U.isOpen.isClosed_compl⟩

def IsAmpleEffectiveCartier {X D : Scheme} (s : X ⟶ Spec (CommRingCat.of ℂ))
    (i : D ⟶ X) : Prop :=
  IsClosedImmersion i ∧
    (∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ nonZeroDivisors Γ(X, U) ∧ i.ker.ideal U = Ideal.span {a}) ∧
    ∃ (m n : ℕ) (j : X ⟶ Proj (projectiveGrading n)),
      0 < m ∧ IsClosedImmersion j ∧ j ≫ projectiveStructureMap n = s ∧
        (coordinateHyperplane n).comap j = i.ker ^ m

def IsNormalScheme (X : Scheme) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

abbrev PrimeDivisor (X : Scheme) := {x : X // coheight x = 1}

abbrev RationalWeilDivisor (X : Scheme) := PrimeDivisor X →₀ ℚ

noncomputable def PrincipalRationalDivisors (X : Scheme) [IsNoetherian X] :
    Submodule ℚ (RationalWeilDivisor X) := by
  classical
  exact Submodule.span ℚ {A | ∃ (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (_ : IsIntegral (X.irreducibleComponent Z hZ))
    (_ : IsLocallyNoetherian (X.irreducibleComponent Z hZ))
    (f : (X.irreducibleComponent Z hZ).functionField), f ≠ 0 ∧
      ∀ x : PrimeDivisor X,
        A x = if hx : x.1 ∈ Z then
          ((X.irreducibleComponent Z hZ).ord f ⟨x.1, hx⟩ : ℚ)
        else 0}

abbrev RationalClassGroup (X : Scheme) [IsNoetherian X] :=
  RationalWeilDivisor X ⧸ PrincipalRationalDivisors X

noncomputable def stalkIdeal {D : Scheme} (I : D.IdealSheafData) (y : D) :
    Ideal (D.presheaf.stalk y) :=
  ⨆ (U : D.affineOpens) (h : y ∈ U.1),
    (I.ideal U).map (D.presheaf.germ U.1 y h).hom

noncomputable def intersectionMultiplicity {X D : Scheme} (i : D ⟶ X)
    (x : PrimeDivisor X) (y : PrimeDivisor D) : ℚ :=
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨closure {x.1}, isClosed_closure⟩
  let J := stalkIdeal (I.comap i) y.1
  ((Module.length (D.presheaf.stalk y.1) ((D.presheaf.stalk y.1) ⧸ J)).toNat : ℚ)

def RestrictsTo {X D : Scheme} (i : D ⟶ X)
    (A : RationalWeilDivisor X) (B : RationalWeilDivisor D) : Prop :=
  (∀ x : PrimeDivisor X, A x ≠ 0 → x.1 ∉ i.ker.support) ∧
    ∀ y : PrimeDivisor D, B y = A.sum (fun x a ↦ a * intersectionMultiplicity i x y)

def ClassRestrictsTo {X D : Scheme} [IsNoetherian X] [IsNoetherian D] (i : D ⟶ X)
    (a : RationalClassGroup X) (b : RationalClassGroup D) : Prop :=
  ∃ (A : RationalWeilDivisor X) (B : RationalWeilDivisor D),
    RestrictsTo i A B ∧
      (PrincipalRationalDivisors X).mkQ A = a ∧
      (PrincipalRationalDivisors D).mkQ B = b

/--
Tarosano asks whether restriction on Weil divisor class groups, after tensoring
with ℚ, is injective for a reduced normal ample Cartier divisor in a normal
complex projective variety of dimension at least three.
https://mathoverflow.net/questions/101976

The first sentence of the question gives the scheme hypotheses. A variety is an
integral scheme, and the complex structure is its morphism to Spec ℂ. The
Noetherian instances express consequences of projectivity over ℂ and of the
closed immersion. Normality means that all local rings are integrally closed
domains. Since the question specifies D as a subscheme of X, Cartier divisor
means effective Cartier divisor. Ampleness is expressed by a positive multiple
being the scheme-theoretic pullback of a coordinate hyperplane under a projective
embedding over ℂ. This embedding also supplies the projectivity of X.
The dimension in the question is Krull dimension.

The sentence introducing r and r_ℚ refers to Weil divisor classes. These use
codimension-one points and principal divisors of rational functions on the
irreducible components. Taking ℚ coefficients and then quotienting by the
ℚ-span of principal divisors gives the class group tensored with ℚ.
The graph of r_ℚ is expressed using representatives with no component in
common with D. Every class admits such a representative by weak approximation
at the generic points of D. The restriction coefficients are the lengths of
the local rings of the scheme-theoretic intersections at codimension-one points
of D. Injectivity says that two classes restricting to the same class agree.

Not stated here: the subsequent dimension-three specialization with rational
hypersurface singularities and cohomology vanishing, since the lead question
asks about the full range dim X ≥ 3.

As a control, I enumerated projective points over 𝔽₅ of the quadric xy = zw
in ℙ⁴ and its section w = z. The planes x = z = 0 and x = w = 0 were
distinct and each had 31 points. Their intersections with the section
were the same set of 6 points.

Over ℂ these two quadrics are normal hypersurfaces with isolated vertices,
and the section is ample Cartier. The planes intersect the section in the
same reduced line. On the affine cone chart of X, inverting x gives a Laurent
polynomial ring whose units are constant multiples of powers of x. Since the
divisor of x on this chart is the sum of the two planes, their difference
gives a nonzero rational class in the kernel.
-/
theorem main :
    ∀ (X D : Scheme) [IsIntegral X] [IsNoetherian X] [IsNoetherian D]
      [AlgebraicGeometry.IsReduced D]
      (s : X ⟶ Spec (CommRingCat.of ℂ)) (i : D ⟶ X),
    IsNormalScheme X →
    IsNormalScheme D →
    IsAmpleEffectiveCartier s i →
    3 ≤ topologicalKrullDim X →
    ∀ (a a' : RationalClassGroup X) (b : RationalClassGroup D),
      ClassRestrictsTo i a b → ClassRestrictsTo i a' b → a = a' := by
  sorry

end OMA.S_mo_101976
