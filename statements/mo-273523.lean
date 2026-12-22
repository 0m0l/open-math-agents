import Mathlib

/-!
# Kodaira dimension of a threefold covering a Calabi–Yau threefold

Source: https://mathoverflow.net/questions/273523

Let X be a smooth projective complex threefold with a dominant generically finite
rational map to a smooth Calabi–Yau threefold Y and a fibration to the projective
plane whose general fiber is a smooth curve of positive Kodaira dimension.
Then X has nonnegative Kodaira dimension, as in the comment by abx.

A Calabi–Yau variety is taken in the sense needed here: a smooth proper variety
with trivial canonical bundle. Definitions that also require cohomology vanishing
give the same implication. A fibration is a surjective morphism over ℂ with
connected fibers. The condition on general fibers holds on a dense open set,
at its complex points. A smooth integral curve has positive Kodaira dimension
exactly when it is of general type.

The projective space, rational map, and pluricanonical coefficient definitions
follow the merged formalization of MathOverflow 266863. In coordinates given by
a transcendence basis and its dual derivations, local m-canonical coefficients
are spanned by products of m determinants of differentials. For a smooth
proper variety, global sections are the rational forms regular at every
valuation ring over ℂ. A global section passes this test by the valuative
criterion of properness. Conversely, the test includes the codimension-one
local rings, which detect regularity of a line bundle on a normal variety.

Triviality of the canonical bundle is expressed by a nonzero global canonical
form generating the local canonical module at each stalk. The valuation test
in this definition describes global regularity of that same form. Nonnegative
Kodaira dimension means there is a nonzero section in some positive
pluricanonical degree.
-/

open scoped BigOperators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace OMA.S_mo_273523

/-- Projective space over the complex numbers in dimension `r`. -/
noncomputable def complexProjectiveSpace (r : ℕ) : Scheme.{0} := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (r + 1)) (R := ℂ)
  exact Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ)

/-- The structure map, induced by the inclusion of the degree-zero constants. -/
noncomputable def complexProjectiveSpaceMap (r : ℕ) :
    complexProjectiveSpace r ⟶ Spec (CommRingCat.of ℂ) := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin (r + 1)) (R := ℂ)
  let A := MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ
  let c : ℂ →+* A 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  exact Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c)

/-- Projectivity as a closed immersion into a finite-dimensional projective space over ℂ. -/
def ProjectiveOverComplex {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (r : ℕ) (i : X ⟶ complexProjectiveSpace r),
    IsClosedImmersion i ∧ i ≫ complexProjectiveSpaceMap r = s

/-- The scalar map from the base to the stalk at the generic point. -/
noncomputable abbrev functionFieldAlgebra {X : Scheme.{0}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) : Algebra ℂ X.functionField := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  exact ((Scheme.ΓSpecIso _).inv ≫ s.appTop ≫ X.germToFunctionField ⊤).hom.toAlgebra

/-- The given field homomorphism is the restriction of the rational map to the generic point. -/
def InducesFieldMap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (φ : X.RationalMap Y) (f : Y.functionField →+* X.functionField) : Prop :=
  φ.fromFunctionField =
    Spec.map (CommRingCat.ofHom f) ≫ Y.fromSpecStalk (genericPoint Y)

variable {F : Type*} [Field F] [Algebra ℂ F] {d : ℕ}

/-- Coefficients of degree `m` canonical forms coming from the valuation subring. -/
noncomputable def regularCoefficients
    (D : Fin d → Derivation ℂ F F) (m : ℕ) (V : ValuationSubring F) : Submodule V F :=
  Submodule.span V (Set.range fun x : Fin m → Fin d → V =>
    ∏ k, Matrix.det (fun i j => D i (x k j : F) : Matrix (Fin d) (Fin d) F))

/-- A rational pluricanonical form whose coefficient passes the test at every valuation ring over ℂ. -/
def IsRegular (D : Fin d → Derivation ℂ F F) (m : ℕ) (a : F) : Prop :=
  ∀ (V : ValuationSubring F), (∀ c : ℂ, algebraMap ℂ F c ∈ V) →
    a ∈ regularCoefficients D m V

/-- Maximal Kodaira dimension, expressed by ratios of pluricanonical sections. -/
def IsOfGeneralType (F : Type*) [Field F] [Algebra ℂ F] : Prop :=
  ∃ (d : ℕ) (t : Fin d → F) (D : Fin d → Derivation ℂ F F),
    IsTranscendenceBasis ℂ t ∧
    (∀ i j, D i (t j) = if i = j then 1 else 0) ∧
    ∃ (m : ℕ), 0 < m ∧ ∃ (a : F) (b : Fin d → F),
      a ≠ 0 ∧ IsRegular D m a ∧ (∀ i, IsRegular D m (b i)) ∧
      AlgebraicIndependent ℂ (fun i => b i / a)

/-- Dominance and generic finiteness over the base field, read at the generic point. -/
def IsDominantGenericallyFinite {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    (φ : X.RationalMap Y) : Prop :=
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  ∃ f : Y.functionField →ₐ[ℂ] X.functionField,
    InducesFieldMap φ f.toRingHom ∧ f.toRingHom.Finite

/-- Local canonical coefficients over the image of a local ring in the function field. -/
noncomputable def stalkCanonicalCoefficients {Y : Scheme.{0}} [IsIntegral Y]
    (s : Y ⟶ Spec (CommRingCat.of ℂ)) (y : Y)
    (D : letI := functionFieldAlgebra s; Fin 3 → Derivation ℂ Y.functionField Y.functionField) :
    Submodule (algebraMap (Y.presheaf.stalk y) Y.functionField).range Y.functionField :=
  let R := (algebraMap (Y.presheaf.stalk y) Y.functionField).range
  Submodule.span R (Set.range fun x : Fin 3 → R =>
    Matrix.det (fun i j => D i (x j : Y.functionField) :
      Matrix (Fin 3) (Fin 3) Y.functionField))

/-- The canonical bundle of a smooth proper threefold has a global generator. -/
def TrivialCanonical {Y : Scheme.{0}} [IsIntegral Y]
    (s : Y ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  letI := functionFieldAlgebra s
  ∃ (t : Fin 3 → Y.functionField) (D : Fin 3 → Derivation ℂ Y.functionField Y.functionField),
    IsTranscendenceBasis ℂ t ∧
    (∀ i j, D i (t j) = if i = j then 1 else 0) ∧
    ∃ a : Y.functionField, a ≠ 0 ∧ IsRegular D 1 a ∧
      ∀ y : Y, stalkCanonicalCoefficients s y D =
        Submodule.span (algebraMap (Y.presheaf.stalk y) Y.functionField).range {a}

/-- Nonnegative Kodaira dimension, expressed by a nonzero pluricanonical section. -/
def HasNonnegativeKodairaDimension (F : Type*) [Field F] [Algebra ℂ F] : Prop :=
  ∃ (d : ℕ) (t : Fin d → F) (D : Fin d → Derivation ℂ F F),
    IsTranscendenceBasis ℂ t ∧
    (∀ i j, D i (t j) = if i = j then 1 else 0) ∧
    ∃ (m : ℕ), 0 < m ∧ ∃ a : F, a ≠ 0 ∧ IsRegular D m a

/-- A smooth integral curve of positive Kodaira dimension over ℂ. -/
def SmoothPositiveKodairaCurve {C : Scheme.{0}}
    (s : C ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  Smooth s ∧ topologicalKrullDim C = 1 ∧
    ∃ h : IsIntegral C,
      letI := h
      letI := functionFieldAlgebra s
      IsOfGeneralType C.functionField

/-- The specified fibration to the projective plane. -/
def HasPlaneFibration {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ g : X ⟶ complexProjectiveSpace 2,
    g ≫ complexProjectiveSpaceMap 2 = s ∧ GeometricallyConnected g ∧
    ∃ U : (complexProjectiveSpace 2).Opens, Dense (U : Set (complexProjectiveSpace 2)) ∧
      ∀ p : Spec (CommRingCat.of ℂ) ⟶ complexProjectiveSpace 2,
        p ≫ complexProjectiveSpaceMap 2 = 𝟙 _ →
        p (IsLocalRing.closedPoint ℂ) ∈ U →
        SmoothPositiveKodairaCurve (pullback.snd g p)

/-- Under the stated hypotheses, X has nonnegative Kodaira dimension. -/
theorem main : ∀ (X Y : Scheme.{0}) [IsIntegral X] [IsIntegral Y]
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    (f : X.RationalMap Y),
    Smooth sX → ProjectiveOverComplex sX → topologicalKrullDim X = 3 →
    Smooth sY → IsProper sY → topologicalKrullDim Y = 3 → TrivialCanonical sY →
    IsDominantGenericallyFinite sX sY f → HasPlaneFibration sX →
    letI := functionFieldAlgebra sX
    HasNonnegativeKodairaDimension X.functionField := by
  sorry

end OMA.S_mo_273523
