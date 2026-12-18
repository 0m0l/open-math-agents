import Mathlib

namespace OMA.S_mo_407340

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

abbrev SurfaceModel := EuclideanSpace ℝ (Fin 2)
abbrev ProductModel := EuclideanSpace ℝ (Fin 1) × SurfaceModel
abbrev CoordinateIndex := Fin 1 ⊕ Fin 2

noncomputable abbrev productModel :
    ModelWithCorners ℝ ProductModel (ModelProd (EuclideanSpace ℝ (Fin 1)) SurfaceModel) :=
  (𝓡 1).prod (𝓡 2)

noncomputable def coordinateBasis : Module.Basis CoordinateIndex ℝ ProductModel :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfaceModel S]
  [IsManifold (𝓡 2) ∞ S]

abbrev ProductMetric :=
  ContMDiffRiemannianMetric productModel ∞ ProductModel
    (TangentSpace productModel : Circle × S → Type)

abbrev OneForm :=
  ∀ x : Circle × S, TangentSpace productModel x →L[ℝ] ℝ

def IsSmooth (α : OneForm (S := S)) : Prop :=
  ContMDiff productModel (productModel.prod 𝓘(ℝ, ProductModel →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (ProductModel →L[ℝ] ℝ)
      (E := fun x : Circle × S ↦
        TangentSpace productModel x →L[ℝ] Bundle.Trivial (Circle × S) ℝ x) x (α x))

noncomputable def coordinateVector (p : Circle × S) (y : ProductModel)
    (i : CoordinateIndex) :
    TangentSpace productModel ((extChartAt productModel p).symm y) :=
  mfderiv 𝓘(ℝ, ProductModel) productModel (extChartAt productModel p).symm y
    (coordinateBasis i)

noncomputable def metricMatrix (g : ProductMetric (S := S)) (p : Circle × S)
    (y : ProductModel) : Matrix CoordinateIndex CoordinateIndex ℝ :=
  fun i j ↦ g.inner ((extChartAt productModel p).symm y)
    (coordinateVector p y i) (coordinateVector p y j)

noncomputable def formCoefficient (α : OneForm (S := S)) (p : Circle × S)
    (i : CoordinateIndex) (y : ProductModel) : ℝ :=
  α ((extChartAt productModel p).symm y) (coordinateVector p y i)

/-- The components of the vector field obtained by raising the index of the form,
multiplied by the Riemannian volume density. -/
noncomputable def fluxCoefficient (g : ProductMetric (S := S)) (α : OneForm (S := S))
    (p : Circle × S) (i : CoordinateIndex) (y : ProductModel) : ℝ :=
  let G := metricMatrix g p y
  Real.sqrt G.det * ∑ j, G⁻¹ i j * formCoefficient α p j y

/-- Closed and co-closed, evaluated in smooth coordinates. On a closed manifold this
is equivalent to lying in the kernel of the Hodge Laplacian. -/
def IsHarmonic (g : ProductMetric (S := S)) (α : OneForm (S := S)) : Prop :=
  IsSmooth α ∧
    ∀ (p : Circle × S) (y : ProductModel), y ∈ (extChartAt productModel p).target →
      (∀ i j, fderiv ℝ (formCoefficient α p j) y (coordinateBasis i) =
        fderiv ℝ (formCoefficient α p i) y (coordinateBasis j)) ∧
      (∑ i, fderiv ℝ (fluxCoefficient g α p i) y (coordinateBasis i)) = 0

end

/--
MathOverflow question by user505117. https://mathoverflow.net/questions/407340

Credit: @evnsnclr

For every closed smooth surface Σ and every smooth Riemannian metric on S¹ × Σ,
there exists a harmonic real 1-form on the product that is nonzero at every point.

The sentence describing S¹ × Σ² as a compact and closed 3-manifold is read in
the usual smooth sense. The surface is Hausdorff and second countable, is
compact, and is modeled on ℝ² without boundary. S¹ is Mathlib's unit circle
with its standard smooth structure. The product has the product smooth structure.
The surface ranges over all genera and orientability types. The phrase any
Riemannian metric quantifies over all smooth metrics on this product. Harmonic
1-form has its usual Hodge meaning, expressed as closed and co-closed on a
compact boundaryless manifold. Nowhere vanishing means the covector at each
point is nonzero.

Not stated here: the follow-up on k-parameter families, which does not specify
a precise family claim. The highlighted three-torus case is included by taking
Σ to be the two-torus.

Controls: at three coordinate points, central differences for the exterior
derivative component and flux divergence agreed with their analytic values
within 10⁻⁸. The angular form gave zero for both on the flat three-torus with a
constant off-diagonal metric and on the round product S¹ × S² in stereographic
coordinates. A varying torus metric gave nonzero divergence for the angular
form, and the torus form sin(t) dx gave nonzero exterior derivative. Lean also
elaborated the specialization to the standard smooth two-sphere.

The nondegenerate counterexample uses the harmonic form with zeros on S¹ × S²
constructed by Dmitri Panov. Since the first Betti number is one, all harmonic
1-forms for its metric are multiples of this form.
https://mathoverflow.net/a/319133
-/
theorem main :
    ∀ (S : Type*) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ChartedSpace SurfaceModel S] [IsManifold (𝓡 2) ∞ S],
      ∀ g : ProductMetric (S := S), ∃ α : OneForm (S := S),
        IsHarmonic g α ∧ ∀ x, α x ≠ 0 := by
  sorry

end OMA.S_mo_407340
