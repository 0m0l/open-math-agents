import Mathlib

/-!
# Measuring the non-commutativity of the codifferential and pullbacks

Source https://mathoverflow.net/questions/294369, asked by Asaf Shachar.
Credit @evnsnclr.

If pullback by a smooth map between oriented Riemannian manifolds of the same dimension
preserves coclosed scalar forms of degree k, must the kth exterior power of its
differential be coclosed for the induced connection?

The opening sentence about d-dimensional oriented Riemannian manifolds is read in the
usual smooth, Hausdorff, second-countable, boundaryless sense. A nowhere-zero smooth
top form represents an orientation. The smooth map need not preserve orientation.
The range 1 ≤ k ≤ d is written with k = r + 1. The scalar adjoint in the opening
paragraph is the formal adjoint, expressed as minus the metric trace of the
Levi-Civita covariant derivative. In property 2 the same trace uses the exterior
power of the pullback of the target Levi-Civita connection. The output is tested
against all alternating covectors in a target chart, which separate exterior vectors.
The coclosed forms in property 1 are global smooth forms on the target.

Controls in dimension two used exact arithmetic on coordinate values and first
derivatives. For Edit 2, the affine map (x, y) ↦ (x, x) gave zero for the bundle
codifferential, and y dx gave scalar codifferentials 0 before pullback and −1
after pullback with the formal-adjoint sign. For (x, y) ↦ (x², y) at (1, 0),
the bundle calculation paired with the constant area covector and evaluated on
∂y gave −2, agreeing with the scalar codifferential of 2x dx ∧ dy.
For the isometry (x, y) ↦ (exp x, y) into the metric X⁻² dX² + dY²,
the target connection canceled the differential terms at (0, 0) in degrees
one and two. The scalar calculation also gave zero on the target volume form
X⁻¹ dX ∧ dY at (1, 0).

Not stated here: The Euclidean special case and failure of the converse from the
edits, which are observations about the central implication.
-/

namespace OMA.S_mo_294369

open scoped Manifold ContDiff BigOperators
open Bundle

universe u v

abbrev Coordinates (d : ℕ) := Fin d → ℝ

abbrev CoordForm (d k : ℕ) := Coordinates d [⋀^Fin k]→L[ℝ] ℝ

section

variable {d : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]

abbrev Metric (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Coordinates d) ∞ (Coordinates d)
    (TangentSpace 𝓘(ℝ, Coordinates d) : M → Type)

abbrev Form (d k : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates d) M] :=
  (x : M) → TangentSpace 𝓘(ℝ, Coordinates d) x [⋀^Fin k]→L[ℝ] ℝ

noncomputable def formInChart {k : ℕ} (form : Form d k M) (x : M)
    (z : Coordinates d) : CoordForm d k :=
  let y := (chartAt (Coordinates d) x).symm z
  (form y).compContinuousLinearMap (tangentCoordChange 𝓘(ℝ, Coordinates d) x y y)

def IsSmoothForm {k : ℕ} (form : Form d k M) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (formInChart form x) (chartAt (Coordinates d) x).target

structure OrientationForm (d : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] where
  form : Form d d M
  smooth : IsSmoothForm form
  nonzero : ∀ x, form x ≠ 0

noncomputable def metricInChart (g : Metric d M) (x : M)
    (z u v : Coordinates d) : ℝ :=
  let y := (chartAt (Coordinates d) x).symm z
  let fromChart := tangentCoordChange 𝓘(ℝ, Coordinates d) x y y
  g.inner y (fromChart u) (fromChart v)

end

noncomputable def coordinateVector {d : ℕ} (i : Fin d) : Coordinates d :=
  Pi.single i 1

noncomputable def inverseMetric {d : ℕ} (g : Coordinates d → Coordinates d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.of fun i j => g (coordinateVector i) (coordinateVector j))⁻¹

/-- The Levi-Civita Christoffel term on two constant coordinate vectors. -/
noncomputable def christoffel {d : ℕ}
    (g : Coordinates d → Coordinates d → Coordinates d → ℝ)
    (z u v : Coordinates d) : Coordinates d :=
  fun i => ∑ j : Fin d, (inverseMetric (g z)) i j *
    (fderiv ℝ (fun p => g p v (coordinateVector j)) z u +
     fderiv ℝ (fun p => g p u (coordinateVector j)) z v -
     fderiv ℝ (fun p => g p u v) z (coordinateVector j)) / 2

/-- The scalar covariant derivative evaluated with constant coordinate input vectors. -/
noncomputable def covariantDerivativeInChart {d k : ℕ}
    (g : Coordinates d → Coordinates d → Coordinates d → ℝ)
    (a : Coordinates d → (Fin k → Coordinates d) → ℝ)
    (z u : Coordinates d) (v : Fin k → Coordinates d) : ℝ :=
  fderiv ℝ (fun p => a p v) z u -
    ∑ l : Fin k, a z (Function.update v l (christoffel g z u (v l)))

noncomputable def negativeMetricTrace {d r : ℕ}
    (g : Coordinates d → Coordinates d → ℝ)
    (A : Coordinates d → (Fin (r + 1) → Coordinates d) → ℝ)
    (v : Fin r → Coordinates d) : ℝ :=
  -(∑ i : Fin d, ∑ j : Fin d, (inverseMetric g) i j *
    A (coordinateVector i) (Fin.cons (coordinateVector j) v))

section

variable {d r : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (Coordinates d) N]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ N]

def IsCoclosed (g : Metric d M) (form : Form d (r + 1) M) : Prop :=
  ∀ (x : M) (v : Fin r → Coordinates d),
    let z := chartAt (Coordinates d) x x
    let gChart := metricInChart g x
    negativeMetricTrace (gChart z)
      (covariantDerivativeInChart gChart (fun p w => formInChart form x p w) z) v = 0

noncomputable def pullback (f : M → N) (form : Form d (r + 1) N) : Form d (r + 1) M :=
  fun x => (form (f x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) f x)

/-- The codifferential of the exterior power of df, expressed by pairing its output
with an arbitrary constant alternating covector in the chosen target coordinates. -/
def ExteriorDifferentialIsCoclosed (gM : Metric d M) (gN : Metric d N) (f : M → N)
    (r : ℕ) : Prop :=
  ∀ (x : M) (β : CoordForm d (r + 1)) (v : Fin r → Coordinates d),
    let z := chartAt (Coordinates d) x x
    let F := fun p => chartAt (Coordinates d) (f x) (f ((chartAt (Coordinates d) x).symm p))
    let J := fderiv ℝ F
    let gChart := metricInChart gM x
    let a := fun p w => β (fun l => J p (w l))
    negativeMetricTrace (gChart z)
      (fun u w =>
        covariantDerivativeInChart gChart a z u w +
          ∑ l : Fin (r + 1),
            β (Function.update (fun m => J z (w m)) l
              (christoffel (metricInChart gN (f x)) (F z) (J z u) (J z (w l))))) v = 0

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    (_orientationM : OrientationForm d M) (_orientationN : OrientationForm d N)
    (gM : Metric d M) (gN : Metric d N) (f : M → N)
    (_hf : ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) ∞ f)
    (_hk : r + 1 ≤ d),
    (∀ form : Form d (r + 1) N, IsSmoothForm form → IsCoclosed gN form →
      IsCoclosed gM (pullback f form)) →
    ExteriorDifferentialIsCoclosed gM gN f r := by
  sorry

end

end OMA.S_mo_294369
