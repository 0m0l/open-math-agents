import Mathlib

/-!
# Find weak approximation by smooth unit vector fields for Sobolev fields on manifold

Source: https://mathoverflow.net/questions/418506
Asked by flukx. Formalization credit @evnsnclr.

Theorem B asks whether every Sobolev unit tangent field on a compact simply
connected smooth manifold is the weak W¹,² limit of a sequence of smooth
everywhere-unit tangent fields.

The repeated W¹,² notation and the explicit p = 2 in attempt 2 specify square
integrability of the field and its first weak derivatives. The displayed
integral in the definitions omits the squares. The definition also specifies
weak differentiation in charts and uses the metric and its Levi-Civita
connection. On relatively compact chart patches the metric and coordinate
norms are equivalent, the volume density is smooth and positive, and the
connection contributes a bounded zeroth-order term to the coordinate
derivative. Compactness gives a finite cover by such patches. Thus coordinate
L² weak convergence of the components and their first weak derivatives on
these patches expresses weak convergence in the global covariant W¹,² space.
Chart Lebesgue null sets give the same almost-everywhere unit constraint as
Riemannian volume, as used in the definition of the unit Sobolev fields.

The Euclidean model includes manifolds without boundary. The half-space
model includes smooth boundary, as suggested by the author's comment about
compact simply connected planar domains. Boundary tests are supported in
the interior, with L² control on patches that can reach the boundary.
Theorem B quantifies over all dimensions. The comment about the absence
of a smooth unit field is made in the dimension-two discussion.

Controls. On the round spheres S² and S⁴, I compared midpoint quadrature
for the normalized height gradient's covariant derivative energy with
the elementary latitude integrals, omitting the common angular factor in
each dimension. At pole cutoffs 0.1, 0.01 and 0.001 radians the results
agree within 0.000021. The S² values increase from about 4.00 to 13.20,
whereas the S⁴ values approach 2. The latter field has a square-integrable
weak derivative across the poles and S⁴ has the smooth hairy-ball
obstruction.

Not stated here: Theorem A is cited as a possible method. The cotangent and
projective variants, the planar classification question in the comment,
and the separate embedding question in attempt 5 are outside Theorem B.
-/

namespace OMA.S_mo_418506

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Topology

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

def HasWeakPartials {n : ℕ} (U : Set (Coord n)) (f : Coord n → ℝ)
    (d : Fin n → Coord n → ℝ) : Prop :=
  MemLp f 2 (volume.restrict U) ∧
    ∀ j, MemLp (d j) 2 (volume.restrict U) ∧
      ∀ φ : Coord n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ y in U, f y * fderiv ℝ φ y (EuclideanSpace.single j 1)) =
          -(∫ y in U, d j y * φ y)

def WeakL2 {n : ℕ} (U : Set (Coord n)) (v : ℕ → Coord n → ℝ)
    (f : Coord n → ℝ) : Prop :=
  ∀ ψ : Coord n → ℝ, MemLp ψ 2 (volume.restrict U) →
    Tendsto (fun k => ∫ y in U, v k y * ψ y) atTop (𝓝 (∫ y in U, f y * ψ y))

section

variable {n : ℕ} {H : Type*} {M : Type*} [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (Coord n) H) [IsManifold I ∞ M]

abbrev Field := (x : M) → TangentSpace I x

noncomputable def ChartComponent (u : Field (M := M) I) (x : M) (i : Fin n)
    (y : Coord n) : ℝ :=
  let p := (extChartAt I x).symm y
  let e := trivializationAt (Coord n) (TangentSpace I : M → Type) x
  (e (TotalSpace.mk' (Coord n) p (u p))).2 i

def IsChartPatch (x : M) (U : Set (Coord n)) : Prop :=
  IsOpen U ∧ IsCompact (closure U) ∧ closure U ∩ range I ⊆ (extChartAt I x).target

def IsSobolev (u : Field (M := M) I) : Prop :=
  ∀ (x : M) (U : Set (Coord n)), IsChartPatch I x U →
    ∀ i, ∃ d, HasWeakPartials (U ∩ interior (range I)) (ChartComponent I u x i) d

def WeakSobolevLimit (v : ℕ → Field (M := M) I) (u : Field (M := M) I) : Prop :=
  ∀ (x : M) (U : Set (Coord n)), IsChartPatch I x U →
    let D := U ∩ interior (range I)
    ∀ i, ∃ (d : Fin n → Coord n → ℝ) (dSeq : ℕ → Fin n → Coord n → ℝ),
      HasWeakPartials D (ChartComponent I u x i) d ∧
      (∀ k, HasWeakPartials D (ChartComponent I (v k) x i) (dSeq k)) ∧
      WeakL2 D (fun k => ChartComponent I (v k) x i) (ChartComponent I u x i) ∧
      ∀ j, WeakL2 D (fun k => dSeq k j) (d j)

variable (g : ContMDiffRiemannianMetric I ∞ (Coord n) (TangentSpace I : M → Type))

def IsUnitField (u : Field (M := M) I) : Prop :=
  ∀ x, g.inner x (u x) (u x) = 1

def IsAEUnitField (u : Field (M := M) I) : Prop :=
  ∀ x : M, ∀ᵐ y ∂volume.restrict (interior (extChartAt I x).target),
    let p := (extChartAt I x).symm y
    g.inner p (u p) (u p) = 1

end

theorem main :
    ∀ (n : ℕ) (H : Type*) (M : Type*) [TopologicalSpace H]
      [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [CompactSpace M]
      [SimplyConnectedSpace M] (I : ModelWithCorners ℝ (Coord n) H)
      [IsManifold I ∞ M]
      (g : ContMDiffRiemannianMetric I ∞ (Coord n) (TangentSpace I : M → Type)),
      (range I = univ ∨
        ∃ a : Coord n →L[ℝ] ℝ, a ≠ 0 ∧ range I = {y | 0 ≤ a y}) →
      ∀ u : Field (M := M) I, IsSobolev I u → IsAEUnitField I g u →
        ∃ v : ℕ → Field (M := M) I,
          (∀ k, IsUnitField I g (v k) ∧
            ContMDiff I (I.prod (𝓘(ℝ, Coord n))) ∞
              (fun x => TotalSpace.mk' (Coord n) x (v k x))) ∧
          WeakSobolevLimit I v u := by
  sorry

end OMA.S_mo_418506
