import Mathlib

/-!
# Orthogonal decomposition of $L^2(SM)$

Source: https://mathoverflow.net/questions/406806 (Curious student, 22 October 2021)
Credit: @sobrien032

> The space $L^{2}(S M)$ decomposes orthogonally as a direct sum
> $L^{2}(S M)=\bigoplus_{k \in \mathbb{Z}} H_{k}$
> where $H_{k}$ is the eigenspace of $-i V$ corresponding to the eigenvalue $k$.
> A function $u \in L^{2}(S M)$ has a Fourier series expansion
> $u=\sum_{k=-\infty}^{\infty} u_{k}$

`main` states closedness, pairwise orthogonality, and an expansion in the vertical eigenspaces
converging in the complex `L²` norm. Liviu Nicolaescu's answer (https://mathoverflow.net/a/406822)
gives the prior spectral-theorem argument.

Conventions:
* The notation $e^{is}v$ uses the standard reading of the question on an oriented smooth
  Riemannian surface. `SurfaceChart` allows both plane and half-plane charts. `SM` is the subtype
  of Mathlib's tangent bundle of vectors of Riemannian norm one, with its Borel sigma algebra.
* `OrientedFrame` gives Borel angular coordinates in the actual tangent fibers using real linear
  isometries from the complex plane. Its continuity condition makes the fiber orientations
  coherent: in a local smooth orthonormal frame the chosen positive quarter-turn has a locally
  constant sign. An oriented surface admits these coordinates by taking a countable cover by
  local oriented orthonormal frames and using the first patch containing each base point.
  `rotation` carries $(x,v)$ to $(x,e^{is}v)$ by adding the angle $s$ in these coordinates.
* `IsAreaMeasure` specifies Riemannian area by the square root of the metric Gram determinant
  in each chart. `liouville` pushes this area times angular length (total mass $2\pi$ on
  each circle) to `SM`. A change of oriented orthonormal coordinates amounts to an angular
  translation on each fiber, which preserves angular length.
* `pullback` acts by composing with positive rotation. `Mode` specifies the domain and eigenvalue
  equation together via the strong derivative at zero: $Vu=iku$, equivalently $-iVu=ku$.
  This interprets the differential expression on `L²` classes. The modes range over all integers
  and `HasSum` expresses norm convergence, in particular for symmetric partial sums.
* The requests for help, hints, and references are omitted because they ask for exposition.
-/

open MeasureTheory Set Function Bundle Manifold
open scoped ContDiff ENNReal Bundle InnerProductSpace Topology Manifold

namespace OMA.S_mo_406806

abbrev Model := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev period : ℝ := 2 * Real.pi
abbrev Angle := AddCircle period

abbrev SurfaceChart : Bool → Type
  | false => Model
  | true => EuclideanHalfSpace 2

noncomputable scoped instance (boundary : Bool) : TopologicalSpace (SurfaceChart boundary) :=
  match boundary with
  | false => inferInstanceAs (TopologicalSpace Model)
  | true => inferInstanceAs (TopologicalSpace (EuclideanHalfSpace 2))

noncomputable def surfaceModel : (boundary : Bool) →
    ModelWithCorners ℝ Model (SurfaceChart boundary)
  | false => 𝓘(ℝ, Model)
  | true => modelWithCornersEuclideanHalfSpace 2

scoped instance : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

noncomputable abbrev arcMeasure : Measure Angle := volume

section Geometry

variable {B M : Type*} [TopologicalSpace B] [TopologicalSpace M] [ChartedSpace B M]
  {I : ModelWithCorners ℝ Model B} [IsManifold I ∞ M]

/-- The unit sphere bundle of the Riemannian tangent bundle. -/
abbrev SM (I : ModelWithCorners ℝ Model B) [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)] :=
  {p : TangentBundle I M // ‖p.2‖ = 1}

noncomputable scoped instance [RiemannianBundle (TangentSpace I : M → Type _)] :
    MeasurableSpace (SM (M := M) I) := borel _

scoped instance [RiemannianBundle (TangentSpace I : M → Type _)] :
    BorelSpace (SM (M := M) I) := ⟨rfl⟩

variable [RiemannianBundle (TangentSpace I : M → Type _)]

noncomputable def framePoint (frame : ∀ x : M, ℂ ≃ₗᵢ[ℝ] TangentSpace I x)
    (x : M) (t : Angle) : SM (M := M) I :=
  ⟨⟨x, frame x (AddCircle.toCircle t : ℂ)⟩, by simp [Circle.norm_coe]⟩

noncomputable def rotateAngle (t : Angle) (p : M × Angle) : M × Angle := (p.1, t + p.2)

/-- Fiberwise oriented orthonormal coordinates, chosen measurably across the base. -/
structure OrientedFrame [MeasurableSpace M] (I : ModelWithCorners ℝ Model B)
    [IsManifold I ∞ M]
    [RiemannianBundle (TangentSpace I : M → Type _)] where
  frame : ∀ x : M, ℂ ≃ₗᵢ[ℝ] TangentSpace I x
  param : (M × Angle) ≃ᵐ SM (M := M) I
  param_apply : ∀ x t, param (x, t) = framePoint frame x t
  continuous_rotation : Continuous (fun q : Angle × SM (M := M) I ↦
    param (rotateAngle q.1 (param.symm q.2)))

/-- Riemannian area density in the extended chart centered at `x`. -/
noncomputable def areaDensity (I : ModelWithCorners ℝ Model B)
    [RiemannianBundle (TangentSpace I : M → Type _)] (x : M) (y : Model) : ℝ≥0∞ :=
  let D : Model →L[ℝ] TangentSpace I ((extChartAt I x).symm y) :=
    mfderivWithin 𝓘(ℝ, Model) I (extChartAt I x).symm (range I) y
  let e := EuclideanSpace.basisFun (ι := Fin 2) ℝ
  ENNReal.ofReal (Real.sqrt (Matrix.det
    (fun i j : Fin 2 ↦ inner ℝ (D (e i)) (D (e j)))))

noncomputable def IsAreaMeasure [MeasurableSpace M] (I : ModelWithCorners ℝ Model B)
    [RiemannianBundle (TangentSpace I : M → Type _)] (ν : Measure M) : Prop :=
  ∀ x : M, Measure.map (extChartAt I x) (ν.restrict (extChartAt I x).source) =
    (volume.restrict (extChartAt I x).target).withDensity (areaDensity I x)

variable [MeasurableSpace M] (F : OrientedFrame (M := M) I) (ν : Measure M)

/-- Riemannian area on the base times angular length on each unit circle. -/
noncomputable def liouville : Measure (SM (M := M) I) :=
  Measure.map F.param (ν.prod arcMeasure)

noncomputable abbrev rotation (t : Angle) (p : SM (M := M) I) : SM (M := M) I :=
  F.param (rotateAngle t (F.param.symm p))

noncomputable def pullback [SFinite ν] (t : Angle) :
    Lp ℂ 2 (liouville F ν) →ₗᵢ[ℂ] Lp ℂ 2 (liouville F ν) :=
  let h : MeasurePreserving F.param (ν.prod arcMeasure) (liouville F ν) :=
    ⟨F.param.measurable, rfl⟩
  Lp.compMeasurePreservingₗᵢ ℂ (rotation F t)
    (h.comp (((MeasurePreserving.id ν).prod (measurePreserving_add_left arcMeasure t)).comp h.symm))

/-- The eigenvalue equation on the domain of the strong vertical derivative. -/
noncomputable def Mode [SFinite ν] (k : ℤ) : Set (Lp ℂ 2 (liouville F ν)) :=
  {u | HasDerivAt (fun s : ℝ ↦ pullback F ν (s : Angle) u) ((Complex.I * (k : ℂ)) • u) 0}

end Geometry

/-- The vertical eigenspaces are closed and pairwise orthogonal, and their norm sum is all of L². -/
theorem main :
    ∀ (boundary : Bool) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (SurfaceChart boundary) M]
      [IsManifold (surfaceModel boundary) ∞ M]
      [RiemannianBundle (TangentSpace (surfaceModel boundary) : M → Type _)]
      [IsContMDiffRiemannianBundle (surfaceModel boundary) ∞ Model
        (TangentSpace (surfaceModel boundary) : M → Type _)]
      [MeasurableSpace M] [BorelSpace M]
      (F : OrientedFrame (M := M) (surfaceModel boundary)) (ν : Measure M)
      [IsLocallyFiniteMeasure ν], IsAreaMeasure (surfaceModel boundary) ν →
      (∀ k : ℤ, IsClosed (Mode F ν k)) ∧
      (∀ j k : ℤ, j ≠ k → ∀ u ∈ Mode F ν j, ∀ v ∈ Mode F ν k, inner ℂ u v = 0) ∧
      (∀ u : Lp ℂ 2 (liouville F ν),
        ∃ modes : ℤ → Lp ℂ 2 (liouville F ν),
          (∀ k, modes k ∈ Mode F ν k) ∧ HasSum modes u) := by
  sorry

end OMA.S_mo_406806
