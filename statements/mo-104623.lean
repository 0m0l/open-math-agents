import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Negative Einstein manifolds

Source: https://mathoverflow.net/questions/104623
Credit: @chenyangsu

Besse, *Einstein manifolds*, p. 354, asks whether the volumes of the Einstein metrics on a
fixed compact manifold, normalized by `Ric = ± (n - 1) g`, take only finitely many values.
For the negative normalization Besse remarks that no compact manifold carrying such metrics
of more than one volume was known, and the MathOverflow question asks whether there are
still no such examples. We state the existence of an example:

there is `n ≥ 2` and a closed (compact, Hausdorff, second countable, without boundary)
connected smooth `n`-manifold `M` with two smooth Riemannian metrics `g₁`, `g₂`, both with
`Ric(gᵢ) = -(n - 1) gᵢ`, such that `Vol(M, g₁) ≠ Vol(M, g₂)`.

The bound `n ≥ 2` is part of the question: the normalization `Ric = -(n - 1) g` is a
negative Einstein condition only when `n ≥ 2` (in dimension one every metric is Ricci
flat, so circles of different lengths would be a spurious example).

Conventions.
* Riemannian metrics are Mathlib's `Bundle.ContMDiffRiemannianMetric` on the tangent
  bundle, smooth of class `C^∞`.
* `chartMetric g p z` is the Gram matrix `G_ij(z) = g(∂ᵢ, ∂ⱼ)` of `g` in the chart at
  `p`, obtained by pushing the coordinate vectors forward along the inverse chart.
* Christoffel symbols `Γᵃᵢⱼ = ½ gᵃᵇ (∂ᵢ gⱼᵦ + ∂ⱼ gᵢᵦ - ∂ᵦ gᵢⱼ)` (Levi-Civita connection),
  curvature `R(∂ᵢ, ∂ⱼ) ∂ₖ = ∇ᵢ ∇ⱼ ∂ₖ - ∇ⱼ ∇ᵢ ∂ₖ` with components
  `Rᵃᵢⱼₖ = ∂ᵢ Γᵃⱼₖ - ∂ⱼ Γᵃᵢₖ + Γᵃᵢᵦ Γᵇⱼₖ - Γᵃⱼᵦ Γᵇᵢₖ`, and Ricci tensor
  `Ric(Y, Z) = tr (X ↦ R(X, Y) Z)`, i.e. `Ricⱼₖ = Σₐ Rᵃₐⱼₖ`. With these conventions the
  round unit sphere has `Ric = (n - 1) g` and hyperbolic space has `Ric = -(n - 1) g`.
  The Einstein equation is imposed at every point `p`, in the chart at `p`, at the
  coordinate point of `p`; this is chart independent since both sides are tensors.
* The Riemannian volume is `Σᵢ ∫ √(det G) dz` over the chart images of the disjoint
  pieces `Uᵢ \ (U₀ ∪ … ∪ Uᵢ₋₁)` of a finite cover of `M` by chart domains `Uᵢ`, against
  Lebesgue measure on `ℝⁿ` (the measure `volume` on `EuclideanSpace ℝ (Fin n)`). Such a
  cover exists by compactness and is fixed once and for all by choice; the value does not
  depend on the cover, by the change of variables formula.
-/

namespace OMA.S_mo_104623

open Manifold Bundle MeasureTheory Set
open scoped Manifold ContDiff BigOperators ENNReal

universe u

noncomputable section

/-- The model space `ℝⁿ`. -/
abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Smooth (`C^∞`) Riemannian metrics on a smooth `n`-manifold `M`. -/
abbrev SmoothMetric (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (𝓡 n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (Coordinates n) (TangentSpace (𝓡 n) (M := M))

/-- Metric coefficients in a chart: a matrix-valued function of the coordinates. -/
abbrev MetricCoefficients (n : ℕ) := Coordinates n → Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M]

/-- The Gram matrix `G_ij(z) = g(∂ᵢ, ∂ⱼ)` of `g` in the chart at `p`: pull the metric back
along the inverse chart and evaluate on the coordinate vectors. -/
def chartMetric (g : SmoothMetric n M) (p : M) : MetricCoefficients n :=
  fun z =>
    let inv := (chartAt (Coordinates n) p).symm
    let D := mfderiv (𝓡 n) (𝓡 n) inv z
    fun i j => g.inner (inv z) (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- The coordinate partial derivative `∂ᵢ f (z)`. -/
def coordinateDerivative (i : Fin n) (f : Coordinates n → ℝ) (z : Coordinates n) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1)

/-- Christoffel symbols `Γᵃᵢⱼ` of the Levi-Civita connection of the metric coefficients `G`. -/
def christoffel (G : MetricCoefficients n) (z : Coordinates n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
    (coordinateDerivative i (fun y => G y j b) z +
      coordinateDerivative j (fun y => G y i b) z -
      coordinateDerivative b (fun y => G y i j) z)

/-- Component `a` of the curvature vector `R(∂ᵢ, ∂ⱼ) ∂ₖ = ∇ᵢ ∇ⱼ ∂ₖ - ∇ⱼ ∇ᵢ ∂ₖ`. -/
def curvature (G : MetricCoefficients n) (z : Coordinates n) (a i j k : Fin n) : ℝ :=
  coordinateDerivative i (fun y => christoffel G y a j k) z -
    coordinateDerivative j (fun y => christoffel G y a i k) z +
    ∑ b, (christoffel G z a i b * christoffel G z b j k -
      christoffel G z a j b * christoffel G z b i k)

/-- The Ricci tensor `Ricⱼₖ = Σₐ Rᵃₐⱼₖ`, the trace of `X ↦ R(X, ∂ⱼ) ∂ₖ`. -/
def ricci (G : MetricCoefficients n) (z : Coordinates n) (j k : Fin n) : ℝ :=
  ∑ a, curvature G z a a j k

/-- `g` is a negative Einstein metric with Besse's normalization `Ric(g) = -(n - 1) g`,
checked at every point `p` in the chart at `p`. -/
def IsNegEinsteinNormalized (g : SmoothMetric n M) : Prop :=
  ∀ p : M,
    let G := chartMetric g p
    let z := chartAt (Coordinates n) p p
    ∀ j k : Fin n, ricci G z j k = -((n : ℝ) - 1) * G z j k

/-- A finite cover of `M` by chart domains `chartAt (p i)`, chosen once and for all;
it exists since `M` is compact. -/
def chartCover [CompactSpace M] :
    {q : Σ k : ℕ, Fin k → M // ⋃ i, (chartAt (Coordinates n) (q.2 i)).source = univ} :=
  Classical.choice <| by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun p : M => (chartAt (Coordinates n) p).source)
      (fun p => (chartAt (Coordinates n) p).open_source)
      (fun x _ => mem_iUnion.2 ⟨x, mem_chart_source (Coordinates n) x⟩)
    refine ⟨⟨⟨t.card, fun i => (t.equivFin.symm i : M)⟩, ?_⟩⟩
    refine eq_univ_of_forall fun x => ?_
    have hx := ht (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, by simpa using hxp⟩

/-- The `i`-th disjoint piece `Uᵢ \ (U₀ ∪ … ∪ Uᵢ₋₁)` of a finite family of chart domains. -/
def chartPiece {k : ℕ} (p : Fin k → M) (i : Fin k) : Set M :=
  (chartAt (Coordinates n) (p i)).source \ ⋃ j ∈ {j : Fin k | j < i},
    (chartAt (Coordinates n) (p j)).source

/-- The Riemannian volume `Vol(M, g) = Σᵢ ∫_{φᵢ(pieceᵢ)} √(det G) dz` of a compact manifold. -/
def riemannianVolume [CompactSpace M] (g : SmoothMetric n M) : ℝ≥0∞ :=
  let p := (chartCover (n := n) (M := M)).1.2
  ∑ i, ∫⁻ z in (chartAt (Coordinates n) (p i)) '' chartPiece (n := n) p i,
    ENNReal.ofReal (Real.sqrt (Matrix.det (chartMetric g (p i) z)))

/-- Besse's question for negative Einstein metrics (MathOverflow 104623): some closed
connected smooth `n`-manifold, `n ≥ 2`, carries two smooth Riemannian metrics with
`Ric = -(n - 1) g` and different volumes. -/
theorem main :
    ∃ (n : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (_ : ChartedSpace (Coordinates n) M) (_ : IsManifold (𝓡 n) ∞ M)
      (g₁ g₂ : SmoothMetric n M),
      2 ≤ n ∧ IsNegEinsteinNormalized g₁ ∧ IsNegEinsteinNormalized g₂ ∧
        riemannianVolume g₁ ≠ riemannianVolume g₂ := by
  sorry

end

end OMA.S_mo_104623
