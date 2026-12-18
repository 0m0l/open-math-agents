import Mathlib

/-!
# Eigenfunction expansion theorem for general manifold for smooth functions

Source: https://mathoverflow.net/questions/442228, asked by Hao Yin.
Credit: @evnsnclr

The first question asks whether every smooth scalar function on a closed Riemannian
manifold is the limit in the smooth topology of its Laplace eigenfunction expansion.

The phrase closed Riemannian manifold means compact and without boundary. The smooth
metric is a metric on the tangent bundle. The volume in the coefficient formula is
represented by a Borel measure whose density in each chart is the square root of the
metric determinant. This description uses densities and requires no orientation.

The formula for the coefficients uses a product without conjugation, so the functions
and the normalized eigenbasis are real. The phrase counting multiplicity and normalized
means a full orthonormal basis in L² with smooth representatives. The index type
embeds in the natural numbers to follow the sequence in the question. The phrase
closed Riemannian manifold allows finite bases, including the single zero mode on a
point. Each partial sum includes the indices whose assigned natural number is below
the cutoff, so a finite expansion is eventually the full sum. No particular eigenvalue
order is needed for the given enumeration. For the Laplace operator we use the nonnegative sign
convention, which only changes eigenvalue signs relative to the other convention.

The smooth topology in the first question means uniform convergence on every compact
subset of each coordinate chart of the derivatives of every finite order, including
order zero, for the partial sums in the given enumeration.

The spectral argument is discussed in
https://mathoverflow.net/questions/442228#comment1141294_442228 and the reference in
https://mathoverflow.net/questions/442228#comment1141327_442228.

Numerical controls:
- On the circle of radius 2, trapezoidal quadrature with 1024 angles gave the
  coefficients of the Poisson kernel with parameter 0.4 to within 9e-16 of the
  analytic coefficients through frequency 24. On 256 angles, the partial sums
  through frequencies 8, 16 and 24 were compared with the analytic kernel and
  its first three angular derivatives. The sampled maximum error decreased with
  each cutoff for each derivative order, reaching 6.1e-6 at order three.
- On the flat two-torus with metric matrix ((2,1),(1,2)), a 64 by 64 grid and the
  volume density sqrt(3) gave a projection of 1 + 0.7 cos(x + 2y) onto its two
  normalized modes with sampled error below 3e-16. Centered differences with
  step 0.0002 gave a maximum residual below 1.4e-7 against eigenvalue 2 for
  cos(x + 2y).
- On the one-point manifold with unit volume, the normalized mode 1 and the
  value 7/3 gave partial sums 0, 7/3, 7/3 at cutoffs 0, 1, 2, with exact
  agreement with the function value once the mode was included.

Not stated here: the second question on vector bundles and its Hodge Laplacian example,
since this statement covers the first, scalar question.
-/

namespace OMA.S_mo_442228

open Bundle MeasureTheory Filter
open scoped BigOperators ContDiff Manifold Topology

abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev SmoothMetric {d : ℕ} (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold 𝓘(ℝ, Coordinates d) ∞ M] :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Coordinates d) ∞ (Coordinates d)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates d) x)

section

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
  [IsManifold 𝓘(ℝ, Coordinates d) ∞ M]

noncomputable def metricMatrix
    (g : SmoothMetric (d := d) M)
    (a : M) (y : Coordinates d) : Matrix (Fin d) (Fin d) ℝ :=
  let chart := chartAt (Coordinates d) a
  let D := mfderiv 𝓘(ℝ, Coordinates d) 𝓘(ℝ, Coordinates d) chart.symm y
  let basis := EuclideanSpace.basisFun (Fin d) ℝ
  fun i j ↦ g.inner (chart.symm y) (D (basis i)) (D (basis j))

noncomputable def volumeDensity
    (g : SmoothMetric (d := d) M)
    (a : M) (y : Coordinates d) : ℝ :=
  Real.sqrt (metricMatrix g a y).det

def IsRiemannianVolume [MeasurableSpace M]
    (g : SmoothMetric (d := d) M)
    (μ : Measure M) : Prop :=
  ∀ a : M,
    let chart := chartAt (Coordinates d) a
    Measure.map chart (μ.restrict chart.source) =
      (volume.withDensity fun y ↦ ENNReal.ofReal (volumeDensity g a y)).restrict chart.target

noncomputable def coordinatePartial (i : Fin d)
    (u : Coordinates d → ℝ) (y : Coordinates d) : ℝ :=
  fderiv ℝ u y (EuclideanSpace.basisFun (Fin d) ℝ i)

noncomputable def laplaceBeltrami
    (g : SmoothMetric (d := d) M)
    (u : M → ℝ) (x : M) : ℝ :=
  let chart := chartAt (Coordinates d) x
  let y := chart x
  let density := volumeDensity g x
  let flux (i : Fin d) (z : Coordinates d) :=
    density z * (∑ j, ((metricMatrix g x z)⁻¹) i j * coordinatePartial j (u ∘ chart.symm) z)
  let divergence := ∑ i, coordinatePartial i (flux i) y
  (-divergence) / density y

noncomputable def partialSum [MeasurableSpace M] {ι : Type*} (μ : Measure M)
    (index : ι ↪ ℕ) (φ : ι → M → ℝ) (f : M → ℝ) (N : ℕ) (x : M) : ℝ :=
  ∑ n ∈ (Finset.range N).preimage index index.injective.injOn,
    (∫ y, f y * φ n y ∂μ) * φ n x

def TendstoSmoothly (u : ℕ → M → ℝ) (f : M → ℝ) : Prop :=
  ∀ (a : M) (k : ℕ) (K : Set (Coordinates d)),
    let chart := chartAt (Coordinates d) a
    IsCompact K → K ⊆ chart.target →
      TendstoUniformlyOn (fun N ↦ iteratedFDeriv ℝ k (u N ∘ chart.symm))
        (iteratedFDeriv ℝ k (f ∘ chart.symm)) atTop K

theorem main :
    ∀ [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M],
    ∀ (g : SmoothMetric (d := d) M)
    (μ : Measure M) (hμ : IsRiemannianVolume g μ)
    {ι : Type*} (index : ι ↪ ℕ)
    (basis : HilbertBasis ι ℝ (Lp ℝ 2 μ)) (φ : ι → M → ℝ)
    (hRep : ∀ n, (basis n : M → ℝ) =ᵐ[μ] φ n)
    (hSmooth : ∀ n, ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞ (φ n))
    (eigenvalue : ι → ℝ) (hEigen : ∀ n x, laplaceBeltrami g (φ n) x = eigenvalue n * φ n x)
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Coordinates d) 𝓘(ℝ, ℝ) ∞ f),
    TendstoSmoothly (d := d) (partialSum μ index φ f) f := by
  sorry

end

end OMA.S_mo_442228
