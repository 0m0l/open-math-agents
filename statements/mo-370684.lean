import Mathlib

/-!
# Coordinate balls in the proof of Tian's alpha estimate

Source: https://mathoverflow.net/questions/370684
The question asks why the cover in the proof of Theorem 3.10 of
https://arxiv.org/abs/1807.00928 needs geodesic balls, and where their properties
are used. The answer in the comments is that sufficiently small charts suffice.

Here is the replacement in that proof. Cover the compact manifold by the inverse
images of Euclidean balls of radius (r_j) in complex charts, with the concentric
balls of radius (5r_j) still in the corresponding charts. The preceding Green
estimate gives a uniform bound for the integral of the negative of a normalized
potential. Given that bound and the local Hörmander estimate (Corollary 3.20,
with radius ratio (1/2) and rescaled bounds), the same uniform exponential
estimate follows for this chart cover. The local Kähler facts used as inputs
are a bounded local potential, plurisubharmonicity after adding it, positive
volume on the inner chart ball, and an upper bound on the coordinate volume
density. The conclusion and the covering argument require no manifold metric.
-/

namespace OMA.S_mo_370684

open Set MeasureTheory
open scoped ENNReal NNReal Laplacian

abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)

def SmoothPSHOn {n : ℕ} (f : Coordinates n → ℝ) (s : Set (Coordinates n)) : Prop :=
  ContDiffOn ℝ ((⊤ : ENat) : WithTop ENat) f s ∧
    ∀ z ∈ s, ∀ v : Coordinates n, 0 ≤ (Δ (fun w : ℂ => f (z + w • v))) 0

/-- Corollary 3.20, rescaled to a lower bound at the center and an upper bound on the ball. -/
def LocalEstimate (n : ℕ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ L B : ℝ,
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0,
      ∀ (z : Coordinates n) (f : Coordinates n → ℝ),
        SmoothPSHOn f (Metric.ball z R) → -L ≤ f z →
        (∀ w ∈ Metric.ball z R, f w ≤ B) →
        (∫⁻ w in Metric.ball z (R / 2), ENNReal.ofReal (Real.exp (-a * f w))) ≤ C

noncomputable def chartCoord {M : Type} [TopologicalSpace M] {n : ℕ}
    (e : OpenPartialHomeomorph M (Coordinates n)) : M → Coordinates n := by
  classical
  exact e.source.piecewise e (fun _ => 0)

noncomputable def chartPotential {M : Type} [TopologicalSpace M] {n : ℕ}
    (e : OpenPartialHomeomorph M (Coordinates n))
    (ψ : Coordinates n → ℝ) (φ : M → ℝ) : Coordinates n → ℝ := by
  classical
  exact e.target.piecewise (fun w => φ (e.symm w) + ψ w) (fun _ => 0)

def innerPatch {M : Type} [TopologicalSpace M] {n : ℕ}
    (e : OpenPartialHomeomorph M (Coordinates n)) (z : Coordinates n) (r : ℝ) : Set M :=
  e.source ∩ e ⁻¹' Metric.ball z r

structure ChartPatch (M : Type) [TopologicalSpace M] [MeasurableSpace M]
    (n : ℕ) (μ : Measure M) where
  chart : OpenPartialHomeomorph M (Coordinates n)
  center : Coordinates n
  radius : ℝ
  radius_pos : 0 < radius
  large_ball : Metric.ball center (5 * radius) ⊆ chart.target
  potential : Coordinates n → ℝ
  potential_cont : ContinuousOn potential chart.target
  potential_bound : ℝ≥0
  abs_potential_le : ∀ w ∈ Metric.ball center (5 * radius), |potential w| ≤ potential_bound
  mass_pos : 0 < μ (innerPatch chart center radius)
  density_bound : ℝ≥0
  map_le : Measure.map (chartCoord chart) (μ.restrict (innerPatch chart center radius)) ≤
    (density_bound : ℝ≥0∞) • volume.restrict (Metric.ball center radius)

abbrev ChartPatch.domain {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    {n : ℕ} {μ : Measure M} (P : ChartPatch M n μ) : Set M :=
  innerPatch P.chart P.center P.radius

theorem main : ∀
    (n : ℕ) (hn : 0 < n) (hlocal : LocalEstimate n)
    (M : Type) [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    (ι : Type) (P : ι → ChartPatch M n μ) (hcover : (⋃ j, (P j).domain) = univ)
    (A : ℝ≥0) (potentials : Set (M → ℝ))
    (hcont : ∀ φ ∈ potentials, Continuous φ)
    (hnonpos : ∀ φ ∈ potentials, ∀ x, φ x ≤ 0)
    (hneg : ∀ φ ∈ potentials, (∫⁻ x, ENNReal.ofReal (-φ x) ∂μ) ≤ A)
    (hpsh : ∀ φ ∈ potentials, ∀ j,
      SmoothPSHOn (chartPotential (P j).chart (P j).potential φ)
        (Metric.ball (P j).center (5 * (P j).radius))),
    ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ≥0,
      ∀ φ ∈ potentials, (∫⁻ x, ENNReal.ofReal (Real.exp (-a * φ x)) ∂μ) ≤ C := by
  sorry

end OMA.S_mo_370684
