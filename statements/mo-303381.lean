import Mathlib

/- Source: https://mathoverflow.net/questions/303381
   For a compact Lie group the normalized Hilbert–Schmidt norm of each
   Fourier block decays with exponent α for an α-Hölder function, using
   the orbit-map Lipschitz frequency in the question. Adding one to the
   frequency includes the trivial representation. The metric is
   bi-invariant and locally comparable to smooth coordinates.
   See also https://arxiv.org/abs/1702.05731 for the Fourier-tail theorem. -/

namespace OMA.S_mo_303381

open MeasureTheory
open scoped Manifold ContDiff Matrix BigOperators

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

noncomputable def vecNorm {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖^2)

noncomputable def frequency {G : Type} [Group G] [MetricSpace G]
    {d : ℕ} (ρ : G →* Mat d) : ℝ :=
  sInf {L | 0 ≤ L ∧ ∃ v : Fin d → ℂ, vecNorm v = 1 ∧
    ∀ g h : G, vecNorm ((ρ g).mulVec v - (ρ h).mulVec v) ≤ L * dist g h}

noncomputable def coefficient {G : Type} [Group G] [MeasurableSpace G]
    {d : ℕ} (μ : Measure G) (ρ : G →* Mat d) (f : G → ℂ) (i j : Fin d) : ℂ :=
  ∫ g, f g * star (ρ g j i) ∂μ

noncomputable def blockNorm {G : Type} [Group G] [MeasurableSpace G]
    {d : ℕ} (μ : Measure G) (ρ : G →* Mat d) (f : G → ℂ) : ℝ :=
  Real.sqrt (d * ∑ i, ∑ j, ‖coefficient μ ρ f i j‖^2)

def irreducible {G : Type} [Group G] {d : ℕ} (ρ : G →* Mat d) : Prop :=
  ∀ V : Submodule ℂ (Fin d → ℂ),
    (∀ g : G, ∀ v ∈ V, (ρ g).mulVec v ∈ V) → V = ⊥ ∨ V = ⊤

theorem main :
    ∀ (n : ℕ) (G : Type) [Group G] [MetricSpace G] [CompactSpace G]
      [ChartedSpace (Model n) G] [LieGroup 𝓘(ℝ, Model n) ∞ G]
      [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ],
      (∀ a b g : G, dist (g*a) (g*b) = dist a b ∧ dist (a*g) (b*g) = dist a b) →
      (∃ r K : ℝ, 0 < r ∧ 1 ≤ K ∧ Metric.ball (1 : G) r ⊆ (chartAt (Model n) (1 : G)).source ∧
        ∀ g ∈ Metric.ball (1 : G) r, ∀ h ∈ Metric.ball (1 : G) r,
          K⁻¹ * dist g h ≤ dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ∧
          dist (chartAt (Model n) (1 : G) g) (chartAt (Model n) (1 : G) h) ≤ K * dist g h) →
      ∀ α : ℝ, 0 < α → α ≤ 1 →
        ∃ C : ℝ, 0 < C ∧
        ∀ (d : ℕ) (ρ : G →* Mat d) (f : G → ℂ) (H : ℝ),
          0 < d → irreducible ρ → (∀ g, (ρ g)ᴴ * ρ g = 1) →
          (∀ i j, ContMDiff 𝓘(ℝ, Model n) 𝓘(ℝ, ℂ) ∞ (fun g => ρ g i j)) →
          Continuous f → 0 ≤ H →
          (∀ g h, ‖f g - f h‖ ≤ H * (dist g h)^α) →
          blockNorm μ ρ f ≤ C * (Real.sqrt (∫ g, ‖f g‖^2 ∂μ) + H) /
            (1 + frequency ρ)^α := by
  sorry

end OMA.S_mo_303381
