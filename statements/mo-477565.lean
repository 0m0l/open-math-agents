import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sobolev embeddings of integer and fractional order on a closed manifold

Source: https://mathoverflow.net/questions/477565
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Use a finite smooth partition of unity subordinate to coordinate charts.
The positive smooth chart densities include Riemannian volume. The
integer-order part uses weak derivatives and includes p=1. The
fractional-order part uses Bessel potentials for the usual range
1<p<∞. The conclusion is the finite-q embedding for sp<d and a bounded
continuous representative for sp>d.
-/

namespace OMA.S_mo_477565

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Manifold

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasSmoothVolume {d : ℕ} {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    [ChartedSpace (Space d) M] (μ : Measure M) : Prop :=
  ∀ e : atlas (Space d) M, ∃ w : Space d → ℝ,
    ContDiffOn ℝ ∞ w e.val.target ∧ (∀ x ∈ e.val.target, 0 < w x) ∧
    ∀ A : Set M, MeasurableSet A → A ⊆ e.val.source →
      μ A = ∫⁻ y in e.val '' A, ENNReal.ofReal (w y)

def localize {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (Space d)) (χ u : M → ℝ) : Space d → ℝ :=
  e.target.indicator (fun y => χ (e.symm y) * u (e.symm y))

def HasIntegerOrder {d : ℕ} (p : ℝ) (k : ℕ) (v : Space d → ℝ) : Prop :=
  MemLp v (ENNReal.ofReal p) volume ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ a : Fin j → Fin d, ∃ g : Space d → ℝ,
      MemLp g (ENNReal.ofReal p) volume ∧
      ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, v x * iteratedFDeriv ℝ j φ x (fun i => EuclideanSpace.single (a i) 1)) =
          (-1 : ℝ) ^ j * ∫ x, g x * φ x

def besselKernel {d : ℕ} (s : ℝ) (x : Space d) : ℝ :=
  (1 / Real.Gamma (s / 2)) *
    ∫ t in Ioi (0 : ℝ), t ^ (s / 2 - 1) * Real.exp (-t) *
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

def HasBesselOrder {d : ℕ} (p s : ℝ) (v : Space d → ℝ) : Prop :=
  ∃ g : Space d → ℝ, MemLp g (ENNReal.ofReal p) volume ∧
    v =ᵐ[volume] fun x => ∫ y, besselKernel s (x - y) * g y

def EmbeddingConclusion {M : Type} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) (d : ℕ) (p s : ℝ) (u : M → ℝ) : Prop :=
  (s * p < (d : ℝ) →
    MemLp u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - s * p))) μ) ∧
  ((d : ℝ) < s * p → ∃ v : M → ℝ,
    Continuous v ∧ v =ᵐ[μ] u ∧ MemLp v ∞ μ)

theorem main :
    ∀ (d : ℕ), 0 < d →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [CompactSpace M] [ChartedSpace (Space d) M] [IsManifold (𝓘(ℝ, Space d)) ∞ M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M),
        HasSmoothVolume (d := d) μ →
        ∀ (l : ℕ) (e : Fin l → atlas (Space d) M) (χ : Fin l → M → ℝ),
          (∀ i, ContMDiff (𝓘(ℝ, Space d)) (𝓘(ℝ, ℝ)) ∞ (χ i) ∧
            (∀ x, 0 ≤ χ i x) ∧ tsupport (χ i) ⊆ (e i).val.source) →
          (∀ x, ∑ i, χ i x = 1) →
          (∀ (p : ℝ) (k : ℕ) (u : M → ℝ), 1 ≤ p →
            (∀ i, HasIntegerOrder p k (localize (e i).val (χ i) u)) →
            EmbeddingConclusion μ d p k u) ∧
          (∀ (p s : ℝ) (u : M → ℝ), 1 < p → 0 < s →
            (∀ i, HasBesselOrder p s (localize (e i).val (χ i) u)) →
            EmbeddingConclusion μ d p s u) := by
  sorry

end

end OMA.S_mo_477565
