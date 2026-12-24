import Mathlib
namespace OMA.S_mo_445592

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

noncomputable def tubeLaw (L : Set ℂ) (r : ℝ) : Measure ℂ :=
  (volume (cthickening r L))⁻¹ • volume.restrict (cthickening r L)

def filled (c : ℂ) : Set ℂ :=
  {z : ℂ | ¬ Tendsto (fun n : ℕ => ‖(fun w : ℂ => w ^ 2 + c)^[n] z‖) atTop atTop}

def julia (c : ℂ) := frontier (filled c)

/-- Its liminf is a constant times the lower d-dimensional
Minkowski content along the given radii. -/
noncomputable def cost (K : Set ℂ) (d : ℝ) (r : ℝ) : ℝ≥0∞ :=
  volume (cthickening r K) * ((ENNReal.ofReal (4*r)) ^ d / volume (ball (0 : ℂ) r))

/-- A countable perturbation can force singularity in general.
For the unmodified quadratic Julia set every limit splits opposite
regions in the same proportions as Hausdorff measure. Finite lower
tube content along the sequence also gives quantitative domination. -/
theorem main : (∀ (K : Set ℂ) (d : ℝ), IsCompact K →
    dimH K = ENNReal.ofReal d → 1 < d → d < 2 →
    ∃ L : Set ℂ, IsCompact L ∧ K ⊆ L ∧ (L \ K).Countable ∧
      dimH L = dimH K ∧
      (Measure.hausdorffMeasure d).restrict L = (Measure.hausdorffMeasure d).restrict K ∧
      (Measure.dirac (0 : ℂ)).MutuallySingular ((Measure.hausdorffMeasure d).restrict L) ∧
      ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∃ h : ∀ n, IsProbabilityMeasure (tubeLaw L (ε n)),
          Tendsto (β := ProbabilityMeasure ℂ) (fun n => (⟨tubeLaw L (ε n), h n⟩ : ProbabilityMeasure ℂ)) atTop
            (𝓝 (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℂ))) ∧
    ∀ (c : ℂ) (d : ℝ), 0 ∈ filled c → dimH (julia c) = ENNReal.ofReal d →
    1 < d → d < 2 → ∀ (ε : ℕ → ℝ), (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
    ∀ (h : ∀ n, IsProbabilityMeasure (tubeLaw (julia c) (ε n))) (μ : ProbabilityMeasure ℂ),
    Tendsto (β := ProbabilityMeasure ℂ) (fun n => (⟨tubeLaw (julia c) (ε n), h n⟩ : ProbabilityMeasure ℂ)) atTop (𝓝 μ) →
    let H := (Measure.hausdorffMeasure d).restrict (julia c)
    let C := liminf (fun n => cost (julia c) d (ε n)) atTop
    (μ : Measure ℂ) (julia c) = 1 ∧
    (∀ A : Set ℂ, MeasurableSet A → Disjoint A ((fun x : ℂ => -x) ⁻¹' A) →
      (μ : Measure ℂ) A * H (A ∪ ((fun x : ℂ => -x) ⁻¹' A)) =
      H A * (μ : Measure ℂ) (A ∪ ((fun x : ℂ => -x) ⁻¹' A))) ∧
    (C ≠ ∞ → H ≤ C • (μ : Measure ℂ)) := by sorry

end OMA.S_mo_445592
