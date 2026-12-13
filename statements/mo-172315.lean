import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small centered rectangles in a Gaussian Hilbert ball

Source: https://mathoverflow.net/questions/172315

The basis coordinates are represented as a real sequence. Their finite-dimensional laws specify
the Gaussian measure with covariance eigenvalues 1, 2^(-α), 3^(-α), ... . Bounds on all partial
sums express the squared Hilbert norm, including for sequences outside ℓ².
-/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OMA.S_mo_172315
noncomputable section

abbrev Coordinates := ℕ → ℝ

def GaussianCoordinates (α : ℝ) (μ : Measure Coordinates) : Prop :=
  ∀ n : ℕ, μ.map (fun x : Coordinates => fun i : Fin n => x i.val) =
    Measure.pi (fun i : Fin n => gaussianReal 0
      (Real.toNNReal ((((i.val+1:ℕ):ℝ))^(-α))))

def Budget (k : ℝ) (r : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ r j) ∧ ∀ n : ℕ, ∑ j ∈ Finset.range n, (r j)^2 ≤ k^2

def box (r : ℕ → ℝ) : Set Coordinates := {x | ∀ j, |x j| ≤ r j}

def ball (k : ℝ) : Set Coordinates :=
  {x | ∃ b : ℝ, b < k^2 ∧ ∀ n : ℕ, ∑ j ∈ Finset.range n, (x j)^2 ≤ b}

def best (μ : Measure Coordinates) (k : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ r : ℕ → ℝ, Budget k r ∧ p = μ.real (box r)}

/-- The largest rectangle probability has an exponential lower bound, while the fraction of the
open ball it can capture decays exponentially on the same small-radius scale. -/
theorem main : ∀ (α : ℝ) (hα : 1<α) (μ : Measure Coordinates) [IsProbabilityMeasure μ],
    GaussianCoordinates α μ →
    ∃ C c k₀ : ℝ, 0<C ∧ 0<c ∧ 0<k₀ ∧ ∀ k : ℝ, 0<k → k≤k₀ →
      Real.exp (-C * k^(-(2/(α-1)))) ≤ best μ k ∧
      best μ k ≤ Real.exp (-c * k^(-(2/(α-1)))) * μ.real (ball k) := by
  sorry

end
end OMA.S_mo_172315
