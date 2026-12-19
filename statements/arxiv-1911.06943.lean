import Mathlib

/-!
# The overlap gap conjecture for the continuous cube in the pure p-spin model

Source: D. Gamarnik and A. Jagannath, “The overlap gap property and approximate message passing
algorithms for p-spin models,” Ann. Probab. 49 (2021), Definition 3.1 and Conjecture 3.2.
https://arxiv.org/abs/1911.06943

Credit: @remuonageru (AI-assisted formalization).

The infimum in Definition 3.1 is over the continuous cube. The random variable η_N in the
second assertion is instead the normalized minimum over binary spins, as in equation (2).
The independent-disorder assertion uses the same δ in the energy threshold and overlap
bound, as printed in Conjecture 3.2. This quantifier matters: for δ = 1/2, a binary ground
state of (A + B)/√2 has normalized energies tending in probability to η*/√2 under both A and
B, where η* < 0 is the limit in (2.3). It meets both printed thresholds and has self-overlap
N. This observation affects the second assertion; the first assertion is the authors' cube
overlap-gap question.
-/

namespace OMA.S_arxiv_1911_06943

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

abbrev Spin (N : ℕ) := Fin N → ℝ
abbrev Tensor (N p : ℕ) := (Fin p → Fin N) → ℝ

def cube (N : ℕ) : Set (Spin N) := {u | ∀ i, u i ∈ Set.Icc (-1) 1}

def binaryCube (N : ℕ) : Set (Spin N) := {u | ∀ i, u i = -1 ∨ u i = 1}

/-- The ordered tensor entries are independent centered normal variables of variance N^{1-p}. -/
noncomputable def tensorLaw (N p : ℕ) : Measure (Tensor N p) :=
  Measure.pi fun _ => gaussianReal 0 ((N : ℝ≥0) ^ (p - 1))⁻¹

def energy {N p : ℕ} (A : Tensor N p) (u : Spin N) : ℝ :=
  ∑ i : Fin p → Fin N, A i * ∏ j : Fin p, u (i j)

noncomputable def minimumEnergy {N p : ℕ} (A : Tensor N p) (S : Set (Spin N)) : ℝ :=
  sInf (energy A '' S) / N

noncomputable def interpolate {N p : ℕ} (A B : Tensor N p) (t : ℝ) : Tensor N p :=
  fun i => Real.sqrt (1 - t) * A i + Real.sqrt t * B i

def dot {N : ℕ} (u v : Spin N) : ℝ := ∑ i, u i * v i

/-- Euclidean normalization as in (3.1). -/
noncomputable def overlap {N : ℕ} (u v : Spin N) : ℝ :=
  |dot u v| / (Real.sqrt (dot u u) * Real.sqrt (dot v v))

def gapEvent (N p : ℕ) (μ ν₁ ν₂ : ℝ) : Set (Tensor N p × Tensor N p) :=
  {w | ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    ∀ u ∈ cube N, ∀ v ∈ cube N,
      energy (interpolate w.1 w.2 t) u / N ≤ minimumEnergy (interpolate w.1 w.2 t) (cube N) + μ →
      energy (interpolate w.1 w.2 s) v / N ≤ minimumEnergy (interpolate w.1 w.2 s) (cube N) + μ →
      overlap u v ∈ Set.Icc 0 ν₁ ∪ Set.Icc ν₂ 1}

noncomputable def meanGroundEnergy (N p : ℕ) : ℝ :=
  ∫ A, minimumEnergy A (binaryCube N) ∂tensorLaw N p

def decorrelationEvent (N p : ℕ) (δ : ℝ) : Set (Tensor N p × Tensor N p) :=
  {w | ∀ u ∈ cube N, ∀ v ∈ cube N,
    energy w.1 u / N ≤ (1 - δ) * meanGroundEnergy N p →
    energy w.2 v / N ≤ (1 - δ) * meanGroundEnergy N p →
    |dot u v| ≤ δ * N}

/-- The probability is taken over two independent draws of the disorder tensor. -/
def exponentiallyLikely (p : ℕ) (events : (N : ℕ) → Set (Tensor N p × Tensor N p)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in atTop,
    1 - Real.exp (-c * N) ≤ ((tensorLaw N p).prod (tensorLaw N p) (events N)).toReal

theorem main : ∀ p : ℕ, Even p → 4 ≤ p →
    (∃ μ ν₁ ν₂ : ℝ, 0 < μ ∧ 0 < ν₁ ∧ ν₁ < ν₂ ∧ ν₂ < 1 ∧
      exponentiallyLikely p (fun N => gapEvent N p μ ν₁ ν₂)) ∧
    (∀ δ : ℝ, 0 < δ → exponentiallyLikely p (fun N => decorrelationEvent N p δ)) := by
  sorry

end OMA.S_arxiv_1911_06943
