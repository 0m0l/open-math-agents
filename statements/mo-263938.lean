import Mathlib

/-!
# Pseudolocality outside geometric parabolic equations

An answer to the main question in https://mathoverflow.net/questions/263938.
In each positive dimension the uniformly parabolic, non-geometric scalar equation
`u_t = Δu - 2u |∇u|² / (1 + u²)` satisfies both properties. The first
conclusion gives exterior-independent short-time control on the smaller
Euclidean ball for every existing classical solution. The time condition is
`t ≤ R²/(16n)` when `n > 0`. The second gives a global solution with nonzero
initial data vanishing on a full open ball and strictly positive values at
every point for every positive time. The data are continuous at time zero and
the equation holds on the positive-time domain. These are existence and
quantitative control results for a concrete equation in every positive
dimension, as sought in the main question.
-/

open scoped BigOperators Topology
open Set

namespace OMA.S_mo_263938

noncomputable section

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

def coordinateLine {n : ℕ} (x : Point n) (i : Fin n) (s : ℝ) : Point n :=
  x + s • EuclideanSpace.single i (1 : ℝ)

def slice {n : ℕ} (u : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) (i : Fin n) : ℝ → ℝ :=
  fun s => u t (coordinateLine x i s)

def spatialD {n : ℕ} (u : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) (i : Fin n) : ℝ :=
  deriv (slice u t x i) 0

def laplacian {n : ℕ} (u : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) : ℝ :=
  ∑ i : Fin n, deriv (deriv (slice u t x i)) 0

def gradientNormSq {n : ℕ} (u : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) : ℝ :=
  ∑ i : Fin n, spatialD u t x i ^ 2

def RegularAt {n : ℕ} (u : ℝ → Point n → ℝ) (t : ℝ) (x : Point n) : Prop :=
  DifferentiableAt ℝ (fun s => u s x) t ∧
    ∀ i : Fin n, Differentiable ℝ (slice u t x i) ∧
      DifferentiableAt ℝ (deriv (slice u t x i)) 0

def Solves {n : ℕ} (u : ℝ → Point n → ℝ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Ico 0 T ×ˢ univ) ∧
    ∀ t ∈ Ioo 0 T, ∀ x, RegularAt u t x ∧
      deriv (fun s => u s x) t = laplacian u t x -
        (2 * u t x / (1 + u t x ^ 2)) * gradientNormSq u t x

theorem main :
    (∀ (n : ℕ) (u : ℝ → Point n → ℝ) (T : ℝ), Solves u T →
      ∀ (x₀ x : Point n) (R K t : ℝ), 0 < R → 0 ≤ K → t ∈ Ioo 0 T →
        x ∈ Metric.ball x₀ (R / 2) → 16 * (n : ℝ) * t ≤ R ^ 2 →
        (∀ y ∈ Metric.ball x₀ R, |u 0 y| ≤ K) →
        |u t x| ≤ Real.tan ((Real.arctan K + Real.pi / 2) / 2)) ∧
    (∀ n : ℕ, 0 < n → ∃ u : ℝ → Point n → ℝ,
      (∀ T : ℝ, 0 < T → Solves u T) ∧
      (∀ x ∈ Metric.ball (0 : Point n) 1, u 0 x = 0) ∧
      (∃ y, 0 < u 0 y) ∧
      (∀ t : ℝ, 0 < t → ∀ x, 0 < u t x)) := by sorry

end

end OMA.S_mo_263938
