import Mathlib
namespace OMA.S_mo_350614

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace TimeOrder
variable {Ω : Type} [MeasurableSpace Ω]

/-- The two position factors are sampled at opposite ends of the interval. -/
noncomputable def bracket (P : Measure Ω) (X Y : Ω → ℝ) (h : ℝ) : ℝ :=
  ∫ ω, ((Y ω - X ω) / h * Y ω - X ω * ((Y ω - X ω) / h)) ∂P

/-- Weak velocity data at time t. Only the position test observable is needed
from each mean derivative. The variance has the same derivative from both sides. -/
structure LocalData (P : Measure Ω) (X : ℝ → Ω → ℝ) (t d : ℝ)
    (F B : Ω → ℝ) : Prop where
  sq : ∀ s, MemLp (X s) 2 P
  forward : MemLp F 2 P
  backward : MemLp B 2 P
  rightVar : Tendsto (fun h => (variance (X (t+h)) P - variance (X t) P) / h)
    (𝓝[>] 0) (𝓝 d)
  leftVar : Tendsto (fun h => (variance (X t) P - variance (X (t-h)) P) / h)
    (𝓝[>] 0) (𝓝 d)
  rightTest : Tendsto (fun h => covariance (fun ω => (X (t+h) ω - X t ω) / h) (X t) P)
    (𝓝[>] 0) (𝓝 (covariance F (X t) P))
  leftTest : Tendsto (fun h => covariance (fun ω => (X t ω - X (t-h) ω) / h) (X t) P)
    (𝓝[>] 0) (𝓝 (covariance B (X t) P))

/-- Center the process to remove deterministic drift. -/
noncomputable def centered (P : Measure Ω) (X : Ω → ℝ) : Ω → ℝ :=
  fun ω => X ω - ∫ w, X w ∂P

def Relation (P : Measure Ω) (X : ℝ → Ω → ℝ) (t : ℝ) (F B : Ω → ℝ) : Prop :=
  ∃ r l : ℝ,
    Tendsto (fun h => bracket P (centered P (X t)) (centered P (X (t+h))) h)
      (𝓝[>] 0) (𝓝 r) ∧
    Tendsto (fun h => bracket P (centered P (X (t-h))) (centered P (X t)) h)
      (𝓝[>] 0) (𝓝 l) ∧
    (r+l)/2 = covariance (B - F) (X t) P ∧
    ((r+l)/4)^2 ≤ variance (X t) P * variance (fun ω => (B ω - F ω)/2) P

end TimeOrder

open TimeOrder

/-- An affirmative answer using the time-ordered commutator and the half
difference of backward and forward velocities. Includes the sharp case
for arbitrary processes with linear variance and orthogonal increments
relative to past positions, without Gaussian or independence assumptions. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ X Y : Ω → ℝ, MemLp X 2 P → MemLp Y 2 P → ∀ h : ℝ, 0 < h →
      bracket P X Y h = (∫ ω, (Y ω - X ω)^2 ∂P) / h) ∧
    (∀ W : ℝ≥0 → Ω → ℝ, IsPreBrownianReal W P → ∀ t : ℝ≥0,
      (∀ h : ℝ≥0, 0 < h → (∫ ω, W (t+h) ω - W t ω ∂P) = 0 ∧
        bracket P (W t) (W (t+h)) h = 1) ∧
      Tendsto (fun h : ℝ => bracket P (W t) (W (t+h.toNNReal)) h) (𝓝[>] 0) (𝓝 1)) ∧
    (∀ (X : ℝ → Ω → ℝ) (t d : ℝ) (F B : Ω → ℝ),
      LocalData P X t d F B → Relation P X t F B) ∧
    (∀ (X : ℝ → Ω → ℝ) (a t : ℝ), 0 < a → 0 < t → (∀ s, MemLp (X s) 2 P) →
      (∀ s u, 0 ≤ s → s ≤ u → covariance (X s) (X u) P = a * s) →
      let B := fun ω => X t ω / t
      LocalData P X t a 0 B ∧ Relation P X t 0 B ∧
      Tendsto (fun h => bracket P (centered P (X t)) (centered P (X (t+h))) h)
        (𝓝[>] 0) (𝓝 a) ∧
      Tendsto (fun h => bracket P (centered P (X (t-h))) (centered P (X t)) h)
        (𝓝[>] 0) (𝓝 a) ∧
      0 < (a/2)^2 ∧ variance (X t) P * variance (fun ω => B ω / 2) P = (a/2)^2) := by sorry

end OMA.S_mo_350614
