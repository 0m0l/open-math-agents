import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Field

/-!
# Generator under a frozen Euler clock
Source: https://mathoverflow.net/questions/150851

Keep the original time, the current position and the value at the last
grid point as state. At a grid point use the newly frozen value for the
right generator. Until the next grid point (δ units of physical time away)
the clock increment C(s) is exactly v*s with v = σ(frozen)² > 0.
The transition expectation F(s) of any test function of this enlarged
state is consequently evaluated at the deterministic inverse clock, locally.
The result is pointwise in the current state and applies on every cell.

For a spatial test g, the ordinary frozen generator input is
f(frozen) g'(x) + v g''(x)/2. The formula below divides it by v.
If time is an argument of the test, its time derivative is also divided
by v. No Markov property for the position coordinate alone is required.
-/

open Filter Set Topology

namespace OMA.S_mo_150851

noncomputable def inverseClock (C : ℝ → ℝ) (h : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ h < C s}

theorem main : ∀ (C F : ℝ → ℝ) (δ v L : ℝ), 0 < δ → 0 < v →
    (∀ s ∈ Icc 0 δ, C s = v*s) →
    Tendsto (fun s => (F s - F 0) / s) (𝓝[>] 0) (𝓝 L) →
    (∀ h ∈ Ico 0 (v*δ), inverseClock C h = h / v) ∧
    Tendsto (fun h => (F (inverseClock C h) - F (inverseClock C 0)) / h)
      (𝓝[>] 0) (𝓝 (L / v)) := by
  sorry

end OMA.S_mo_150851
