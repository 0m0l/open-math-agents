import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Scattering implies the Cazenave–Weissler spacetime bound
Source: https://mathoverflow.net/questions/160233

Yes. Write r=α+2, q=4r/(Nα), a=2rα/(4−(N−2)α), δ=Nα/(2r).
In the stated range 0<δ<1, a>q and 1/a=(α+1)/a−1+δ, with
1<a/(α+1)<∞. Here are the standard linear estimates in the notation
used below. All norms X(T,t) are Lᵃ Lʳ on [T,t] for the actual solution.
They are continuous in t by local H¹ continuity and Sobolev embedding.

* A(T) is the same norm of the free evolution of the scattering state
  on [T,∞). It tends to zero by the homogeneous (q,r) Strichartz
  estimate and the uniform H¹ to Lʳ bound, interpolating in time.
* D(T) is the H¹ difference at time T from that free evolution.
  It tends to zero by scattering. The same linear estimates bound
  the free evolution of this difference by K D(T), independently of T.
* L and R are the free and Duhamel norms after restarting at T.
  For R use Lʳ' to Lʳ dispersion with time kernel |t−s|^(−δ),
  spatial Hölder and the one-dimensional Hardy–Littlewood–Sobolev
  inequality with input exponent a/(α+1) and output a. Extend the
  forcing norm by zero off [T,t]. This yields R ≤ C X^(α+1)
  without any hypothesis of global spacetime integrability.

We prove uniform smallness on every finite tail interval, then a
global bound on X(0,t). Monotone convergence of its ath power is
the definition of the desired finite improper norm.
-/

open Filter Set
open scoped Topology
namespace OMA.S_mo_160233

theorem main : ∀ (α C K : ℝ) (A D : ℝ → ℝ) (X L R : ℝ → ℝ → ℝ),
    0 < α → Tendsto A atTop (𝓝 0) → Tendsto D atTop (𝓝 0) →
    (∀ T ≥ 0, X T T = 0 ∧ ContinuousOn (X T) (Ici T)) →
    (∀ T ≥ 0, ∀ t ≥ T, X T t ≤ L T t + R T t ∧
      L T t ≤ A T + K * D T ∧ R T t ≤ C * X T t ^ (α+1)) →
    (∀ T ≥ 0, ∀ t ≥ T, X 0 t ≤ X 0 T + X T t) →
    (∀ ε > (0:ℝ), ∀ᶠ T in atTop, ∀ t ≥ T, X T t < ε) ∧
    ∃ B : ℝ, ∀ t ≥ 0, X 0 t ≤ B := by
  sorry

end OMA.S_mo_160233
