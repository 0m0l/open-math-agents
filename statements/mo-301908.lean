import Mathlib
/-! # Two-atom Wasserstein tangents have no simplex velocity
https://mathoverflow.net/questions/301908 -/
namespace OMA.S_mo_301908
/-- An ordered two-point probability law on the complete line. -/
structure Law where
  a : ℝ
  b : ℝ
  p : ℝ
  ordered : a < b
  pos : 0 < p
  ltOne : p < 1
/-- Squared transport cost bound, using a two-by-two coupling. -/
def CostLE (x y : Law) (r : ℝ) : Prop :=
  ∃ u v w z : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧
    u+v=x.p ∧ w+z=1-x.p ∧ u+w=y.p ∧ v+z=1-y.p ∧
    u*(x.a-y.a)^2 + v*(x.a-y.b)^2 + w*(x.b-y.a)^2 + z*(x.b-y.b)^2 ≤ r
open Filter Topology
/-- In the proposed configuration/simplex coordinates even the pure unit simplex tangent cannot be realized at any law by a curve of bounded Wasserstein speed. -/
theorem main : ∀ x : Law, ¬ ∃ c : ℝ → Law, c 0 = x ∧
    ContinuousAt (fun t => (c t).a) 0 ∧ ContinuousAt (fun t => (c t).b) 0 ∧
    HasDerivAt (fun t => (c t).p) 1 0 ∧
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), CostLE x (c t) (K*t^2) := by sorry
end OMA.S_mo_301908
