import Mathlib

/-!
# Differences in tree picture of Q_p, overline{Q_p}, C_p, Omega_p
Source: https://mathoverflow.net/questions/119906

Regard the (unmarked) tree as the closed balls ordered by inclusion. A
point determines the branch of balls containing it. The homogeneity argument
works in any normed additive commutative group, so it applies also when the
ambient valued field is enlarged to a spherical completion.
-/
namespace OMA.S_mo_119906

/-- A single permutation sends one point to another, transports every ball
with its radius unchanged, and preserves and reflects inclusion. -/
def SameBallTreeOrbit (K : Type*) [MetricSpace K] (x y : K) : Prop :=
  ∃ e : K ≃ K, e x = y ∧
    (∀ (c : K) (r : ℝ), e '' Metric.closedBall c r = Metric.closedBall (e c) r) ∧
    (∀ A B : Set K, e '' A ⊆ e '' B ↔ A ⊆ B)

theorem main :
    (∀ (K : Type*) [NormedAddCommGroup K] (x y : K), SameBallTreeOrbit K x y) ∧
    (∀ (p : ℕ) [Fact p.Prime] (x y : PadicComplex p),
      IsAlgebraic (ℚ_[p]) x → ¬ IsAlgebraic (ℚ_[p]) y →
      SameBallTreeOrbit (PadicComplex p) x y) := by
  sorry

end OMA.S_mo_119906
