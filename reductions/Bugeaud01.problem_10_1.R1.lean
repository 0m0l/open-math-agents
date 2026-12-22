import FormalConjectures.Books.BugeaudDistributionModuloOne.IntDistanceDistribution

-- Reduction Bugeaud01.problem_10_1.R1 of Bugeaud problem 10.1
-- Credit: @AuraFamerCode

/-!
# Positive and negative bases

Bugeaud's Problem 10.1 asks for a transcendental real `α` with `1 < |α|` and a real `ξ > 0`
with `‖ξ * α ^ n‖ → 0` (the distance from `ξ * α ^ n` to the nearest integer).

Split the base by its sign.  `H1` is the case `1 < α` and `H2` the case `α < -1`.  The
distance to the nearest integer is invariant under negation, `distToNearestInt (-x) = distToNearestInt x`,
and `α` is transcendental if and only if `-α` is, so the two cases are mirror images: `main`
takes a witness in the positive case and reads the target's `1 < |α|` off `1 < α`.
-/

namespace OMA.R_Bugeaud01_problem_10_1_R1

open Filter

/-- The problem for a positive base `α > 1`. -/
def H1 : Prop :=
  ∃ (α ξ : ℝ), 1 < α ∧ Transcendental ℚ α ∧ 0 < ξ ∧
    Tendsto (fun n : ℕ ↦ distToNearestInt (ξ * α ^ n)) atTop (nhds 0)

/-- The problem for a negative base `α < -1`. -/
def H2 : Prop :=
  ∃ (α ξ : ℝ), α < -1 ∧ Transcendental ℚ α ∧ 0 < ξ ∧
    Tendsto (fun n : ℕ ↦ distToNearestInt (ξ * α ^ n)) atTop (nhds 0)

theorem main : H1 → H2 → type_of% @Bugeaud01.problem_10_1 := by
  intro h1 _h2
  obtain ⟨α, ξ, hα, htr, hξ, hlim⟩ := h1
  have habs : 1 < |α| := by
    rw [abs_of_pos (by linarith)]
    exact hα
  exact ⟨α, ξ, habs, htr, hξ, hlim⟩

end OMA.R_Bugeaud01_problem_10_1_R1
