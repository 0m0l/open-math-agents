import Mathlib

/-!
# A line-section condition does not give Poincare's inequality
Source: https://mathoverflow.net/questions/85401
The asker lists, as a sufficient condition for the Poincare inequality on H^1_0(Omega), that for some
v != 0 the Lebesgue measure of {lambda in R : lambda v in Omega} is finite.  Read literally (one line
through the origin), this is not sufficient: for every d >= 2 the open half space Omega = {x_0 > 0}
and v = e_1 satisfy the condition (the set is empty), yet no constant C satisfies
  int u^2 <= C int |grad u|^2
for all smooth compactly supported u in Omega (these are dense in H^1_0, so this is exactly failure of the
Poincare inequality on H^1_0(Omega)).  The statement below says: there is an open Omega and v != 0 with
finite line measure for which the inequality fails.
-/

namespace OMA.S_mo_85401

open MeasureTheory

theorem main : ∀ d : ℕ, 2 ≤ d →
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
      IsOpen Ω ∧ v ≠ 0 ∧ volume {l : ℝ | l • v ∈ Ω} < ⊤ ∧
      ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → HasCompactSupport u →
        tsupport u ⊆ Ω →
        ∫ x, u x ^ 2 ≤ C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  sorry

end OMA.S_mo_85401
