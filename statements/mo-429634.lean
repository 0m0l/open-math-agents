import Mathlib

/-!
Source: https://mathoverflow.net/questions/429634
Credit: @Kay0k1

Flat square disc in four coordinates. The l1 sum of two square norms gives a polyhedral ball with exact square fibers, collapsing precisely on the rim. No knotted discs or PL classification.
-/

namespace OMA.S_mo_429634

theorem main :
  ∀ x y : ℝ, max |x| |y| ≤ 1 →
    (∀ u v : ℝ, max |x| |y| + max |u| |v| ≤ 1 ↔
      |u| ≤ 1 - max |x| |y| ∧ |v| ≤ 1 - max |x| |y|) ∧
    ((∀ u v : ℝ, max |x| |y| + max |u| |v| ≤ 1 → u = 0 ∧ v = 0) ↔
      max |x| |y| = 1) := by
  sorry

end OMA.S_mo_429634
