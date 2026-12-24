import Mathlib

/-!
Source: https://mathoverflow.net/questions/379665
Credit: @Kay0k1

Straight unobstructed head-on shot for unit balls along the horizontal axis. A clear strip excludes other collisions on both paths. Normal velocity transfer stops the cue strictly before the pocket. No universal separation threshold.
-/

namespace OMA.S_mo_379665

theorem main :
  ∀ (a b p v : ℝ) (S : Set (ℝ × ℝ)), a+2 < b → b < p → 0 < v →
    (∀ w ∈ S, 4 < w.2^2) →
    ∃ T U : ℝ, 0 < T ∧ 0 < U ∧ a+v*T = b-2 ∧ b+v*U = p ∧
      (∀ t : ℝ, 0 ≤ t → t < T → 2 < b-(a+v*t)) ∧
      (∀ t : ℝ, 0 ≤ t → b-2+(v-v)*t < p ∧ 2 ≤ (b+v*t)-(b-2)) ∧
      ∀ w ∈ S, ∀ x : ℝ, 4 < (x-w.1)^2+w.2^2 := by
  sorry

end OMA.S_mo_379665
