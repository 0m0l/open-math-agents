import Mathlib

/-!
Source: https://mathoverflow.net/questions/149917
Credit: @Kay0k1

Explicit two-slot join model for the additive real group on a trivial bundle over the line. For bounded coefficient A, weights (1+A)/2 and (1-A)/2 and lifts t+x,t-x are equivariant and their weighted differential is dt+A dx. This verifies the pullback formula on tangent lines, not general BG topology.
-/

namespace OMA.S_mo_149917

theorem main :
  ∀ (A : ℝ → ℝ), (∀ x, |A x| ≤ 1) → ∀ x t u v g : ℝ,
    let w := (1+A x)/2
    0 ≤ w ∧ w ≤ 1 ∧ (t+g+x,t+g-x) = (t+x+g,t-x+g) ∧
    w * deriv (fun s : ℝ => (t+s*v)+(x+s*u)) 0 +
    (1-w) * deriv (fun s : ℝ => (t+s*v)-(x+s*u)) 0 = v+A x*u := by
  sorry

end OMA.S_mo_149917
