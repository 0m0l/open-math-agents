import Mathlib

/-!
# A domain of an incomplete flow is not determined by the uniform-time condition alone
Source: https://mathoverflow.net/questions/173567

The asker notes that if the flow domain U of a vector field contains a uniform strip
M x (-eps, eps) then U = M x R, and asks how the possible domains of incomplete flows can be
characterised, in particular whether failure of this condition is the only restriction on an
open set U containing M x {0}.

Here M = R. For a vector field f on R, a point (x, t) lies in the maximal flow domain when some
solution gamma of gamma' = f(gamma) with gamma 0 = x exists on an open interval containing 0 and t.
We take the open set
  U0 = { (x, t) | 0 < x or |t| < 1 / (1 - x) },
which contains R x {0}, has an interval containing 0 as each fibre, is symmetric in time,
is not all of R x R, and contains no uniform strip R x (-eps, eps) (as x -> -infinity the
fibre shrinks to (-0, 0)). We prove: no smooth vector field on R has U0 as its flow domain.
So failure of the uniform-strip condition is not the only constraint on a domain of a flow:
the domain must also be compatible with the flow's invariance (points reached from a point
with a long lifetime inherit that lifetime).
-/

namespace OMA.S_mo_173567

/-- `(x, t)` is in the maximal flow domain of `f`: there is a solution of `y' = f y` with
`y 0 = x` on an open interval around `0` that contains `t`. -/
def InFlowDomain (f : ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ a < t ∧ t < b ∧
    ∃ γ : ℝ → ℝ, γ 0 = x ∧ ∀ s ∈ Set.Ioo a b, HasDerivAt γ (f (γ s)) s

theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
    ¬ (∀ x t : ℝ, InFlowDomain f x t ↔ (0 < x ∨ |t| < 1 / (1 - x))) := by
  sorry

end OMA.S_mo_173567
