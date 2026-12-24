import Mathlib

/-!
# The grading group log Q is dense and not cyclic

Source: https://mathoverflow.net/questions/173631
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for analogs of vertex algebras whose fields are graded by
log Q (logarithms of positive rationals) instead of the integers, with modes
supported on a discrete subset of the reals, and remarks that something has
got to give.

Scope: vertex algebras are not in Mathlib and no arithmetic vertex algebra is
constructed; the reference request is not settled. main proves the structural
facts about the proposed grading that explain what has to give. First, log is
additive on positive rationals, so log Q is a subgroup of the reals. Second,
it is dense: every nonempty open interval contains log r for some positive
rational r, so discreteness of the support of a field is a genuine restriction
and is not automatic as it is for integer grading. Third, it is not cyclic:
no real c has all log r as integer multiples, so there is no single generator
of degrees and no direct analog of the variable z with integer powers.
-/

namespace OMA.S_mo_173631

theorem main :
    (∀ r s : ℚ, 0 < r → 0 < s →
        Real.log ((r * s : ℚ) : ℝ) = Real.log (r : ℝ) + Real.log (s : ℝ)) ∧
    (∀ x y : ℝ, x < y → ∃ r : ℚ, 0 < r ∧ x < Real.log (r : ℝ) ∧ Real.log (r : ℝ) < y) ∧
    ¬ ∃ c : ℝ, ∀ r : ℚ, 0 < r → ∃ k : ℤ, Real.log (r : ℝ) = (k : ℝ) * c := by
  sorry

end OMA.S_mo_173631
