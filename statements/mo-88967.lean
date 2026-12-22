import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Is there a method to differentiate between the following types of transcendental numbers?

Source: https://mathoverflow.net/questions/88967

The question asks for a mathematical distinction between two classes of transcendental numbers.
Type I requires every nonzero algebraic exponent to give a transcendental power. Type II requires
some nonzero algebraic exponent to give an algebraic power.

The statement gives an exact criterion in terms of a fixed set of algebraic multiples of
logarithms of nonzero algebraic numbers. It also gives a cardinality distinction. All but
countably many complex numbers have type I. For complex powers, the branch set `{0}` specifies
principal values, and `Set.univ` specifies all values. The criterion holds for every nonempty
set of branch indices, every transcendental complex base, and arbitrary complex algebraic
exponents.
-/

namespace OMA.S_mo_88967

/-- The logarithm with branch index `k` at a nonzero complex number. -/
noncomputable def logBranch (z : ℂ) (k : ℤ) : ℂ :=
  Complex.log z + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

/-- Every allowed power with a nonzero algebraic exponent is transcendental. -/
def IsTypeI (branches : Set ℤ) (z : ℂ) : Prop :=
  Transcendental ℚ z ∧ ∀ k ∈ branches, ∀ b : ℂ, b ≠ 0 → IsAlgebraic ℚ b →
    Transcendental ℚ (Complex.exp (b * logBranch z k))

/-- An allowed power with a nonzero algebraic exponent is algebraic. -/
def IsTypeII (branches : Set ℤ) (z : ℂ) : Prop :=
  Transcendental ℚ z ∧ ∃ k ∈ branches, ∃ b : ℂ, b ≠ 0 ∧ IsAlgebraic ℚ b ∧
    IsAlgebraic ℚ (Complex.exp (b * logBranch z k))

/-- A set specified entirely by algebraic parameters and integer branch indices. -/
def algebraicLogMultiples : Set ℂ :=
  {w | ∃ (a c : ℂ) (k : ℤ), a ≠ 0 ∧ IsAlgebraic ℚ a ∧
    c ≠ 0 ∧ IsAlgebraic ℚ c ∧ w = c * logBranch a k}

theorem main :
    algebraicLogMultiples.Countable ∧
    (∀ branches : Set ℤ, branches.Nonempty →
      {z | ¬ IsTypeI branches z}.Countable ∧
      ∀ z : ℂ, Transcendental ℚ z →
        (IsTypeI branches z ↔ ∀ k ∈ branches, logBranch z k ∉ algebraicLogMultiples) ∧
        (IsTypeII branches z ↔ ∃ k ∈ branches, logBranch z k ∈ algebraicLogMultiples)) ∧
    (∀ z : ℂ, Transcendental ℚ z →
      (IsTypeII Set.univ z ↔ z ∈ Complex.exp '' algebraicLogMultiples)) := by
  sorry

end OMA.S_mo_88967
