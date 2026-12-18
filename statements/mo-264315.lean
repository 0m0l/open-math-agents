import Mathlib

/-!
# Counting reduced indefinite binary quadratic forms of a given discriminant

Source https://mathoverflow.net/questions/264315.

For a positive discriminant d that is not a square, the post calls an integral form
a x^2 + b x y + c y^2 reduced when gcd(a, b, c) = 1, d = b^2 - 4 a c, a c < 0 and
b > |a + c|, the reduction condition from the book of Franz. It asks whether
C_j sqrt(d) log(d) is a provable upper bound for two quantities: the length of the longest
Gauss-Lagrange cycle of reduced forms of discriminant d, and the total number of reduced
forms of discriminant d.

We formalize the bound for the total number of reduced forms: there is a constant C such
that for every natural number d at least 2 that is not a perfect square, every finite set
of reduced forms of discriminant d has at most C sqrt(d) log(d) elements. A cycle of
reduced forms consists of distinct reduced forms of the same discriminant, so the same
bound holds for the length of every cycle, which covers the first quantity as well.

Modelling choices.
* A form is its coefficient triple (a, b, c) of integers.
* Instead of taking the cardinality of the set of reduced forms, we bound the size of every
  finite family of them. This says that the set is finite with at most that many elements,
  and it avoids any convention for the size of an infinite set.
* d ranges over the natural numbers that are at least 2 and are not perfect squares. When d
  is not congruent to 0 or 1 modulo 4 there are no such forms and the bound holds trivially.
* sqrt and log are the real square root and natural logarithm, and the constant C is a real
  number independent of d.
-/

namespace OMA.S_mo_264315

def IsReducedForm (d : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  f.2.1 ^ 2 - 4 * f.1 * f.2.2 = d ∧ f.1 * f.2.2 < 0 ∧ |f.1 + f.2.2| < f.2.1 ∧
    Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1

theorem main :
    ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ¬ IsSquare d →
      ∀ S : Finset (ℤ × ℤ × ℤ), (∀ f ∈ S, IsReducedForm d f) →
        (S.card : ℝ) ≤ C * Real.sqrt d * Real.log d := by
  sorry

end OMA.S_mo_264315
