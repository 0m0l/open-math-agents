import Mathlib

/-!
# Minimum number of balanced partitions

Source: https://mathoverflow.net/questions/321935 (cross-posted from Mathematics Stack Exchange 2917666)

Question (MathOverflow 321935). For any multiset `x₁, x₂, …, x_{2n}` of positive real numbers, a
partition into two nonempty subsets `(A, B)` is called *balanced* if
`sum(A) ≥ sum(B) - max(B)` and `sum(B) ≥ sum(A) - max(A)`.
What is the minimum number of balanced partitions, in terms of `n`?

Answer: `C(2n, n) / 2`, attained when all the numbers are equal.

Translation choices:
* The multiset is given as a family `x : Fin (2 * n) → ℝ` of positive reals; its elements are the
  `2n` positions, so equal values at different positions are different elements (as in the
  question, where for equal numbers the count must depend on `n`).
* A partition into two nonempty parts is `{A, Aᶜ}` for a set of positions `A` with `A` and `Aᶜ`
  nonempty. It is unordered: `(A, Aᶜ)` and `(Aᶜ, A)` are the same partition, so the partitions
  are counted as the unordered pairs `{A, Aᶜ}`.
* `n ≥ 1`, since the question has the numbers `x₁, …, x_{2n}`.
-/

namespace OMA.S_mo_321935

open Finset

/-- The partition `{A, Aᶜ}` of the positions is balanced for `x`: both parts are nonempty, and
`sum(A) ≥ sum(Aᶜ) - max(Aᶜ)` and `sum(Aᶜ) ≥ sum(A) - max(A)`. -/
def IsBalanced {m : ℕ} (x : Fin m → ℝ) (A : Finset (Fin m)) : Prop :=
  ∃ (hA : A.Nonempty) (hB : Aᶜ.Nonempty),
    ∑ i ∈ Aᶜ, x i - Aᶜ.sup' hB x ≤ ∑ i ∈ A, x i ∧
    ∑ i ∈ A, x i - A.sup' hA x ≤ ∑ i ∈ Aᶜ, x i

/-- The balanced partitions of `x`, each recorded as the unordered pair `{A, Aᶜ}` of its parts. -/
noncomputable def balancedPartitions {m : ℕ} (x : Fin m → ℝ) :
    Finset (Finset (Finset (Fin m))) := by
  classical
  exact ((univ : Finset (Finset (Fin m))).filter (IsBalanced x)).image fun A => {A, Aᶜ}

/-- The minimum number of balanced partitions of `2n` positive reals is `C(2n, n) / 2`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    IsLeast {k | ∃ x : Fin (2 * n) → ℝ, (∀ i, 0 < x i) ∧ (balancedPartitions x).card = k}
      ((2 * n).choose n / 2) := by sorry

end OMA.S_mo_321935
