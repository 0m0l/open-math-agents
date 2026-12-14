import Mathlib

/-!
# Comparison of the numerical conditions for cubic fourfolds

Nicolas Addington and Franco Giovenzana,
*On the period of Lehn, Lehn, Sorger, and van Straten's symplectic eightfold*,
numerical comparison preceding Theorem 3.
https://arxiv.org/abs/2003.10984

Among admissible discriminants, condition (∗∗∗′) is strictly stronger than (∗∗)
and incomparable with (∗∗∗). The equations use a nonzero denominator parameter.
-/

namespace OMA.S_arxiv_2003_10984

def admissible (d : ℤ) : Prop :=
  6 < d ∧ (d % 6 = 0 ∨ d % 6 = 2)

def dividesQuadratic (d : ℤ) : Prop :=
  ∃ n : ℤ, d ∣ 2 * n^2 + 2 * n + 2

def twoPointCondition (d : ℤ) : Prop :=
  ∃ n a : ℤ, a ≠ 0 ∧ d * a^2 = 2 * n^2 + 2 * n + 2

def fourPointCondition (d : ℤ) : Prop :=
  ∃ n a : ℤ, a ≠ 0 ∧ d * a^2 = 6 * n^2 + 6 * n + 2

theorem main :
    (∀ d, admissible d → fourPointCondition d → dividesQuadratic d) ∧
    (∃ d, admissible d ∧ dividesQuadratic d ∧ ¬ fourPointCondition d) ∧
    (∃ d, admissible d ∧ twoPointCondition d ∧ ¬ fourPointCondition d) ∧
    (∃ d, admissible d ∧ fourPointCondition d ∧ ¬ twoPointCondition d) := by
  sorry

end OMA.S_arxiv_2003_10984
