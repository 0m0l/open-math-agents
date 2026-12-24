import Mathlib

/-!
# Optimal unnormalized sum-difference exponent for finite integer sets

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/3e.md
Credit: @michalwalencow02-beep

For a finite nonempty set `A` of integers, `A + A` is its sumset and `A - A` its
difference set. The constant `C3e` is the smallest real `c` such that
`|A - A| ≤ |A + A| ^ c` for every such `A`. The source asks for its exact value.
The statement below records the established bounds given in the source.
-/

namespace OMA.S_unnormalized_sum_difference_exponent

/-- The sumset `A + A = {a + b | a, b ∈ A}`. -/
def sumset (A : Finset ℤ) : Finset ℤ :=
  A.biUnion fun a => A.image fun b => a + b

/-- The difference set `A - A = {a - b | a, b ∈ A}`. -/
def diffset (A : Finset ℤ) : Finset ℤ :=
  A.biUnion fun a => A.image fun b => a - b

/-- Admissible exponents: real `c` with `|A - A| ≤ |A + A| ^ c` for every
finite nonempty `A ⊆ ℤ`. -/
def Admissible (c : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → 2 ≤ (sumset A).card →
    ((diffset A).card : ℝ) ≤ ((sumset A).card : ℝ) ^ c

/-- The optimal unnormalized sum-difference exponent. -/
noncomputable def C3e : ℝ := sInf {c : ℝ | Admissible c}

/-- The constant lies strictly above the certified 2026 lower bound and at most
the Freiman–Pigaev upper bound `4/3`. -/
theorem main : (27255802 : ℝ) / 100000000 < C3e ∧ C3e ≤ (4 : ℝ) / 3 := by
  sorry

end OMA.S_unnormalized_sum_difference_exponent
