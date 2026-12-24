import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1
import Mathlib

/-!
# Reduction of step AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H3

The parent step `H3` of
`reductions/AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.lean`
asks, for every irrational algebraic integer `x : ℝ` whose minimal polynomial
over `ℚ` has degree at least three, for an integer base `b ≥ 2` in which `x`
is normal. The degree range `[3, ∞)` of that step is a single open hypothesis;
this reduction splits it into two concrete cases that cover it:

* `H1`, the cubic case: an irrational algebraic integer whose minimal
  polynomial over `ℚ` has degree exactly three is normal in some integer
  base. This is the smallest open case, and it is the case where a proof of
  the parent step would be new even after the published quadratic input
  (square roots of squarefree integers, the parent's `H2`, plus Wall's
  affine-invariance theorem, the parent's `H1`).
* `H2`, the remaining case: an irrational algebraic integer whose minimal
  polynomial over `ℚ` has degree at least four is normal in some integer base.

`main` reassembles the two cases by a real case analysis on
`3 ≤ (minpoly ℚ x).natDegree`: it splits it with `Nat.eq_or_lt_of_le` into
the equation `= 3`, closed by the cubic hypothesis, and the strict inequality
`3 < (minpoly ℚ x).natDegree`, closed by the higher-degree hypothesis after
`omega` turns it into `4 ≤ (minpoly ℚ x).natDegree`.
-/

open AlgebraicNormality NormalNumber Polynomial

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1

/-- The cubic case: an irrational algebraic integer of minimal-polynomial
degree exactly three over `ℚ` is normal in some integer base. -/
def H1 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → (minpoly ℚ x).natDegree = 3 →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

/-- The remaining case: an irrational algebraic integer of minimal-polynomial
degree at least four over `ℚ` is normal in some integer base. -/
def H2 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → 4 ≤ (minpoly ℚ x).natDegree →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1.H3 := by
  intro hCubic hHigher x hx hirr hdeg
  rcases Nat.eq_or_lt_of_le hdeg with h | h
  · exact hCubic x hx hirr h.symm
  · exact hHigher x hx hirr (by omega)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R1