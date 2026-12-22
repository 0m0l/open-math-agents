import Mathlib

/-!
Source: https://mathoverflow.net/questions/414884

The question asks how to interpret the higher equations in Proposition 3.2 of
Arias Abad and Crainic (https://arxiv.org/abs/0901.0319). The claim is that those
equations, together with the equations in form degrees zero, one, and two,
are exactly the square-zero equation for the combined structure operator D.

We work with the bigraded real space of coefficient-valued forms. The summand
V (p, q) models Ω^p(A; E^q). The operators that enter D are the signed extension
of ∂, the covariant exterior derivative d_∇, and left multiplication by ω_i
for i ≥ 2 with the usual graded signs included in that action. Each operator
of form-degree shift i has internal-degree shift 1 - i, hence total degree one.
A polynomial records these operators by form-degree shift. Its finite support
models the vanishing of forms above the rank of A, and evaluation at one gives
their sum. Multiplication of coefficients means composition, which retains the
order of the endomorphisms in the quadratic term.

At shift two the equation contains R_∇ = d_∇². At shift three the quadratic
sum is empty. For shift n + 4 the ordered pairs in the quadratic term are
(i + 2, j + 2) with i + j = n, including each pair exactly once.
-/

namespace OMA.S_mo_414884

open scoped DirectSum BigOperators

variable (V : ℕ × ℤ → Type) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

abbrev Forms := ⨁ b, V b

abbrev Operator := Module.End ℝ (Forms V)

/-- The target bidegree of a map of bidegree (i, j). -/
def shift (b : ℕ × ℤ) (i : ℕ) (j : ℤ) : ℕ × ℤ :=
  (b.1 + i, b.2 + j)

/-- On a homogeneous input, the operator takes values in the shifted summand. -/
def Raises (T : Operator V) (i : ℕ) (j : ℤ) : Prop :=
  ∀ (b : ℕ × ℤ) (x : V b), ∃ y : V (shift b i j),
    T (DirectSum.lof ℝ _ V b x) = DirectSum.lof ℝ _ V (shift b i j) y

/-- The structure operator is the sum of the form-degree components. -/
noncomputable def total (P : Polynomial (Operator V)) : Operator V :=
  P.eval 1

/-- The equations in form-degree shifts zero through three and all higher shifts. -/
def ComponentEquations (P : Polynomial (Operator V)) : Prop :=
  let a := P.coeff
  a 0 * a 0 = 0 ∧
  a 0 * a 1 + a 1 * a 0 = 0 ∧
  a 0 * a 2 + a 2 * a 0 + a 1 * a 1 = 0 ∧
  a 0 * a 3 + a 3 * a 0 + (a 1 * a 2 + a 2 * a 1) = 0 ∧
  ∀ n : ℕ,
    a 0 * a (n + 4) + a (n + 4) * a 0 +
      (a 1 * a (n + 3) + a (n + 3) * a 1) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a (p.1 + 2) * a (p.2 + 2)) = 0

theorem main :
    ∀ (P : Polynomial (Operator V)),
    (∀ i : ℕ, Raises V (P.coeff i) i (1 - (i : ℤ))) →
    (total V P * total V P = 0 ↔ ComponentEquations V P) := by
  sorry

end OMA.S_mo_414884
