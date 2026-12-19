import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Computability.RE
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Iterate

/-!
# Deciding boundedness of polynomial orbits over the rationals

Source: Sidney Raffer, https://mathoverflow.net/questions/179413.
The linked original question, https://math.stackexchange.com/questions/894860,
specifies polynomial self-maps of `ℚ^n` and rational starting points.
Credit: @ebolblga
-/

namespace OMA.S_mo_179413

open scoped BigOperators

/-- A code `(a, d)` represents the rational `a / (d + 1)`. -/
abbrev RationalCode := ℤ × ℕ

def RationalCode.value (r : RationalCode) : ℚ :=
  (r.1 : ℚ) / (r.2.succ : ℚ)

/-- A list of monomials, specified by their exponents and coefficients. -/
abbrev PolynomialCode := List (List ℕ × RationalCode)

def PolynomialCode.eval {n : ℕ} (p : PolynomialCode) (x : Fin n → ℚ) : ℚ :=
  (p.map fun term => term.2.value * ∏ i : Fin n, x i ^ (term.1[i.val]?.getD 0)).sum

/-- The coordinate polynomials and the starting point. The point length gives the dimension. -/
abbrev Input := List PolynomialCode × List RationalCode

/-- There is one polynomial per coordinate and one exponent per variable in each monomial. -/
def WellFormed (input : Input) : Prop :=
  input.1.length = input.2.length ∧
  ∀ p ∈ input.1, ∀ term ∈ p, term.1.length = input.2.length

open Function in
/-- The entire forward orbit has a common bound on the absolute values of its coordinates. -/
def BoundedOrbit (input : Input) : Prop :=
  let n := input.2.length
  let step (x : Fin n → ℚ) (i : Fin n) := (input.1[i.val]?.getD []).eval x
  let start (i : Fin n) := (input.2.get i).value
  ∃ bound : ℚ, ∀ (k : ℕ) (i : Fin n), |(step^[k] start) i| ≤ bound

/-- Is there one algorithm that decides boundedness for all such inputs? -/
theorem main : ComputablePred (fun input => WellFormed input ∧ BoundedOrbit input) := by
  sorry

end OMA.S_mo_179413
