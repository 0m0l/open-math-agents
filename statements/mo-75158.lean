import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto

/-!
# A single Enriques surface realizing every allowed self-intersection
Source: https://mathoverflow.net/questions/75158/selfintersection-of-curves-inside
Credit: @Cameron-Lyons

For a smooth connected curve on a complex Enriques surface the answer
is every even integer at least −2, by adjunction and the construction
below. This concerns possibilities as the surface and curve vary.
In fact one fixed surface over ℚ suffices. The proof header explains
the Horikawa double cover, the free involution and the intersection
calculation giving the following explicit coordinates.

On the quadric with affine coordinates t,y put
  a = t⁴+1,   b = 1+3t²,   B = a(y⁴+1)+by².
Take the double cover w²=2B and quotient by (t,y,w) ↦ (−t,−y,−w).
The branch is symmetric under inversion of y after homogenization.
At t infinity its equation in the reciprocal chart restricts to
y⁴+1. The tests in branchData are the two partial derivatives,
the remaining chart, invariance, and avoidance of the fixed corners.

The fiber at t=1 splits, producing a rational curve of square −2.
For n ≥ 0 use the graph y = k p_n(t) / q_n(t). The graph of a
degree n function has square 2n on the quadric, unchanged after the
degree-two pullback and the free degree-two quotient. The explicit
criterion below checks the map degree, equivariance and simplicity
of the 4n+4 branch points, so the resulting curve is smooth and
connected. In particular no genericity of the surface is required.
-/

namespace OMA.S_mo_75158

open Function Set Polynomial
open scoped Classical BigOperators

noncomputable section

def A : ℂ[X] := X^4 + 1
def B : ℂ[X] := 1 + C 3 * X^2

def branch (t y : ℂ) := (t^4+1)*(y^4+1) + (1+3*t^2)*y^2

def branchData :=
  (∀ t y, branch t y = 0 →
    4*t^3*(y^4+1) + 6*t*y^2 ≠ 0 ∨ 4*(t^4+1)*y^3 + 2*(1+3*t^2)*y ≠ 0) ∧
  (∀ y : ℂ, y^4+1 = 0 → 4*y^3 ≠ 0) ∧
  (∀ t y, branch (-t) (-y) = branch t y) ∧
  (∀ t y : ℂ, (t=0 ∨ t=1) → (y=0 ∨ y=1) →
    (t^4+(1-t)^4)*(y^4+(1-y)^4) + ((1-t)^4+3*t^2*(1-t)^2)*y^2*(1-y)^2 = 1) ∧
  branch 0 0 = 1

def p (n : ℕ) : ℂ[X] :=
  if n = 0 then 0 else if Even n then X^n + C 2 else X^n

def q (n : ℕ) : ℂ[X] := if n ≠ 0 ∧ Even n then X else 1

def restricted (n : ℕ) (k : ℂ) : ℂ[X] :=
  A * ((C k * p n)^4 + q n ^ 4) + B * (C k * p n)^2 * q n ^ 2

def goodGraph (n k : ℕ) : Prop :=
  0 < k ∧ max (p n).natDegree (q n).natDegree = n ∧
  (∀ t, (p n).eval t ≠ 0 ∨ (q n).eval t ≠ 0) ∧
  (∀ t, (p n).eval (-t) * (q n).eval t =
    -((p n).eval t * (q n).eval (-t))) ∧
  (restricted n k).natDegree = 4*n+4 ∧
  ∀ t, (restricted n k).eval t = 0 → (derivative (restricted n k)).eval t ≠ 0

def attained (s : ℤ) : Prop :=
  (s = -2 ∧ ∀ y : ℂ, 2 * branch 1 y = (2*(y^2+1))^2) ∨
  ∃ n k : ℕ, s = 2 * (n : ℤ) ∧ goodGraph n k

theorem main :
    branchData ∧
    (∀ n : ℕ, {k : ℕ | ¬goodGraph n k}.Finite) ∧
    ∀ s : ℤ, ((∃ g : ℕ, s = 2*(g : ℤ) - 2) ↔ Even s ∧ -2 ≤ s) ∧
      (attained s ↔ Even s ∧ -2 ≤ s) := by
  sorry

end

end OMA.S_mo_75158

